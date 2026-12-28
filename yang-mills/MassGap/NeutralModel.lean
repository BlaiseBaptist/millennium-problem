import MassGap.NeutralGap
import MassGap.CoverSeedReferee

/-! # What `NeutralSeed` accepts and what it refuses

**The mass gap is not proved.** Tests of the clause of `NeutralGap.lean` on functions `Z` of a flux and four sides.

* `neutralSeed_free`, `neutralSeed_const`: electric states of equal energy pass, and so do magnetic ones. The clause `Seed` refuses the first (`Referee.not_seed_free`);
* `neutral_le`: **what every observable without flux can see is not lost.** Let `neutral` be the trace over the states without electric and magnetic flux. If it is not close to one state on the box, no subgroup
  `B` passes: the defect for `B` is at least the smaller of the neutral defect and `log 2`. So a gapless neutral sector is refused, and so are several vacua without flux;
* `copies_fail`: two or more equal copies of any `Z` are refused for every `B`.

`neutral_le` and `copies_fail` are for exact spectral forms, that is, for the error `0`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.Neutral
open Real Function Filter
open FluxSeed (Through)

variable {A : Type} [AddCommGroup A] [Fintype A]

/-! ## Accepted -/

/-- **Equal electric states pass**, with `B = A` and defect zero. -/
theorem neutralSeed_free {g : GaugeGroup} (C : WilsonFamily g) : NeutralSeed C fun _ _ => Referee.Zfree (A := A) := by
  refine ⟨1, Eventually.of_forall fun p => Eventually.frequently ?_⟩
  filter_upwards [C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256] with N hN
  refine ⟨⊤, C.denominator N, hN, le_rfl, by simp, ?_⟩
  have : ∀ t b c d : ℕ, zeroClass (coarse (⊤ : AddSubgroup A) (Referee.Zfree (A := A))) t b c d = 1 := fun t b c d => by
    classical
    rw [zeroClass_top]; simp [Referee.Zfree]
  simp only [Syl.A4, Syl.Af, this]; norm_num

/-- **Equal magnetic states pass**, with `B = 0`. -/
theorem neutralSeed_const {g : GaugeGroup} (C : WilsonFamily g) : NeutralSeed C fun _ _ (_ : Directions → A) _ => (wgt A)⁻¹ :=
  neutralSeed_of_seed (Referee.seed_const C)

/-- The model of equal electric states also satisfies the premise on permutations. -/
theorem covariant_free : Covariant (Referee.Zfree (A := A)) := fun _ _ => ⟨id, injective_id, fun _ p => ⟨p, Or.inl rfl⟩, fun _ => rfl⟩

/-! ## Refused: a list of states -/

/-- If the states of a part are not close to one state, the whole list is not, unless some state outside is heavier than the part. -/
theorem defect_part {J : Type} {M : J → ℝ} (M0 : ∀ j, 0 ≤ M j) (J0 : Set J) {t : ℕ} (s1 : Summable fun j => M j ^ t) (s2 : Summable fun j => M j ^ (2 * t))
    (p1 : 0 < ∑' j : J0, M j ^ t) (p2 : 0 < ∑' j : J0, M j ^ (2 * t)) (out : ∀ j, j ∉ J0 → M j ^ t ≤ ∑' j : J0, M j ^ t) :
    min (2 * log (∑' j : J0, M j ^ t) - log (∑' j : J0, M j ^ (2 * t))) (log 2) ≤ 2 * log (∑' j, M j ^ t) - log (∑' j, M j ^ (2 * t)) := by
  have e1 := (s1.subtype J0).tsum_add_tsum_compl (s1.subtype J0ᶜ)
  have e2 := (s2.subtype J0).tsum_add_tsum_compl (s2.subtype J0ᶜ)
  have e1 : ∑' j : J0, M j ^ t + ∑' j : ↥J0ᶜ, M j ^ t = ∑' j, M j ^ t := e1
  have e2 : ∑' j : J0, M j ^ (2 * t) + ∑' j : ↥J0ᶜ, M j ^ (2 * t) = ∑' j, M j ^ (2 * t) := e2
  obtain ⟨x, hx⟩ : ∃ x, x = ∑' j : J0, M j ^ t := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ∑' j : J0, M j ^ (2 * t) := ⟨_, rfl⟩
  rw [← hx] at e1 p1 out ⊢
  rw [← hy] at e2 p2 ⊢
  obtain ⟨u, hu⟩ : ∃ u, u = ∑' j : ↥J0ᶜ, M j ^ t := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = ∑' j : ↥J0ᶜ, M j ^ (2 * t) := ⟨_, rfl⟩
  have u0 : 0 ≤ u := by rw [hu]; exact tsum_nonneg fun j => pow_nonneg (M0 _) _
  have v0 : 0 ≤ v := by rw [hv]; exact tsum_nonneg fun j => pow_nonneg (M0 _) _
  have vu : v ≤ x * u := by
    rw [hu, hv, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j => ?_) (s2.subtype J0ᶜ) ((s1.subtype J0ᶜ).mul_left x)
    show M j ^ (2 * t) ≤ x * M j ^ t
    rw [two_mul, pow_add]; exact mul_le_mul_of_nonneg_right (out j j.2) (pow_nonneg (M0 _) _)
  rw [← e1, ← e2, ← hu, ← hv]
  have f2 : 0 < y + v := by linarith
  have f1 : 0 < x + u := by linarith
  have key : ∀ c, 0 < c → c * y ≤ x ^ 2 → c ≤ 2 → log c ≤ 2 * log (x + u) - log (y + v) := fun c c0 h1 h2 => by
    rw [le_sub_iff_add_le, ← log_mul c0.ne' f2.ne', show 2 * log (x + u) = log ((x + u) ^ 2) by rw [log_pow]; norm_num]
    refine log_le_log (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_right h2 v0, mul_nonneg p1.le u0]
  rcases le_total (x ^ 2 / y) 2 with h | h
  · refine (min_le_left _ _).trans ?_
    have := key (x ^ 2 / y) (by positivity) (by rw [div_mul_cancel₀ _ p2.ne']) h
    rwa [log_div (by positivity) p2.ne', log_pow, Nat.cast_ofNat] at this
  · refine (min_le_right _ _).trans (key 2 two_pos ?_ le_rfl)
    rwa [le_div_iff₀ p2] at h

/-! ## Fluxes do not increase the neutral trace -/

theorem thr_mono (B : AddSubgroup A) (a : Axis) : thr B a ≤ thr ⊤ a := fun _ h => ⟨h.1, fun _ => AddSubgroup.mem_top _⟩

theorem card_thr_top (a : Axis) : (Nat.card (thr (⊤ : AddSubgroup A) a) : ℝ) = wgt A := by
  rw [Nat.card_eq_fintype_card, card_thr, AddSubgroup.card_top, Nat.card_eq_fintype_card]; simp [wgt]

section Drop
variable {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ}

/-- The states above a class without flux through `a`, with no error. -/
theorem exact_spec (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (a : Axis) (φ : Directions → A) (s : Axis → ℕ) (hφ : ∀ p, Through a p → φ p = 0) (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∃ (ι : Type) (μ : ι → ℝ) (χ : ι → AddChar (Directions → A) ℂ), (∀ i, 0 ≤ μ i) ∧ (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
      (∀ (K : AddSubgroup (Directions → A)) [Fintype K], K ≤ thr ⊤ a → ∀ k ∈ thr ⊤ a, ∀ t, lo ≤ t → t ≤ hi →
        wgt A * ∑ r : K, Z (φ + (k + (r : Directions → A))) (update s a t) = Nat.card K * ∑' i : {i | ∀ r ∈ K, χ i r = 1}, (χ i k).re * μ i ^ t) ∧
      ∀ i t, lo ≤ t → t ≤ hi → μ i ^ t ≤ ∑ r : thr (⊤ : AddSubgroup A) a, Z (φ + r) (update s a t) := by
  classical
  obtain ⟨ι, μ, j0, χ, m0, -, -, sm, cl⟩ := h.spec a φ s hφ hs
  have hc : ∀ k ∈ thr (⊤ : AddSubgroup A) a, ∀ t, lo ≤ t → t ≤ hi → HasSum (fun i => χ i k * ((μ i ^ t : ℝ) : ℂ)) ((wgt A * Z (φ + k) (update s a t) : ℝ) : ℂ) := fun k hk t t1 t2 => by
    have := cl k hk.1 t t1 t2
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    rw [this]
    exact (Summable.of_norm ((sm t (l2.trans t1)).congr fun i => by
      rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m0 i) t)])).hasSum
  refine ⟨ι, μ, χ, m0, sm, fun K _ hK k hk t t1 t2 => ?_, fun i t t1 t2 => ?_⟩
  swap
  · have a1 := hasSum_sum fun (r : thr (⊤ : AddSubgroup A) a) (_ : r ∈ Finset.univ) => (hc r r.2 t t1 t2).mul_left (χ i (-r.1))
    have a2 := Complex.hasSum_re a1
    have a3 : ∀ j, (∑ r : thr (⊤ : AddSubgroup A) a, χ i (-r.1) * (χ j r * ((μ j ^ t : ℝ) : ℂ))).re =
        if ∀ r ∈ thr (⊤ : AddSubgroup A) a, ((χ i)⁻¹ * χ j) r = 1 then (Fintype.card (thr (⊤ : AddSubgroup A) a) : ℝ) * μ j ^ t else 0 := fun j => by
      have := sum_char (thr (⊤ : AddSubgroup A) a) ((χ i)⁻¹ * χ j) 0
      simp only [zero_add, AddChar.map_zero_eq_one, mul_one] at this
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, show ∑ r : thr (⊤ : AddSubgroup A) a, χ i (-r.1) * χ j r = ∑ r : thr (⊤ : AddSubgroup A) a, ((χ i)⁻¹ * χ j) r.1 from
        Finset.sum_congr rfl fun r _ => by rw [AddChar.mul_apply, AddChar.inv_apply], this]
      split_ifs
      · rw [Complex.re_mul_ofReal, Complex.natCast_re]
      · rw [zero_mul, Complex.zero_re]
    have a4 := le_hasSum a2 i fun j _ => by
      rw [a3]; split_ifs <;> [exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (m0 j) t); exact le_rfl]
    rw [a3, if_pos fun r _ => by rw [AddChar.mul_apply, AddChar.inv_apply, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]] at a4
    have a5 : (∑ r : thr (⊤ : AddSubgroup A) a, χ i (-r.1) * ((wgt A * Z (φ + r) (update s a t) : ℝ) : ℂ)).re ≤ wgt A * ∑ r : thr (⊤ : AddSubgroup A) a, Z (φ + r) (update s a t) := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [Complex.re_mul_ofReal]
      exact mul_le_of_le_one_left (mul_nonneg wgt_pos.le (h.nonneg _ _)) (abs_le.1 (char_re_le (χ i) _)).2
    have c : (Fintype.card (thr (⊤ : AddSubgroup A) a) : ℝ) = wgt A := by rw [← Nat.card_eq_fintype_card, card_thr_top]
    rw [c] at a4
    exact le_of_mul_le_mul_left (a4.trans a5) wgt_pos
  have ht : 2 ≤ t := l2.trans t1
  have e : ∀ r : K, wgt A * Z (φ + (k + r)) (update s a t) = ∑' i, (χ i (k + r)).re * μ i ^ t := fun r => by
    have := (Complex.hasSum_re (hc (k + r) (add_mem hk (hK r.2)) t t1 t2)).tsum_eq
    simp only [Complex.re_mul_ofReal, Complex.ofReal_re] at this
    exact this.symm
  rw [Finset.mul_sum, Finset.sum_congr rfl fun r _ => e r, ← Summable.tsum_finsetSum (f := fun (r : K) i => (χ i (k + r.1)).re * μ i ^ t) fun r _ => summable_weighted m0 (sm t ht) fun i => char_re_le (χ i) (k + r),
    ← tsum_mul_left, tsum_subtype {i | ∀ r ∈ K, χ i r = 1} fun i => (Nat.card K : ℝ) * ((χ i k).re * μ i ^ t)]
  refine tsum_congr fun i => ?_
  rw [← Finset.sum_mul, ← Complex.re_sum, sum_char]
  by_cases hi : ∀ r ∈ K, χ i r = 1
  · rw [if_pos hi, Set.indicator_of_mem (show i ∈ {i | ∀ r ∈ K, χ i r = 1} from hi), Nat.card_eq_fintype_card, Complex.mul_re]; simp; ring
  · rw [if_neg hi, Set.indicator_of_notMem (show i ∉ {i | ∀ r ∈ K, χ i r = 1} from hi)]; simp

/-- One direction: the part of a flux through `a` does not increase a sum over fluxes through `a`. -/
theorem drop_one (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (a : Axis) (φ k : Directions → A) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) (hφ : ∀ p, Through a p → φ p = 0)
    (hk : k ∈ thr ⊤ a) (K : AddSubgroup (Directions → A)) [Fintype K] (hK : K ≤ thr ⊤ a) : ∑ r : K, Z (φ + (k + r)) s ≤ ∑ r : K, Z (φ + r) s := by
  obtain ⟨ι, μ, χ, m0, sm, e, -⟩ := exact_spec h l2 a φ s hφ hs
  have e1 := e K hK k hk (s a) (hs a).1 (hs a).2
  have e2 := e K hK 0 (zero_mem _) (s a) (hs a).1 (hs a).2
  simp only [zero_add] at e2
  simp only [update_eq_self, AddChar.map_zero_eq_one, Complex.one_re, one_mul] at e1 e2
  refine le_of_mul_le_mul_left ?_ (wgt_pos (A := A))
  rw [e1, e2]
  have ht := l2.trans (hs a).1
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun i => mul_le_of_le_one_left (pow_nonneg (m0 i) _) (abs_le.1 (char_re_le (χ i) k)).2)
    ((summable_weighted m0 (sm _ ht) fun i => char_re_le (χ i) k).subtype _) ((sm _ ht).subtype _)) (Nat.cast_nonneg _)

/-- The electric sum loses the part of the flux through `a`. -/
theorem drop_part (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (a : Axis) (φ : Directions → A) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∑ k : thr (⊤ : AddSubgroup A) 0, Z (φ + k) s ≤ ∑ k : thr (⊤ : AddSubgroup A) 0, Z (offPart a φ + k) s := by
  classical
  let K : AddSubgroup (Directions → A) := thr ⊤ 0 ⊓ thr ⊤ a
  have onp : ∀ k : Directions → A, onPart a k ∈ thr (⊤ : AddSubgroup A) a := fun k => onPart_mem ⊤ a fun _ => AddSubgroup.mem_top _
  have avg : ∀ ψ : Directions → A, ∑ r : K, ∑ k : thr (⊤ : AddSubgroup A) 0, Z (ψ + (k.1 + r.1)) s = Fintype.card K * ∑ k : thr (⊤ : AddSubgroup A) 0, Z (ψ + k) s := fun ψ => by
    have : ∀ r : K, ∑ k : thr (⊤ : AddSubgroup A) 0, Z (ψ + (k.1 + r.1)) s = ∑ k : thr (⊤ : AddSubgroup A) 0, Z (ψ + k) s := fun r =>
      Equiv.sum_comp (Equiv.addRight (⟨r.1, r.2.1⟩ : thr (⊤ : AddSubgroup A) 0)) fun k : thr (⊤ : AddSubgroup A) 0 => Z (ψ + k) s
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c0 : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ c0
  rw [← avg, ← avg, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset K))]
  refine Finset.sum_le_sum fun k _ => ?_
  have mk : onPart a k.1 ∈ K := ⟨⟨fun p hp => by unfold onPart; split_ifs <;> [exact k.2.1 p hp; rfl], fun _ => AddSubgroup.mem_top _⟩, onp k⟩
  have d := drop_one h l2 a (offPart a (φ + k)) (onPart a (φ + k)) hs (fun p hp => by simp [offPart, hp]) (onp _) K inf_le_right
  have e1 : ∀ r : K, offPart a (φ + k.1) + (onPart a (φ + k.1) + r.1) = φ + (k.1 + r.1) := fun r => by rw [← add_assoc, off_add_on, add_assoc]
  have e2 : ∀ r : K, offPart a φ + (k.1 + r.1) = offPart a (φ + k.1) + (onPart a k.1 + r.1) := fun r => funext fun p => by
    by_cases hp : Through a p <;> simp [offPart, onPart, hp, add_assoc]
  simp only [e1] at d
  simp only [e2]
  refine d.trans (le_of_eq ?_)
  exact (Equiv.sum_comp (Equiv.addLeft (⟨onPart a k.1, mk⟩ : K)) fun r : K => Z (offPart a (φ + k.1) + r) s).symm

theorem drop_all (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (φ : Directions → A) {s : Axis → ℕ} (hs : ∀ i, lo ≤ s i ∧ s i ≤ hi) :
    ∑ k : thr (⊤ : AddSubgroup A) 0, Z (φ + k) s ≤ ∑ k : thr (⊤ : AddSubgroup A) 0, Z k s := by
  have := (drop_part h l2 3 φ hs).trans ((drop_part h l2 2 _ hs).trans (drop_part h l2 1 _ hs))
  rw [off_all] at this
  simpa using this

end Drop

/-! ## The neutral sector -/

/-- **The neutral trace**: the states without electric and magnetic flux, for the time side `t`. -/
def neutral (Z : (Directions → A) → (Axis → ℕ) → ℝ) (t b c d : ℕ) : ℝ := ∑ k : thr (⊤ : AddSubgroup A) 0, Z k ![t, b, c, d]

set_option maxHeartbeats 1000000 in
/-- **No subgroup passes if the neutral sector is not close to one state.** -/
theorem neutral_le {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ} (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) (B : AddSubgroup A) {t b c d : ℕ} (ht : lo ≤ t) (ht2 : 2 * t ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) :
    min (2 * log (neutral Z t b c d) - log (neutral Z (2 * t) b c d)) (log 2) ≤ Syl.A4 (zeroClass (coarse B Z)) t b c d := by
  classical
  let s : Axis → ℕ := ![b, b, c, d]
  have hs : ∀ i, lo ≤ s i ∧ s i ≤ hi := fun i => by fin_cases i <;> simp [s, *]
  have us : ∀ u, update s 0 u = ![u, b, c, d] := fun u => by funext i; fin_cases i <;> rfl
  have w0 := wgt_pos (A := A)
  choose ι μ χ m0 sm e hv using fun φ : Base B 0 (0 : Directions → A ⧸ B) => exact_spec h l2 0 φ.1 s φ.2.2 hs
  let S : ∀ φ, Set (ι φ) := fun φ => {i | ∀ r ∈ thr B 0, χ φ i r = 1}
  let J := Σ φ : Base B 0 (0 : Directions → A ⧸ B), S φ
  let M : J → ℝ := fun x => μ x.1 x.2.1
  have R0 : (0 : ℝ) < Fintype.card (thr B 0) := by exact_mod_cast Fintype.card_pos
  have tr : ∀ u, lo ≤ u → u ≤ hi → HasSum (fun j => M j ^ u) (zeroClass (coarse B Z) u b c d) := fun u u1 u2 => by
    have hu := hasSum_sigma_fin (f := fun x : J => M x ^ u) fun φ => ((sm φ u (l2.trans u1)).subtype (S φ)).hasSum
    refine (?_ : zeroClass (coarse B Z) u b c d = _) ▸ hu
    have cs := coarse_split B 0 Z (ψ := 0) (κ := 0) (fun _ _ => rfl) (fun _ _ => rfl) ![u, b, c, d]
    have rp : onPart 0 (rep B 0) ∈ thr B 0 := onPart_mem B 0 fun p => (QuotientAddGroup.eq_zero_iff _).1 (rep_mk B 0 p)
    unfold zeroClass
    rw [add_zero] at cs
    rw [cs]
    refine mul_left_cancel₀ R0.ne' ?_
    rw [← mul_assoc, ← wgt_quot, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    have := e φ (thr B 0) (thr_mono B 0) _ (thr_mono B 0 rp) u u1 u2
    rw [us, Nat.card_eq_fintype_card] at this
    rw [this]
    congr 1
    refine tsum_congr fun i => ?_
    rw [i.2 _ rp, Complex.one_re, one_mul]; rfl
  -- the neutral states
  let O : Base B 0 (0 : Directions → A ⧸ B) := ⟨0, rfl, fun _ _ => rfl⟩
  let J0 : Set J := {x | x.1.1 = 0 ∧ ∀ r ∈ thr (⊤ : AddSubgroup A) 0, χ x.1 x.2.1 r = 1}
  let T : Set (ι O) := {i | ∀ r ∈ thr (⊤ : AddSubgroup A) 0, χ O i r = 1}
  have N1 : ∀ u, lo ≤ u → u ≤ hi → neutral Z u b c d = ∑' i : T, μ O i ^ u := fun u u1 u2 => by
    have := e O (thr ⊤ 0) le_rfl 0 (zero_mem _) u u1 u2
    simp only [us, card_thr_top, AddChar.map_zero_eq_one, Complex.one_re, one_mul] at this
    have := mul_left_cancel₀ w0.ne' this
    rw [← this]; unfold neutral
    exact Finset.sum_congr rfl fun k _ => by rw [show O.1 = 0 from rfl]; simp only [zero_add]
  let E : T ≃ J0 :=
    { toFun := fun i => ⟨⟨O, i.1, fun r hr => i.2 r (thr_mono B 0 hr)⟩, rfl, i.2⟩
      invFun := fun x => ⟨(show x.1.1 = O from Subtype.ext x.2.1) ▸ x.1.2.1, by
        obtain ⟨⟨φ, i⟩, h1, h2⟩ := x
        obtain rfl : φ = O := Subtype.ext h1
        exact h2⟩
      left_inv := fun i => rfl
      right_inv := fun x => by
        obtain ⟨⟨φ, i⟩, h1, h2⟩ := x
        obtain rfl : φ = O := Subtype.ext h1
        rfl }
  have N2 : ∀ u, lo ≤ u → u ≤ hi → neutral Z u b c d = ∑' j : J0, M j ^ u := fun u u1 u2 => by
    rw [N1 u u1 u2, ← E.tsum_eq]; rfl
  have rng : ∀ u, lo ≤ u → u ≤ hi → ∀ i, lo ≤ (![u, b, c, d] : Axis → ℕ) i ∧ (![u, b, c, d] : Axis → ℕ) i ≤ hi := fun u u1 u2 i => by fin_cases i <;> simp [*]
  have Np : ∀ u, lo ≤ u → u ≤ hi → 0 < neutral Z u b c d := fun u u1 u2 =>
    (h.pos _ (rng u u1 u2)).trans_le (Finset.single_le_sum (f := fun k : thr (⊤ : AddSubgroup A) 0 => Z k ![u, b, c, d]) (fun k _ => h.nonneg _ _) (Finset.mem_univ 0))
  have h1 : t ≤ hi := by omega
  have h2 : lo ≤ 2 * t := by omega
  -- a state with flux is not heavier than the neutral trace
  have out : ∀ j, j ∉ J0 → M j ^ t ≤ ∑' j : J0, M j ^ t := fun j _ => by
    obtain ⟨φ, i, hi'⟩ := j
    rw [← N2 t ht h1]
    refine le_trans ?_ (drop_all h l2 φ.1 (rng t ht h1))
    have := hv φ i t ht h1
    rwa [us] at this
  have key := defect_part (M := M) (fun j => m0 _ _) J0 (tr t ht h1).summable (tr (2 * t) h2 ht2).summable (by rw [← N2 t ht h1]; exact Np t ht h1)
    (by rw [← N2 _ h2 ht2]; exact Np _ h2 ht2) out
  rw [← N2 t ht h1, ← N2 _ h2 ht2, (tr t ht h1).tsum_eq, (tr (2 * t) h2 ht2).tsum_eq] at key
  exact key

/-- **If the neutral sector is not close to one state, the box passes for no subgroup.** -/
theorem no_box_of_neutral {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ} (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) {L : ℕ} (l1 : lo ≤ L) (l3 : 2 * L ≤ hi)
    (bad : 0.05 < 2 * log (neutral Z L (2 * L) (2 * L) (2 * L)) - log (neutral Z (2 * L) (2 * L) (2 * L) (2 * L))) (B : AddSubgroup A) :
    ¬ Syl.A4 (zeroClass (coarse B Z)) L (2 * L) (2 * L) (2 * L) ≤ 0.05 := fun p => by
  have r : lo ≤ 2 * L ∧ 2 * L ≤ hi := ⟨by omega, l3⟩
  have := (neutral_le h l2 B l1 l3 r r r).trans p
  have := log_two_gt_d9
  rcases min_le_iff.1 ‹min _ _ ≤ _› with h | h <;> linarith

/-- The defect of the neutral sector is not negative. -/
theorem neutral_defect_nonneg {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ} (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) {t b c d : ℕ} (ht : lo ≤ t) (ht2 : 2 * t ≤ hi)
    (hb : lo ≤ b ∧ b ≤ hi) (hc : lo ≤ c ∧ c ≤ hi) (hd : lo ≤ d ∧ d ≤ hi) : 0 ≤ 2 * log (neutral Z t b c d) - log (neutral Z (2 * t) b c d) := by
  classical
  let s : Axis → ℕ := ![b, b, c, d]
  have hs : ∀ i, lo ≤ s i ∧ s i ≤ hi := fun i => by fin_cases i <;> simp [s, *]
  have us : ∀ u, update s 0 u = ![u, b, c, d] := fun u => by funext i; fin_cases i <;> rfl
  obtain ⟨ι, μ, χ, m0, sm, e, -⟩ := exact_spec h l2 0 0 s (fun _ _ => rfl) hs
  have N : ∀ u, lo ≤ u → u ≤ hi → neutral Z u b c d = ∑' i : {i | ∀ r ∈ thr (⊤ : AddSubgroup A) 0, χ i r = 1}, μ i ^ u := fun u u1 u2 => by
    have := e (thr ⊤ 0) le_rfl 0 (zero_mem _) u u1 u2
    simp only [us, card_thr_top, AddChar.map_zero_eq_one, Complex.one_re, one_mul, zero_add] at this
    exact mul_left_cancel₀ (wgt_pos (A := A)).ne' this
  have h1 : t ≤ hi := by omega
  have p : ∀ u, lo ≤ u → u ≤ hi → 0 < neutral Z u b c d := fun u u1 u2 =>
    (h.pos _ fun i => by fin_cases i <;> simp [*]).trans_le (Finset.single_le_sum (f := fun k : thr (⊤ : AddSubgroup A) 0 => Z k ![u, b, c, d]) (fun k _ => h.nonneg _ _) (Finset.mem_univ 0))
  have p1 := p t ht h1
  have p2 := p (2 * t) (by omega) ht2
  have le : neutral Z (2 * t) b c d ≤ neutral Z t b c d ^ 2 := by
    rw [N _ (by omega) ht2, N t ht h1]
    have s1 := (sm t (l2.trans ht)).subtype {i | ∀ r ∈ thr (⊤ : AddSubgroup A) 0, χ i r = 1}
    have s2 := (sm (2 * t) (by omega)).subtype {i | ∀ r ∈ thr (⊤ : AddSubgroup A) 0, χ i r = 1}
    rw [pow_two, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun i => ?_) s2 (s1.mul_left _)
    show μ i ^ (2 * t) ≤ _ * μ i ^ t
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (s1.le_tsum i fun j _ => pow_nonneg (m0 _) _) (pow_nonneg (m0 _) _)
  have := log_le_log p2 le
  rw [log_pow, Nat.cast_ofNat] at this
  linarith

/-- **Several equal vacua fail for every subgroup.** `n` copies of any `Z` have the defect `log n` more. -/
theorem copies_fail {Z : (Directions → A) → (Axis → ℕ) → ℝ} {lo hi : ℕ} (h : Twisted Z 0 lo hi) (l2 : 2 ≤ lo) {L : ℕ} (l1 : lo ≤ L) (l3 : 2 * L ≤ hi) {n : ℕ} (hn : 2 ≤ n) (B : AddSubgroup A) :
    ¬ Syl.A4 (zeroClass (coarse B fun φ s => n * Z φ s)) L (2 * L) (2 * L) (2 * L) ≤ 0.05 := fun p => by
  have r : lo ≤ 2 * L ∧ 2 * L ≤ hi := ⟨by omega, l3⟩
  have a := neutral_le h l2 B l1 l3 r r r
  have a0 := neutral_defect_nonneg h l2 l1 l3 r r r
  have l := log_two_gt_d9
  have a1 : 0 ≤ Syl.A4 (zeroClass (coarse B Z)) L (2 * L) (2 * L) (2 * L) := (le_min a0 (by linarith)).trans a
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m : ∀ t b c d, zeroClass (coarse B fun φ s => n * Z φ s) t b c d = n * zeroClass (coarse B Z) t b c d := fun t b c d => by
    classical
    unfold zeroClass coarse
    rw [mul_left_comm]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun φ _ => by split_ifs <;> simp
  have q : ∀ t, lo ≤ t → t ≤ hi → 0 < zeroClass (coarse B Z) t (2 * L) (2 * L) (2 * L) := fun t t1 t2 =>
    mul_pos wgt_pos ((h.pos _ fun i => by fin_cases i <;> simp [*]).trans_le (le_coarse h.nonneg 0 _))
  have q1 := q L l1 (by omega)
  have q2 := q (2 * L) r.1 r.2
  have ln : log 2 ≤ log n := log_le_log two_pos (by exact_mod_cast hn)
  simp only [Syl.A4, Syl.Af, m] at p a1
  rw [log_mul n0.ne' q1.ne', log_mul n0.ne' q2.ne'] at p
  linarith

end YangMills.CoverSeed.Neutral

#print axioms YangMills.CoverSeed.Neutral.neutralSeed_free
#print axioms YangMills.CoverSeed.Neutral.neutral_le
#print axioms YangMills.CoverSeed.Neutral.no_box_of_neutral
#print axioms YangMills.CoverSeed.Neutral.copies_fail
