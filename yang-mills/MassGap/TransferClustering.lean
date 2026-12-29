import MassGap.TransferWindow

/-! # Interface P is a theorem

`gapToClustering : GapToClustering`. On a torus with a transfer gap, a smeared word and its
reflection decorrelate at the rate of the gap, up to an error that vanishes with the period.

The error is a power of the transfer ratio times two moments: the pair at distance `1`, and a
four-block moment. The latter is `smear` of `pairTokens star' (pairTokens star' v)` with a fixed
separated test, the pair test moved to positive times and paired again. So `Converges` bounds
both, and no sup norm of an insertion enters. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open MeasureTheory Filter Function Set TopologicalSpace BoxBridge
open scoped Topology ContDiff ComplexConjugate

/-! ## Supports of tests -/

theorem continuous_time_apply {n : ℕ} (i : Fin n) : Continuous fun z : Points n => time (z i) :=
  (PiLp.continuous_apply 2 _ timeAxis).comp (PiLp.continuous_apply 2 _ i)

theorem exists_time_bound {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ R : ℕ, ∀ z ∈ tsupport t, ∀ i, |time (z i)| < R := by
  have h : ∀ i, ∃ R : ℝ, ∀ z ∈ tsupport t, |time (z i)| ≤ R := fun i =>
    t.hasCompactSupport.isCompact.exists_bound_of_continuousOn (continuous_time_apply i).continuousOn
  choose R hR using h
  obtain ⟨M, hM⟩ := (Set.finite_range R).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact ⟨n, fun z hz i => ((hR i z hz).trans (hM ⟨i, rfl⟩)).trans_lt hn⟩

theorem exists_time_pos {n : ℕ} {t : WilsonFamily.SeparatedTest n} (ht : PosTime t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ tsupport t, ∀ i, ε ≤ time (z i) := by
  have h : ∀ i, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z ∈ tsupport t, ε ≤ time (z i) := fun i => by
    rcases (tsupport t).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun ε z hz => by rw [he] at hz; exact hz.elim
    · obtain ⟨z₀, hz₀, hmin⟩ := t.hasCompactSupport.isCompact.exists_isMinOn hne
        (continuous_time_apply i).continuousOn
      filter_upwards [Ioo_mem_nhdsGT ((ht z₀ hz₀).1 i)] with ε hε z hz
      exact hε.2.le.trans (hmin hz)
  obtain ⟨ε, h1, h2⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, fun z hz i => h1 i z hz⟩

theorem shiftBlock_neg {n : ℕ} (c : ℝ) (z : Points n) : shiftBlock (-c) (shiftBlock c z) = z := by
  ext i a; by_cases h : a = timeAxis <;> simp [shiftBlock, h]

theorem time_shiftBlock {n : ℕ} (c : ℝ) (z : Points n) (i : Fin n) :
    time (shiftBlock c z i) = time (z i) - c := by simp [time, shiftBlock]

theorem support_late {n : ℕ} (t : Points n → ℂ) (c : ℝ) :
    support (fun z => t (shiftBlock c z)) ⊆ shiftBlock (-c) '' tsupport t := fun z hz =>
  ⟨shiftBlock c z, subset_tsupport _ hz, shiftBlock_neg c z⟩

/-- A test moved forward in time by `c`. -/
def lateTest {n : ℕ} (t : WilsonFamily.SeparatedTest n) (c : ℝ) :
    WilsonFamily.SeparatedTest n where
  toFun := fun z => t (shiftBlock c z)
  contDiff' := (show ContDiff ℝ ∞ (t : Points n → ℂ) from t.contDiff).comp (contDiff_shiftBlock c)
  hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact
    (t.hasCompactSupport.isCompact.image (contDiff_shiftBlock (-c)).continuous) (support_late t c)
  tsupport_subset' := by
    refine (closure_minimal (support_late t c) (t.hasCompactSupport.isCompact.image
      (contDiff_shiftBlock (-c)).continuous).isClosed).trans ?_
    rintro _ ⟨z, hz, rfl⟩ i j hij
    refine (t.tsupport_subset hz : Injective z.ofLp) ?_
    simpa [shiftBlock] using hij

theorem tsupport_late {n : ℕ} (t : WilsonFamily.SeparatedTest n) (c : ℝ) :
    tsupport (lateTest t c) ⊆ shiftBlock (-c) '' tsupport t :=
  closure_minimal (support_late t c) (t.hasCompactSupport.isCompact.image
    (contDiff_shiftBlock (-c)).continuous).isClosed

/-- A pair test moved far enough forward has positive increasing times. -/
theorem posTime_late {n : ℕ} {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) (s : ℕ) {R c : ℕ}
    (hR : ∀ z ∈ tsupport f, ∀ i, |time (z i)| < R) (hc : R ≤ c) :
    PosTime (lateTest (pairTest f hf s) c) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := tsupport_late _ _ hx
  obtain ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ := closure_minimal (support_pairFun f s)
    (isCompact_pairSet f s).isClosed hz
  have hc' : (R : ℝ) ≤ c := by exact_mod_cast hc
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hl : ∀ i, time (shiftBlock (-(c : ℝ)) (joinBlocks (reflectBlock u) (shiftBlock (-(s : ℝ)) w))
      (Fin.castAdd n i)) = c - time (u (Fin.rev i)) := fun i => by
    rw [time_shiftBlock]
    have : joinBlocks (reflectBlock u) (shiftBlock (-(s : ℝ)) w) (Fin.castAdd n i) =
        mirror (u (Fin.rev i)) := Fin.append_left _ _ i
    rw [this, time_mirror]; ring
  have hr : ∀ i, time (shiftBlock (-(c : ℝ)) (joinBlocks (reflectBlock u) (shiftBlock (-(s : ℝ)) w))
      (Fin.natAdd n i)) = c + s + time (w i) := fun i => by
    rw [time_shiftBlock]
    have : joinBlocks (reflectBlock u) (shiftBlock (-(s : ℝ)) w) (Fin.natAdd n i) =
        shiftBlock (-(s : ℝ)) w i := Fin.append_right _ _ i
    rw [this, time_shiftBlock]; ring
  have hu' : ∀ i, time (u i) < R := fun i => (abs_lt.1 (hR u hu i)).2
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hl]; linarith [hu' (Fin.rev i)]
    · rw [hr]; linarith [(hf w hw).1 i, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  · dsimp only
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · rw [hl, hl]
      have h1 : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.2 hij
      linarith [(hf u hu).2 h1]
    · rw [hl, hr]; linarith [(hf u hu).1 (Fin.rev i), (hf w hw).1 j]
    · rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hij; omega
    · rw [hr, hr]
      have h1 : i < j := by
        rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hij
        exact Fin.lt_def.2 (by omega)
      linarith [(hf w hw).2 h1]

/-! ## Convergent moments are bounded -/

theorem exists_smear_bound {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {S : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (h : C.Converges order S) {n : ℕ}
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop, ∀ᶠ N in atTop, ‖C.smear N (order k) v t‖ ≤ B := by
  obtain ⟨row, h1, h2⟩ := h.iterated v t
  refine ⟨‖∫ x, t x * S v x‖ + 1, by positivity, ?_⟩
  filter_upwards [h1, h2.norm.eventually_lt_const (lt_add_one _)] with k hk hk2
  exact (hk.norm.eventually_lt_const hk2).mono fun N hN => hN.le

/-! ## One torus -/

section Torus
variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

theorem word_late {n : ℕ} {v : Fin n → C.Token}
    (tok : ∀ i, ∀ (x b : Site (side C N p)) U, C.insertion N p (v i) (x + b) U =
      C.insertion N p (v i) x fun e => U (e.1 + b, e.2))
    (t : WilsonFamily.SeparatedTest n) {R : ℝ} (hf : Inside t R) (c : ℕ)
    (hp : 2 * (R + c) ≤ (C.period p : ℕ)) (U : Configuration g (side C N p)) :
    word C N p v (lateTest t c) U =
      word C N p v t (translate (timeStep _ ((c * C.denominator N : ℕ) :
        ZMod (side C N p).val)) U) :=
  word_shift tok hf c hp U

/-- The laws of the tokens at one `N, p`. -/
def LawsAt (C : WilsonFamily g) (star' : C.Token → C.Token) (N p : ℕ) (v : C.Token) : Prop :=
  (∀ (x b : Site (side C N p)) U, C.insertion N p v (x + b) U =
    C.insertion N p v x fun e => U (e.1 + b, e.2)) ∧
  ∀ (x : Site (side C N p)) U, C.insertion N p (star' v) (timeMirror x) U =
    star (C.insertion N p v x (timeMirrorLinks U))

theorem timeStep_add (l : ℕ+) (a b : ZMod l.val) :
    timeStep l a + timeStep l b = timeStep l (a + b) := (Pi.single_add _ _ _).symm

/-- The four-block word. -/
theorem word_four {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (lv : ∀ i, LawsAt C star' N p (v i)) (lq : ∀ i, LawsAt C star' N p (pairTokens star' v i))
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s c R₁ R₂ R₃ : ℕ} (h1 : Inside f R₁)
    (h2 : Inside (pairTest f hf s) R₂) (h3 : Inside (lateTest (pairTest f hf s) c) R₃)
    (p1 : 2 * (R₁ + s) ≤ (C.period p : ℕ)) (p2 : 2 * (R₂ + c) ≤ (C.period p : ℕ))
    (p3 : 2 * (R₃ + 1) ≤ (C.period p : ℕ)) (U : Configuration g (side C N p)) :
    word C N p (pairTokens star' (pairTokens star' v))
        (pairFun (lateTest (pairTest f hf s) c) (1 : ℕ)) U =
      conj (refl2 (word C N p v f) ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
        (translate (timeStep _ ((c * C.denominator N : ℕ) : ZMod (side C N p).val))
          (timeMirrorLinks U))) *
      refl2 (word C N p v f) ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
        (translate (timeStep _ (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val)) U) := by
  have key : ∀ V, word C N p (pairTokens star' v) (lateTest (pairTest f hf s) c) V =
      refl2 (word C N p v f) ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
        (translate (timeStep _ ((c * C.denominator N : ℕ) : ZMod (side C N p).val)) V) := fun V => by
    rw [word_late (fun i => (lq i).1) _ h2 c (by exact_mod_cast p2)]
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) h1 s (by exact_mod_cast p1) _
  rw [word_pair (fun i => (lq i).1) (fun i => (lq i).2) h3 1 (by exact_mod_cast p3), refl2, key, key,
    translate_translate, timeStep_add]
  congr 5
  rw [← Nat.cast_add]
  congr 1; ring

/-- The inequality on one torus, in terms of smears. -/
theorem smear_clustering (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p)
    {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (lv : ∀ i, LawsAt C star' N p (v i)) (lq : ∀ i, LawsAt C star' N p (pairTokens star' v i))
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s c R₁ R₂ R₃ : ℕ} (hs : 1 ≤ s)
    (hg : PosTime (lateTest (pairTest f hf s) c))
    (h1 : Inside f R₁) (h2 : Inside (pairTest f hf s) R₂)
    (h3 : Inside (lateTest (pairTest f hf s) c) R₃) (hc : R₁ + 1 ≤ c)
    (p1 : 2 * (R₁ + s) ≤ (C.period p : ℕ)) (p2 : 2 * (R₂ + c) ≤ (C.period p : ℕ))
    (p3 : 2 * (R₃ + 1) ≤ (C.period p : ℕ))
    (p4 : 2 * c + 2 * s + 2 * R₁ + 4 ≤ (C.period p : ℕ))
    {k : ℕ} (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {ε : ℝ} (hε : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i))
    (k1 : k ≤ ε * (C.denominator N : ℕ)) (k2 : k ≤ (C.denominator N : ℕ))
    {m : ℝ} (hm : 0 < m) (gap : LatticeGap g C.haar (C.beta N p) (side C N p)
      (Real.exp (-(m * C.mesh N)))) {θ : ℝ}
    (hθ : Real.exp (-(m * ((C.period p : ℕ) - (R₁ + 1)))) ≤ θ) (hθ1 : θ ≤ 1) :
    ‖C.smear N p (pairTokens star' v) (pairTest f hf s) -
        star (C.smear N p v f) * C.smear N p v f‖ ≤
      Real.exp (-(m * ((s : ℝ) - 1))) * ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ +
        (4 * √θ * ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ +
          √θ * √‖C.smear N p (pairTokens star' (pairTokens star' v))
            (pairTest (lateTest (pairTest f hf s) c) hg 1)‖) := by
  haveI := C.probability; haveI := C.invariantHaar
  have hD := (C.denominator N).pos
  obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = (R₁ + 1) * (C.denominator N : ℕ) :=
    ⟨(R₁ + 1) * (C.denominator N : ℕ) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hD)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * c + 1 = v₀ + 2 * (R₁ + 1) := ⟨2 * c + 1 - 2 * (R₁ + 1), by omega⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, (C.period p : ℕ) = u₀ + (2 * c + 1) + 2 * s + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s + 2 * (R₁ + 1)), by omega⟩
  have hside : (side C N p).val = C.period p * C.denominator N := PNat.mul_coe _ _
  have hle : (R₁ + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨F, K, hF, hK, hW⟩ := window_of_local m' (continuous_word (N := N) (p := p) reg v f)
    (word_local hk (ε := ε) (R := R₁) (fun z hz i => ⟨hε z hz i, (abs_lt.1 (h1 z hz i)).2⟩) k1 k2
      hle hm')
  have hmesh := mesh_pos (C := C) (N := N)
  have h := moment_clustering C.haar (l := side C N p) (θ := θ) hβ (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hm hmesh).le)) gap hF hK hW
    (S := s * C.denominator N) (D := 1 * C.denominator N) (u := u₀ * C.denominator N)
    (v := v₀ * C.denominator N) (a := ((c * C.denominator N : ℕ) : ZMod (side C N p).val))
    (a' := (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val))
    (by omega) (Nat.mul_le_mul_right _ hs) (Nat.mul_pos (by omega) hD) (Nat.mul_pos (by omega) hD)
    (by rw [hm', hside, hu₀, hv₀]; ring)
    (by rw [hm', ← Nat.cast_add]
        congr 1
        calc c * (C.denominator N : ℕ) + (c + 1) * C.denominator N =
              (2 * c + 1) * C.denominator N := by ring
          _ = _ := by rw [hv₀]; ring)
    (by refine le_trans (le_of_eq ?_) hθ
        rw [← Real.exp_nat_mul, hm', hside, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
        congr 1
        have := mesh_mul (C := C) (N := N) 1
        push_cast at this ⊢
        rw [one_mul] at this
        linear_combination (-(m * (((C.period p : ℕ) : ℝ) - (R₁ + 1)))) * this) hθ1
  have hrate : Real.exp (-(m * C.mesh N)) ^ (s * (C.denominator N : ℕ) - 1 * C.denominator N) =
      Real.exp (-(m * ((s : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub hs]
    congr 1
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this ⊢
    rw [one_mul] at this
    linear_combination (-(m * ((s : ℝ) - 1))) * this
  have pair : ∀ s' : ℕ, 2 * (R₁ + s') ≤ (C.period p : ℕ) →
      C.smear N p (pairTokens star' v) (pairTest f hf s') =
        ∫ V, refl2 (word C N p v f) ((s' * C.denominator N : ℕ) : ZMod (side C N p).val) V
          ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun s' hs' => by
    rw [smear_eq_word reg hβ]
    congr 1
    funext U
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) h1 s' (by exact_mod_cast hs') U
  have four : C.smear N p (pairTokens star' (pairTokens star' v))
      (pairTest (lateTest (pairTest f hf s) c) hg 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => word_four lv lq hf h1 h2 h3 p1 p2 p3 U))
  rw [pair s p1, pair 1 (by omega), four, smear_eq_word reg hβ v f, ← hrate]
  exact h

end Torus

/-! ## The limit -/

/-- **Interface P.** -/
theorem gapToClustering : GapToClustering := by
  intro g C star' order S reg tok ho conv m hm n v f hf s hs η hη
  -- supports
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) :=
    posTime_late hf s hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R :=
    fun h z hz => h z (subset_tsupport _ hz)
  -- the two moments are bounded
  obtain ⟨B₁, hB₁, b₁⟩ := exists_smear_bound conv (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨B₂, -, b₂⟩ := exists_smear_bound conv (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  -- the thermal factor vanishes
  have hper : Tendsto (fun k => (C.period (order k) : ℕ)) atTop atTop :=
    C.periodStrict.tendsto_atTop.comp ho.tendsto_atTop
  let θ : ℕ → ℝ := fun k => Real.exp (-(m * (((C.period (order k) : ℕ) : ℝ) - (R₁ + 1))))
  have hθ : Tendsto θ atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hm ?_)
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hper)
  have herr : Tendsto (fun k => 4 * √(θ k) * B₁ + √(θ k) * √B₂) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => √(θ k)) atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hθ
      rwa [Real.sqrt_zero] at h
    simpa using ((h1.const_mul 4).mul_const B₁).add (h1.mul_const √B₂)
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [b₁, b₂, hθ.eventually_le_const one_pos, herr.eventually_le_const hη,
    hper.eventually_ge_atTop (2 * (R₁ + s) + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) +
      (2 * (R₁ + 1) + 2 * s + 2 * R₁ + 4))] with k c1 c2 hθ1 hη' hP
  filter_upwards [c1, c2, reg.eventually_beta_pos, eventually_all.2 fun i => hlaws (v i),
    eventually_all.2 fun i => hlaws (pairTokens star' v i),
    (hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ),
    hden.eventually_ge_atTop (k₀ : ℝ)] with N d1 d2 hβ lv lq k1 k2 gap
  refine (smear_clustering reg (hβ (order k)).le (fun i => lv i _) (fun i => lq i _) hf hs hg
    (ins hR₁) (ins hR₂) (ins hR₃) le_rfl (by omega) (by omega) (by omega) (by omega)
    (fun i => hk₀ i N (order k)) (fun z hz => hε' z (subset_tsupport _ hz)) k1
    (by exact_mod_cast k2) hm gap (θ := θ k) le_rfl hθ1).trans ?_
  refine add_le_add_right (le_trans (add_le_add ?_ ?_) hη') _
  · exact mul_le_mul_of_nonneg_left d1 (by positivity)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt d2) (Real.sqrt_nonneg _)

end YangMills.Transfer

#print axioms YangMills.Transfer.gapToClustering
