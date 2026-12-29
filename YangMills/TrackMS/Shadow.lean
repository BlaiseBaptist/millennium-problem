import YangMills.TrackBH.Region

/-!
# Track MS: no rule over finitely many scales follows from the spectral form and the symmetry

`iso Z L` is the defect of an abstract family of box partition functions (`Syl.SymSpec`: symmetric in the four sides,
and in each direction a sum of powers of nonnegative numbers with a largest one). A *rule* looks at the defects at
`k` successive doublings and promises that the defect goes to `0`.

* `shadow_window`, `shadow_limit`: add one state `λ^V` to `Z`. While `Z` is large against `λ^V` the defects do not
  move; once `Z ≈ λ^V` the defect stops at `log 2`.
* `no_rule`: so no rule that accepts `Z` with a margin holds for all families.
* `double_window`: `2 Z` has the same drops as `Z` at every scale, and defect at least `log 2`.
* `cut_concave_not_spectral`: an explicit family with a drop where cut-off concavity fails and no seed exists.
* `exists_le_of_cut`: what cut-off concavity would give.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Syl YangMills.TrackBH

namespace YangMills.TrackMS

variable {Z Z' : ℕ → ℕ → ℕ → ℕ → ℝ}

/-- The direct sum of two families (two phases) has the spectral form and the symmetry. -/
theorem symSpec_add (h : SymSpec Z) (h' : SymSpec Z') :
    SymSpec (fun a b c d => Z a b c d + Z' a b c d) where
  s01 a b c d := by rw [h.s01, h'.s01]
  s12 a b c d := by rw [h.s12, h'.s12]
  s23 a b c d := by rw [h.s23, h'.s23]
  spec b c d hb hc hd := by
    obtain ⟨ι, μ, j, h0, ht, hp, hs⟩ := h.spec b c d hb hc hd
    obtain ⟨ι', μ', j', h0', ht', hp', hs'⟩ := h'.spec b c d hb hc hd
    have hsum : ∀ t, 2 ≤ t → HasSum (fun i : ι ⊕ ι' => (Sum.elim μ μ' i) ^ t)
        (Z t b c d + Z' t b c d) := fun t h2 =>
      HasSum.sum (f := fun i : ι ⊕ ι' => (Sum.elim μ μ' i) ^ t) (hs t h2) (hs' t h2)
    rcases le_total (μ j) (μ' j') with hle | hle
    · exact ⟨ι ⊕ ι', Sum.elim μ μ', Sum.inr j', by rintro (i | i); exacts [h0 i, h0' i],
        by rintro (i | i); exacts [(ht i).trans hle, ht' i], hp', hsum⟩
    · exact ⟨ι ⊕ ι', Sum.elim μ μ', Sum.inl j, by rintro (i | i); exacts [h0 i, h0' i],
        by rintro (i | i); exacts [ht i, (ht' i).trans hle], hp, hsum⟩

/-- One state of energy proportional to the volume. -/
def vac (l : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ := fun a b c d => l ^ (a * b * c * d)

theorem vac_symSpec {l : ℝ} (hl : 0 < l) : SymSpec (vac l) where
  s01 a b c d := by unfold vac; rw [mul_comm a b]
  s12 a b c d := by unfold vac; rw [mul_right_comm a b c]
  s23 a b c d := by unfold vac; rw [mul_right_comm (a * b) c d]
  spec b c d _ _ _ := by
    refine ⟨Unit, fun _ => l ^ (b * c * d), (), fun _ => by positivity, fun _ => le_rfl,
      by positivity, fun t _ => ?_⟩
    have e : vac l t b c d = ∑ _i : Unit, (l ^ (b * c * d)) ^ t := by
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, vac,
        ← pow_mul]
      ring_nf
    show HasSum _ (vac l t b c d)
    rw [e]; exact hasSum_fintype _

/-- `Z` with one more state. -/
def shadow (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (l : ℝ) : ℕ → ℕ → ℕ → ℕ → ℝ :=
  fun a b c d => Z a b c d + vac l a b c d

theorem shadow_symSpec (h : SymSpec Z) {l : ℝ} (hl : 0 < l) : SymSpec (shadow Z l) :=
  symSpec_add h (vac_symSpec hl)

/-- The half box and the full box at scale `L`, in units of the added state. -/
def nh (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (l : ℝ) (L : ℕ) : ℝ := Z L (2 * L) (2 * L) (2 * L) / vac l L (2 * L) (2 * L) (2 * L)
def nf (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (l : ℝ) (L : ℕ) : ℝ :=
  Z (2 * L) (2 * L) (2 * L) (2 * L) / vac l (2 * L) (2 * L) (2 * L) (2 * L)

theorem pos_of (h : SymSpec Z) {a L : ℕ} (ha : 2 ≤ a) (hL : 2 ≤ L) :
    0 < Z a (2 * L) (2 * L) (2 * L) :=
  (h.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)).pos ha

theorem vac_double (l : ℝ) (L : ℕ) : vac l (2 * L) (2 * L) (2 * L) (2 * L) = vac l L (2 * L) (2 * L) (2 * L) ^ 2 := by
  unfold vac; rw [← pow_mul]; congr 1; ring

/-- The defect in units of the added state. -/
theorem iso_eq (h : SymSpec Z) {l : ℝ} (hl : 0 < l) {L : ℕ} (hL : 2 ≤ L) :
    iso Z L = 2 * Real.log (nh Z l L) - Real.log (nf Z l L) := by
  have p := pos_of h hL hL
  have q := pos_of h (by omega : 2 ≤ 2 * L) hL
  have v : 0 < vac l L (2 * L) (2 * L) (2 * L) := by unfold vac; positivity
  unfold iso A4 Af nh nf
  rw [vac_double, Real.log_div p.ne' v.ne', Real.log_div q.ne' (by positivity), Real.log_pow]
  push_cast; ring

theorem iso_shadow (h : SymSpec Z) {l : ℝ} (hl : 0 < l) {L : ℕ} (hL : 2 ≤ L) :
    iso (shadow Z l) L = 2 * Real.log (nh Z l L + 1) - Real.log (nf Z l L + 1) := by
  rw [iso_eq (shadow_symSpec h hl) hl hL]
  have v : ∀ a, vac l a (2 * L) (2 * L) (2 * L) ≠ 0 := fun a => by unfold vac; positivity
  unfold nh nf shadow
  rw [add_div, add_div, div_self (v _), div_self (v _)]

/-- **While `Z` is at least `K` times the added state, the defect moves by at most `2/K`.** -/
theorem shadow_window (h : SymSpec Z) {l : ℝ} (hl : 0 < l) {L : ℕ} (hL : 2 ≤ L) {K : ℝ} (hK : 0 < K)
    (h1 : K ≤ nh Z l L) (h2 : K ≤ nf Z l L) : |iso (shadow Z l) L - iso Z L| ≤ 2 / K := by
  have key : ∀ x, K ≤ x → 0 ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ 1 / K := by
    intro x hx
    have hx0 : 0 < x := hK.trans_le hx
    refine ⟨sub_nonneg.2 (Real.log_le_log hx0 (by linarith)), ?_⟩
    rw [← Real.log_div (by positivity) hx0.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_div, div_self hx0.ne', add_sub_cancel_left]
    exact one_div_le_one_div_of_le hK hx
  obtain ⟨a1, a2⟩ := key _ h1
  obtain ⟨b1, b2⟩ := key _ h2
  have e : (2 : ℝ) / K = 2 * (1 / K) := by ring
  have hK' : 0 < 1 / K := by positivity
  rw [iso_shadow h hl hL, iso_eq h hl hL, abs_le, e]
  constructor <;> linarith

/-- **Once `Z` tends to the added state, the defect stops at `log 2`.** -/
theorem shadow_limit (h : SymSpec Z) {l : ℝ} (hl : 0 < l) {L : ℕ} (hL : 2 ≤ L)
    (h1 : Tendsto (fun j : ℕ => nh Z l (2 ^ j * L)) atTop (𝓝 1))
    (h2 : Tendsto (fun j : ℕ => nf Z l (2 ^ j * L)) atTop (𝓝 1)) :
    Tendsto (fun j : ℕ => iso (shadow Z l) (2 ^ j * L)) atTop (𝓝 (Real.log 2)) := by
  have g : ∀ j : ℕ, iso (shadow Z l) (2 ^ j * L) =
      2 * Real.log (nh Z l (2 ^ j * L) + 1) - Real.log (nf Z l (2 ^ j * L) + 1) := fun j =>
    iso_shadow h hl (hL.trans (Nat.le_mul_of_pos_left L (by positivity)))
  simp only [g]
  have e : Real.log 2 = 2 * Real.log (1 + 1) - Real.log (1 + 1) := by norm_num; ring
  rw [e]
  exact (((h1.add_const 1).log (by norm_num)).const_mul 2).sub ((h2.add_const 1).log (by norm_num))

/-- A rule over `k` scales holds for all families: if the defects at `L, 2L, …, 2^(k-1) L` satisfy `R`, the defect
goes to `0` along the doublings of `L`. -/
def Forces (k : ℕ) (R : (Fin k → ℝ) → Prop) : Prop :=
  ∀ Z, SymSpec Z → ∀ L, 2 ≤ L → R (fun i => iso Z (2 ^ (i : ℕ) * L)) →
    Tendsto (fun j : ℕ => iso Z (2 ^ j * L)) atTop (𝓝 0)

/-- **No rule over finitely many scales.** Let `Z` be any family (SU(2), say) that in units of `l^V` is at least `K` at
the `k` scales seen by the rule and tends to `1` at large scales. If `R` accepts everything within `2/K` of the
defects of `Z`, then `R` does not hold for all families. -/
theorem no_rule {k : ℕ} {R : (Fin k → ℝ) → Prop} (h : SymSpec Z) {l K : ℝ} (hl : 0 < l) (hK : 0 < K)
    {L : ℕ} (hL : 2 ≤ L) (hw : ∀ i : Fin k, K ≤ nh Z l (2 ^ (i : ℕ) * L) ∧ K ≤ nf Z l (2 ^ (i : ℕ) * L))
    (h1 : Tendsto (fun j : ℕ => nh Z l (2 ^ j * L)) atTop (𝓝 1))
    (h2 : Tendsto (fun j : ℕ => nf Z l (2 ^ j * L)) atTop (𝓝 1))
    (hR : ∀ w : Fin k → ℝ, (∀ i : Fin k, |w i - iso Z (2 ^ (i : ℕ) * L)| ≤ 2 / K) → R w) : ¬ Forces k R := by
  intro hF
  have a := hF _ (shadow_symSpec h hl) L hL (hR _ fun i => shadow_window h hl
    (hL.trans (Nat.le_mul_of_pos_left L (by positivity))) hK (hw i).1 (hw i).2)
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne (tendsto_nhds_unique a (shadow_limit h hl hL h1 h2))

/-- **Two copies of the vacuum.** `2 Z` has the drops of `Z` at every scale, and its defect is never below `log 2`. -/
theorem double_window (h : SymSpec Z) {L : ℕ} (hL : 2 ≤ L) :
    SymSpec (fun a b c d => 2 * Z a b c d) ∧
      iso (fun a b c d => 2 * Z a b c d) L = iso Z L + Real.log 2 ∧
      Real.log 2 ≤ iso (fun a b c d => 2 * Z a b c d) L := by
  have e : iso (fun a b c d => 2 * Z a b c d) L = iso Z L + Real.log 2 := by
    have p := pos_of h hL hL
    have q := pos_of h (by omega : 2 ≤ 2 * L) hL
    unfold iso A4 Af
    simp only
    rw [Real.log_mul two_ne_zero p.ne', Real.log_mul two_ne_zero q.ne']; ring
  refine ⟨?_, e, by rw [e]; linarith [iso_nonneg h hL]⟩
  have := symSpec_add h h
  simpa only [← two_mul] using this

/-! ## Cut-off concavity -/

/-- The next defect is at most the linear extrapolation, or the end point `δ`. -/
def CutConcave (δ : ℝ) (u : ℕ → ℝ) : Prop := ∀ k, u (k + 2) ≤ max (2 * u (k + 1) - u k) δ

/-- One drop by `η` and cut-off concavity bring `u` to `δ` within `n` further doublings, if `u 1 - n η ≤ δ`. -/
theorem exists_le_of_cut {δ η : ℝ} {u : ℕ → ℝ} (h : CutConcave δ u) (h1 : u 1 ≤ u 0 - η) {n : ℕ}
    (hn : u 1 - n * η ≤ δ) : ∃ j ≤ n + 1, u j ≤ δ := by
  have key : ∀ k, (∃ j ≤ k + 1, u j ≤ δ) ∨ (u (k + 1) ≤ u k - η ∧ u (k + 1) ≤ u 1 - k * η) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨h1, by simp⟩
    | succ k ih =>
      rcases ih with ⟨j, hj, hz⟩ | ⟨a, b⟩
      · exact Or.inl ⟨j, by omega, hz⟩
      · rcases le_max_iff.1 (h k) with c | c
        · refine Or.inr ⟨by linarith, ?_⟩
          push_cast; linarith
        · exact Or.inl ⟨k + 2, le_rfl, c⟩
  rcases key n with h2 | ⟨-, h2⟩
  · exact h2
  · exact ⟨n + 1, le_rfl, h2.trans hn⟩

/-- **Cut-off concavity is not a consequence of the spectral form and the symmetry.** The family `2 + 2 h^V` drops, and its
defect is never below `log 2`; so concavity with end point `0.05` fails along its doublings. -/
theorem cut_concave_not_spectral {L : ℕ} (hL : 2 ≤ L) : ∃ Z, SymSpec Z ∧ iso Z (2 * L) < iso Z L ∧
    (∀ M, 2 ≤ M → Real.log 2 ≤ iso Z M) ∧ ¬ CutConcave 0.05 (fun j => iso Z (2 ^ j * L)) := by
  have hg := gas_symSpec 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hd := fun M hM => double_window (L := M) hg hM
  have hlog : (0.05 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hdrop : iso (gas 1 (1 / 2)) (2 * L) < iso (gas 1 (1 / 2)) L := by
    have f : ∀ x : ℝ, 0 < x → x < 1 → 2 * Real.log (1 + x) - Real.log (1 + x ^ 2) =
        Real.log ((1 + x) ^ 2 / (1 + x ^ 2)) := fun x h0 h1 => by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    set x : ℝ := (1 / 2 : ℝ) ^ (8 * L ^ 4) with hx
    have x0 : 0 < x := by positivity
    have x1 : x < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
    have e : (1 / 2 : ℝ) ^ (8 * (2 * L) ^ 4) = x ^ 16 := by rw [hx, ← pow_mul]; ring_nf
    have y0 : 0 < x ^ 16 := by positivity
    have y1 : x ^ 16 < x := by
      calc x ^ 16 < x ^ 1 := pow_lt_pow_right_of_lt_one₀ x0 x1 (by norm_num)
        _ = x := pow_one x
    rw [iso_gas, iso_gas, e]
    push_cast
    rw [one_mul, one_mul, one_mul, one_mul, f _ y0 (y1.trans x1), f _ x0 x1]
    refine Real.log_lt_log (by positivity) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (sub_pos.2 y1) (sub_pos.2 (mul_lt_one_of_nonneg_of_lt_one_left y0.le (y1.trans x1) x1.le))]
  refine ⟨_, (hd L hL).1, ?_, fun M hM => (hd M hM).2.2, fun hc => ?_⟩
  · rw [(hd L hL).2.1, (hd (2 * L) (by omega)).2.1]; linarith
  set u : ℕ → ℝ := fun j => iso (fun a b c d => 2 * gas 1 (1 / 2) a b c d) (2 ^ j * L) with hu
  have hη : 0 < u 0 - u 1 := by
    simp only [hu, pow_zero, one_mul, pow_one]
    rw [(hd L hL).2.1, (hd (2 * L) (by omega)).2.1]; linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((u 1 - 0.05) / (u 0 - u 1))
  rw [div_le_iff₀ hη] at hn
  obtain ⟨j, -, hj⟩ := exists_le_of_cut hc (η := u 0 - u 1) (by linarith) (n := n) (by linarith)
  have := (hd (2 ^ j * L) (hL.trans (Nat.le_mul_of_pos_left L (by positivity)))).2.2
  linarith

end YangMills.TrackMS

#print axioms YangMills.TrackMS.no_rule
#print axioms YangMills.TrackMS.double_window
#print axioms YangMills.TrackMS.cut_concave_not_spectral
#print axioms YangMills.TrackMS.exists_le_of_cut
