import MassGap.GradedDefectMix
import MassGap.GradedDefectMoment
import MassGap.GradedDefectPhase

/-! # Settling of the moments from the graded criterion in several sectors

**The mass gap is not proved.** `LabelledCore` is **open**: the graded criterion in every sector, with constants that do not depend on
the torus, and smooth configurations that agree near time `0` for two sectors with the same label.

* `smear_settle`: `settle` for the smeared words, on one torus;
* `pairDecay_of_labelled`: `PairDecay`. There is no growth clause and no comparison of partition functions. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Defect
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra Clustering
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

attribute [local irreducible] block

/-! ## One torus -/

/-- The thermal bound of a block, in the form that `settle` uses. -/
theorem SliceLabels.trace_le {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} {M : Type} (Λ : SliceLabels S G M)
    (hβ : 0 ≤ C.beta N p) (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {R : ℕ}
    (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (pos : ∀ j (i : Site (C.period p)) U, 0 < (S.sector j).density U →
      0 < ∫ W, (S.sector j).density (glue (linkCell (C.period p) (C.denominator N)) (ball i R) U W) ∂(Measure.pi fun _ => C.haar))
    {δ c₀ B φ₀ : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c₀) (hc1 : c₀ < 1) (hB : 0 < B) (hφ : 0 ≤ φ₀)
    (small : amplify R c₀ * B * φ₀ ≤ δ) {h : S.J → Site (C.period p) → Configuration g (side C N p) → ℝ}
    (gr : ∀ j, (S.sector j).Graded R δ c₀ B φ₀ (h j)) {q : ℕ} {L : ℝ} (hL : 0 ≤ L) (calm : Λ.Calm h q L)
    {s : ℕ} (hs : (C.period p : ℕ) = 2 * s) {κ x : ℝ} (κ0 : 0 < κ) (oκ : offCore C N p G ≤ κ ^ 2) (κ1 : κ ≤ 1) (x1 : x ≤ 1)
    (err : 4 * (4 * (jointError (C.period p) R δ c₀ s + agreeError (C.period p) R δ c₀ B L q) + 6 * κ) ≤ x)
    (m : M) (hm : κ ≤ mass C.haar (C.beta N p) (Λ.A m)) :
    haveI := C.probability
    Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m) ≤
      (1 + x) * ‖block (G := toUGroup g) hβ (Λ.meas m)‖ ^ (side C N p).val := by
  haveI := C.probability; haveI := C.invariantHaar
  have n0 := (C.denominator N).pos
  have s0 : 0 < s := by omega
  have sn : 2 ≤ s * (C.denominator N : ℕ) := by
    have : 2 ≤ s := by omega
    exact this.trans (Nat.le_mul_of_pos_right _ n0)
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = s * C.denominator N := ⟨s * C.denominator N - 1, by omega⟩
  have hl : (side C N p).val = 2 * (k + 1) := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [hk, PNat.mul_coe, hs, mul_assoc]
  have pm := κ0.trans_le hm
  have o0 : 0 ≤ offCore C N p G := by rw [offCore_eq C N p hG]; exact measureReal_nonneg
  have om : offCore C N p G / mass C.haar (C.beta N p) (Λ.A m) ≤ κ := by
    rw [div_le_iff₀ pm]
    calc _ ≤ κ ^ 2 := oκ
      _ = κ * κ := pow_two κ
      _ ≤ _ := mul_le_mul_of_nonneg_left hm κ0.le
  have om' : offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m) := by
    refine oκ.trans (le_trans ?_ hm); nlinarith
  have J0 : 0 ≤ jointError (C.period p) R δ c₀ s := by
    have : 0 < 1 - c₀ := by linarith
    unfold jointError; positivity
  have A0 : 0 ≤ agreeError (C.period p) R δ c₀ B L q := by
    have : 0 < 1 - c₀ := by linarith
    unfold agreeError; positivity
  set η := 4 * (jointError (C.period p) R δ c₀ s + agreeError (C.period p) R δ c₀ B L q) + 6 * κ with hη
  have η0 : 0 ≤ η := by positivity
  have t := block_trace_le C.haar (l := side C N p) hβ (Λ.meas m) pm (m := k) (by omega) hl 0 (η := η) (by linarith) fun F mF hF => by
    rw [zero_add, hk]
    refine (Λ.block_tv hG cov hR pos hδ hc hc1 hB hφ small gr hL calm hs m pm om' mF hF).trans ?_
    rw [hη]; linarith
  have x0 : 0 ≤ x := by linarith
  have q1 : 1 ≤ (1 + x) * (1 - η) ^ 2 := by nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), sq_nonneg η, mul_nonneg x0 (sq_nonneg η)]
  have Z0 : 0 ≤ Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m) :=
    mul_nonneg (YangMills.partitionFunction_pos C.haar hβ _).le pm.le
  calc _ ≤ (1 + x) * (1 - η) ^ 2 * (Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m)) := le_mul_of_one_le_left Z0 q1
    _ = (1 + x) * ((1 - η) ^ 2 * (Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-- `settle` for smeared words. -/
theorem smear_settle (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p) {M : Type} [Fintype M]
    {A : M → Set (SConfigG (toUGroup g) (Sl (side C N p)))} (hA : ∀ m, MeasurableSet (A m))
    (dis : Pairwise fun m m' => Disjoint (A m) (A m')) {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (tr : haveI := C.probability
      ∀ m, κ ≤ mass C.haar (C.beta N p) (A m) → Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (A m) ≤
        (1 + Real.exp (-(r * C.mesh N)) ^ (side C N p).val) * ‖block (G := toUGroup g) hβ (hA m)‖ ^ (side C N p).val)
    {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (lv : ∀ i, LawsAt C star' N p (v i)) (lq : ∀ i, LawsAt C star' N p (pairTokens star' v i))
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s s' c R₁ R₂ R₃ R₂' R₃' : ℕ} (hs : 1 ≤ s) (hss : s ≤ s')
    (hg : PosTime (lateTest (pairTest f hf s) c)) (hg' : PosTime (lateTest (pairTest f hf s') c))
    (h1 : Inside f R₁) (h2 : Inside (pairTest f hf s) R₂) (h3 : Inside (lateTest (pairTest f hf s) c) R₃)
    (h2' : Inside (pairTest f hf s') R₂') (h3' : Inside (lateTest (pairTest f hf s') c) R₃') (hc : R₁ + 1 ≤ c)
    (p1 : 2 * (R₁ + s') ≤ (C.period p : ℕ)) (p2 : 2 * (R₂ + c) ≤ (C.period p : ℕ)) (p3 : 2 * (R₃ + 1) ≤ (C.period p : ℕ))
    (p2' : 2 * (R₂' + c) ≤ (C.period p : ℕ)) (p3' : 2 * (R₃' + 1) ≤ (C.period p : ℕ))
    (p4 : 2 * c + 2 * s' + 2 * R₁ + 5 ≤ (C.period p : ℕ))
    {k : ℕ} (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {ε : ℝ} (hε : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i))
    (k1 : k ≤ ε * (C.denominator N : ℕ)) (k2 : k ≤ (C.denominator N : ℕ)) {b ζ : ℝ} (hb : ∀ U, ‖word C N p v f U‖ ≤ b)
    (e4 : b ^ 4 * (1 - ∑ m, mass C.haar (C.beta N p) (A m)) ≤ ζ) (e2 : b ^ 2 * (1 - ∑ m, mass C.haar (C.beta N p) (A m)) ≤ ζ) :
    ‖C.smear N p (pairTokens star' v) (pairTest f hf s) - C.smear N p (pairTokens star' v) (pairTest f hf s')‖ ≤
      (2 * Real.exp (-(r * ((s : ℝ) - 1))) + 8 * √(Real.exp (-(r * (C.period p : ℕ))))) *
          (‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ζ) +
        √(Real.exp (-(r * (C.period p : ℕ)))) * (Fintype.card M *
          (√(‖C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s) c) hg 1)‖ + ζ) +
            √(‖C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s') c) hg' 1)‖ + ζ))) +
        Fintype.card M * (2 * b ^ 2 * κ) + 2 * ζ := by
  haveI := C.probability; haveI := C.invariantHaar
  have hD := (C.denominator N).pos
  obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = (R₁ + 1) * (C.denominator N : ℕ) :=
    ⟨(R₁ + 1) * (C.denominator N : ℕ) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hD)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * c + 1 = v₀ + 2 * (R₁ + 1) := ⟨2 * c + 1 - 2 * (R₁ + 1), by omega⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, (C.period p : ℕ) = u₀ + (2 * c + 1) + 2 * s + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s + 2 * (R₁ + 1)), by omega⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, (C.period p : ℕ) = u₁ + (2 * c + 1) + 2 * s' + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s' + 2 * (R₁ + 1)), by omega⟩
  have hside : (side C N p).val = C.period p * C.denominator N := PNat.mul_coe _ _
  have hle : (R₁ + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.mul_le_mul_right _ (by omega)
  have cw := continuous_word (N := N) (p := p) reg v f
  haveI := borel_configuration (g := g) (side C N p)
  obtain ⟨F, K, hF, hK, hW⟩ := window_of_local m' cw
    (word_local hk (ε := ε) (R := R₁) (fun z hz i => ⟨hε z hz i, (abs_lt.1 (h1 z hz i)).2⟩) k1 k2 hle hm')
  have hmesh := mesh_pos (C := C) (N := N)
  have ρ1 : Real.exp (-(r * C.mesh N)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hr hmesh).le)
  have two : ∀ {u : ℕ}, 2 * 1 ≤ u → 2 ≤ u * (C.denominator N : ℕ) := fun h => (by omega : 2 ≤ _).trans (Nat.le_mul_of_pos_right _ hD)
  have mul1 := mesh_mul (C := C) (N := N) 1
  push_cast at mul1
  rw [one_mul] at mul1
  have aa : ((c * C.denominator N : ℕ) : ZMod (side C N p).val) + (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val) =
      ((v₀ * C.denominator N + 2 * (m' + 1) : ℕ) : ZMod (side C N p).val) := by
    rw [hm', ← Nat.cast_add]
    congr 1
    calc c * (C.denominator N : ℕ) + (c + 1) * C.denominator N = (2 * c + 1) * C.denominator N := by ring
      _ = _ := by rw [hv₀]; ring
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = Real.exp (-(r * (C.period p : ℕ))) := by
    rw [← Real.exp_nat_mul, hside, Nat.cast_mul]
    congr 1
    linear_combination (-(r * ((C.period p : ℕ) : ℝ))) * mul1
  have h := settle C.haar (l := side C N p) (J := M) (B := A) (ρ := Real.exp (-(r * C.mesh N))) hβ hA dis hκ (Real.exp_pos _).le ρ1 tr
    (m := m') hF hK cw.measurable hb hW (θ := Real.exp (-(r * (C.period p : ℕ)))) (ε := ζ)
    (S := s * C.denominator N) (S' := s' * C.denominator N) (D := 1 * C.denominator N) (u := u₀ * C.denominator N)
    (v := v₀ * C.denominator N) (u' := u₁ * C.denominator N) (v' := v₀ * C.denominator N)
    (a := ((c * C.denominator N : ℕ) : ZMod (side C N p).val)) (a' := (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val))
    (d := ((c * C.denominator N : ℕ) : ZMod (side C N p).val)) (d' := (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val))
    (by omega) (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ hss) (two (by omega)) (Nat.mul_pos (by omega) hD)
    (two (by omega)) (Nat.mul_pos (by omega) hD)
    (by rw [hm', hside, hu₀, hv₀]; ring) (by rw [hm', hside, hu₁, hv₀]; ring) aa aa rl.le
    (Real.exp_le_one_iff.2 (by have : 0 ≤ r * (C.period p : ℕ) := by positivity
                               linarith)) e4 e2
  have hrate : Real.exp (-(r * C.mesh N)) ^ (s * (C.denominator N : ℕ) - 1 * C.denominator N) = Real.exp (-(r * ((s : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub hs]
    congr 1
    push_cast
    linear_combination (-(r * ((s : ℝ) - 1))) * mul1
  have pair : ∀ s' : ℕ, 2 * (R₁ + s') ≤ (C.period p : ℕ) →
      C.smear N p (pairTokens star' v) (pairTest f hf s') =
        ∫ V, refl2 (word C N p v f) ((s' * C.denominator N : ℕ) : ZMod (side C N p).val) V
          ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun s' hs' => by
    rw [smear_eq_word reg hβ]
    congr 1
    funext U
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) h1 s' (by exact_mod_cast hs') U
  have four : C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s) c) hg 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => word_four lv lq hf h1 h2 h3 (by omega) p2 p3 U))
  have four' : C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s') c) hg' 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => word_four lv lq hf h1 h2' h3' p1 p2' p3' U))
  rw [pair s (by omega), pair s' p1, pair 1 (by omega), four, four', ← hrate]
  exact h

/-! ## All tori -/

/-- **OPEN. The graded criterion in the sectors, with labels.** The constants are uniform in the period and the spacing. The labels and
the smooth configurations are a theorem for the flux sectors (`labelledCore_of_rule`). There the only open part is the graded criterion
for one density. -/
def LabelledCore (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) (G : ∀ N p, Set (Configuration g (side C N p))) (M : Type) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ : ℝ) (K : ℕ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ h : (S N p).J → Site (C.period p) → Configuration g (side C N p) → ℝ,
        (∀ j, ((S N p).sector j).Graded R δ c₀ B φ₀ (h j)) ∧
          ∃ Λ : SliceLabels (S N p) (G N p) M, Λ.Calm h ((C.period p : ℕ) / 4 - 1) (K * ((C.period p : ℕ) : ℝ) ^ K)

/-- The errors at large period are absorbed by half of the rate. -/
theorem errors_small (R K : ℕ) {δ c₀ B : ℝ} (hδ : 0 < δ) (hc1 : c₀ < 1) (hB : 0 < B) : ∀ᶠ x : ℝ in atTop, ∀ P s q : ℕ, (P : ℝ) = x →
    P = 2 * s → P ≤ 4 * (q + 2) → 16 * (jointError P R δ c₀ s + agreeError P R δ c₀ B (K * (P : ℝ) ^ K) q) ≤
      Real.exp (-(boxRate R (healRate δ c₀) / 8 * P)) / 2 := by
  set b := boxRate R (healRate δ c₀) with hb
  have b0 : 0 < b := boxRate_pos R (healRate_pos hδ hc1)
  have u0 : 0 < 1 - c₀ := by linarith
  set E := Real.exp (healRate δ c₀)
  set Q := Real.exp (2 * b) with hQ
  have ρ : 0 < b / 8 := by positivity
  have t1 := eventually_poly_exp (2 * (E * 2 + 1)) 4 ρ (show (0 : ℝ) < 1 / 160 by norm_num)
  have t2 := eventually_poly_exp (2 * E * (2 / (1 - c₀))) 8 ρ (show (0 : ℝ) < 1 / 160 by norm_num)
  have t3 := eventually_poly_exp ((4 * E * (1 + 1 / (1 - c₀)) + 2) * Q) 4 ρ (show (0 : ℝ) < 1 / 160 by norm_num)
  have t4 := eventually_poly_exp (4 * E * (K / B) * Q) (4 + K) ρ (show (0 : ℝ) < 1 / 160 by norm_num)
  filter_upwards [t1, t2, t3, t4, eventually_ge_atTop (0 : ℝ)] with x t1 t2 t3 t4 x0 P s q hx hs hq
  set z := Real.exp (-(b / 8 * x)) with hz
  have z0 : 0 < z := Real.exp_pos _
  have sx : (s : ℝ) = x / 2 := by rw [← hx, hs]; push_cast; ring
  have qx : x / 4 - 2 ≤ q := by
    have : (P : ℝ) ≤ 4 * (q + 2) := by exact_mod_cast hq
    rw [hx] at this; linarith
  have j1 : Real.exp (-(b * s)) ≤ z * z := by
    rw [hz, ← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [sx]; nlinarith [mul_nonneg b0.le x0])
  have a1 : Real.exp (-(b * q)) ≤ Q * (z * z) := by
    rw [hz, hQ, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left qx b0.le])
  have e1 : jointError P R δ c₀ s ≤ (2 * (E * 2 + 1) * x ^ 4 * z + 2 * E * (2 / (1 - c₀)) * x ^ 8 * z) * z := by
    unfold jointError
    rw [hx]
    refine (mul_le_mul_of_nonneg_left j1 (by positivity)).trans (le_of_eq ?_)
    ring
  have e2 : agreeError P R δ c₀ B (K * (P : ℝ) ^ K) q ≤
      ((4 * E * (1 + 1 / (1 - c₀)) + 2) * Q * x ^ 4 * z + 4 * E * (K / B) * Q * x ^ (4 + K) * z) * z := by
    unfold agreeError
    rw [hx]
    refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq ?_)
    rw [pow_add]; field_simp; ring
  have m1 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add t1 t2) (add_le_add t3 t4)) z0.le
  have m2 := add_le_add e1 e2
  rw [← add_mul] at m2
  have m3 := m2.trans (m1.trans (le_of_eq (show ((1 : ℝ) / 160 + 1 / 160 + (1 / 160 + 1 / 160)) * z = z / 40 by ring)))
  have ez : Real.exp (-(b / 8 * (P : ℝ))) = z := by rw [hx]
  rw [ez]
  linarith

/-- **The pair moments settle**, from the graded criterion in the sectors. The open input is `core`. -/
theorem pairDecay_of_labelled (real : Upstream.Realizes C) {S : ∀ N p, LocalSectors C N p}
    {G : ∀ N p, Set (Configuration g (side C N p))} (hG : ∀ N p, MeasurableSet (G N p)) (pos : CorePositive C S) {M : Type} [Fintype M]
    (core : LabelledCore C S G M) (cov : CoreCovered C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.PairDecay m := by
  obtain ⟨R, δ, c₀, B, φ₀, K, hδ, hc, hc1, hB, hφ, small, box⟩ := core
  set r := boxRate R (healRate δ c₀) / 8 with hr
  have r0 : 0 < r := by have := boxRate_pos R (healRate_pos hδ hc1); positivity
  refine ⟨r, r0, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  have even : ∀ p, 2 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => dvd_trans (by norm_num) (tr.periodFour p)
  obtain ⟨B₁, b₁⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  refine ⟨2 * Real.exp r * (|B₁| + 1), fun s s' hs hss η hη => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨R₂', hR₂'⟩ := exists_time_bound (pairTest f hf s')
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s hR₁ (Nat.le_succ _)
  have hg' : PosTime (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s' hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨R₃', hR₃'⟩ := exists_time_bound (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R := fun h z hz => h z (subset_tsupport _ hz)
  obtain ⟨B₂, b₂⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  obtain ⟨B₃, b₃⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) hg' 1)
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  let θ : ℕ → ℝ := fun p => Real.exp (-(r * (C.period p : ℕ)))
  have hθ : Tendsto (fun p => √(θ p)) atTop (𝓝 0) := by
    have h0 : Tendsto θ atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h
  set Y := 8 * (|B₁| + 1) + Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1)) with hY
  have herr : Tendsto (fun p => √(θ p) * Y) atTop (𝓝 0) := by simpa using hθ.mul_const Y
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [box, cov, rare n v f hf 4, b₁, b₂, b₃, hperR.eventually (errors_small R K hδ hc1 hB),
    herr.eventually_le_const (half_pos hη),
    hper.eventually_ge_atTop (2 * R + 4 + 2 * (R₁ + s') + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) + 2 * (R₂' + (R₁ + 1)) + 2 * (R₃' + 1) +
      (2 * (R₁ + 1) + 2 * s' + 2 * R₁ + 5))] with p box cov rare c1 c2 c3 errs hη' hP
  have x0 : 0 < θ p := Real.exp_pos _
  have x1 : θ p ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ r * (C.period p : ℕ) := by positivity
                                                 linarith)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (θ p / 48) (η / 2 / (2 * Fintype.card M + 2)) := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; exact lt_min (by positivity) (by positivity)
  have ζ1 : ζ ≤ θ p / 48 := by rw [hζ]; exact min_le_left _ _
  have ζ2 : (2 * Fintype.card M + 2) * ζ ≤ η / 2 := by
    have h := min_le_right (θ p / 48) (η / 2 / (2 * Fintype.card M + 2))
    rw [← hζ, le_div_iff₀ (by positivity)] at h
    linarith
  have ζl : ζ ≤ 1 := by linarith
  refine (box.and_eventually (cov.and ((rare (ζ ^ 2) (by positivity)).and (c1.and (c2.and (c3.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => hlaws (v i)).and ((eventually_all.2 fun i => hlaws (pairTokens star' v i)).and
      (((hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ)).and (hden.eventually_ge_atTop (k₀ : ℝ)))))))))))).mono ?_
  rintro N ⟨⟨h, gr, Λ, calm⟩, cov, ⟨b, hb1, hb, hbo⟩, d1, d2, d3, hβ, lv, lq, k1, k2⟩
  have b0 : 0 < b := by linarith
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  set κ := ζ / b ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have κζ : κ ≤ ζ := div_le_self ζ0.le b2
  have oκ : offCore C N p (G N p) ≤ κ ^ 2 := by
    rw [hκ, div_pow, le_div_iff₀ (by positivity)]
    calc _ = b ^ 4 * offCore C N p (G N p) := by ring
      _ ≤ _ := hbo
  obtain ⟨t, ht⟩ := even p
  have pr : ((C.period p : ℕ) : ℝ) * C.mesh N * (C.denominator N : ℕ) = (C.period p : ℕ) := by
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this
    linear_combination ((C.period p : ℕ) : ℝ) * this
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = θ p := by
    rw [← Real.exp_nat_mul, show ((side C N p).val : ℝ) = (C.period p : ℕ) * (C.denominator N : ℕ) by
      rw [← Nat.cast_mul]; exact congrArg _ (PNat.mul_coe _ _)]
    show _ = Real.exp _
    congr 1
    linear_combination (-r) * pr
  have ke : 0 ≤ (K : ℝ) * ((C.period p : ℕ) : ℝ) ^ K := by positivity
  have er := errs (C.period p) t ((C.period p : ℕ) / 4 - 1) rfl ht (by omega)
  have er' : 16 * (jointError (C.period p) R δ c₀ t + agreeError (C.period p) R δ c₀ B (K * ((C.period p : ℕ) : ℝ) ^ K) ((C.period p : ℕ) / 4 - 1)) ≤
      θ p / 2 := er
  have u := Λ.uncovered (hG N p) cov
  have o0 : 0 ≤ offCore C N p (G N p) := by
    haveI := C.probability
    haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
    rw [offCore_eq C N p (hG N p)]; exact measureReal_nonneg
  have ζq : ζ ^ 2 ≤ ζ := by rw [pow_two]; exact mul_le_of_le_one_left ζ0.le ζl
  have b24 : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have main := smear_settle (N := N) (p := p) reg (hβ p).le Λ.meas Λ.disj κ0 r0 (fun m hm => by
      rw [rl]
      exact Λ.trace_le (hβ p).le (hG N p) cov (by omega) (fun j i U hU => pos N p j R i U hU) hδ hc hc1 hB hφ small gr ke calm ht κ0 oκ
        (κζ.trans ζl) x1 (by linarith) m hm)
    (fun i => lv i p) (fun i => lq i p) hf (s := s) (s' := s') (c := R₁ + 1) hs hss hg hg' (ins hR₁) (ins hR₂) (ins hR₃) (ins hR₂') (ins hR₃')
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i => hk₀ i N p)
    (fun z hz => hε' z (subset_tsupport _ hz)) k1 (by exact_mod_cast k2) hb (ζ := ζ)
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans (hbo.trans ζq))
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans ((mul_le_mul_of_nonneg_right b24 o0).trans (hbo.trans ζq)))
  refine main.trans ?_
  have g1 : ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ζ ≤ |B₁| + 1 := add_le_add (d1.trans (le_abs_self _)) ζl
  have g2 := Real.sqrt_le_sqrt (add_le_add (d2.trans (le_abs_self _)) ζl)
  have g3 := Real.sqrt_le_sqrt (add_le_add (d3.trans (le_abs_self _)) ζl)
  have eκ : 2 * b ^ 2 * κ = 2 * ζ := by rw [hκ]; field_simp
  have ex : Real.exp (-(r * ((s : ℝ) - 1))) = Real.exp r * Real.exp (-(r * s)) := by rw [← Real.exp_add]; congr 1; ring
  rw [eκ, ex]
  have st : 0 ≤ √(θ p) := Real.sqrt_nonneg _
  have f1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p) by positivity)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add g2 g3) (Nat.cast_nonneg (α := ℝ) (Fintype.card M))) st
  have f3 : √(θ p) * Y = 8 * √(θ p) * (|B₁| + 1) + √(θ p) * (Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1))) := by rw [hY]; ring
  have f4 : (2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p)) * (|B₁| + 1) =
      2 * Real.exp r * (|B₁| + 1) * Real.exp (-(r * s)) + 8 * √(θ p) * (|B₁| + 1) := by ring
  rw [f4] at f1
  have hη'' : √(θ p) * Y ≤ η / 2 := hη'
  refine (add_le_add (add_le_add (add_le_add f1 f2) le_rfl) le_rfl).trans ?_
  linarith

end YangMills.Defect

#print axioms YangMills.Defect.smear_settle
#print axioms YangMills.Defect.pairDecay_of_labelled
