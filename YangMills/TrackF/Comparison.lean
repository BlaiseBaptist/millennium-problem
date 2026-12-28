import YangMills.Target
import YangMills.TrackF.Groups

/-!
# Track F: the missing comparison between the true theory and the decimated one

`ZW G f z N` is the partition function on the torus `Π ℤ/N_μ` with plaquette weight `f` and the
central twist `z` on the sheet `{(x; 0, 1) : x₀ = x₁ = 0}` (`z = 1`: no twist).

Two comparison statements are written as `Prop`s. NEITHER IS PROVED, for any group:

* `DecimationComparison G b`: along infinitely many block scales the true defect is at most the
  defect of the decimated weight on the fixed torus of size 256, up to `0.05`.
  `su2AllCouplings_of_comparison`: this implies T2.
* `TwistComparison G z b M`: Tomboulis's inequality (5.22) of arXiv:0707.2179.
  `vortex_ratio_tendsto_of_twistComparison`: this implies that the vortex free energy vanishes.

Both implications hold verbatim for U(1) (`u1_seed_of_comparison`, `u1_twistComparison_false_of`).
For the twist, the U(1) conclusion contradicts the Coulomb phase, which enters as an explicit
hypothesis. For the seed, failure in the Coulomb phase is expected but we have no reference or proof.
So a proof of the twist comparison must use a property of SU(2) that U(1) does not have; the
recursion supplies none.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Filter Topology

noncomputable section

namespace YangMills.TrackF

variable {d : ℕ}

/-- The twist: `z` on the sheet, `1` elsewhere. -/
def twist {G : UGroup d} (z : G.carrier) {N : Fin 4 → ℕ} (p : Plaquette (QTorus N)) : G.carrier :=
  if p.dir1 = 0 ∧ p.dir2 = 1 ∧ p.site 0 = 0 ∧ p.site 1 = 0 then z else 1

/-- Partition function with plaquette weight `f` and twist `z` (`1` if a side vanishes). -/
def ZW (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    ∫ U, ∏ p : Plaquette (QTorus N), f (twist z p * plaquetteHolonomy U p)
      ∂(haarConfigG G (Site := QTorus N))
  else 1

/-- The defect for a general plaquette weight. -/
def defectW (G : UGroup d) (f : G.carrier → ℝ) (L : ℕ) : ℝ :=
  E8.seed0 (fun a b c e => Real.log (ZW G f 1 ![a, b, c, e])) L

theorem ZW_wilson (G : UGroup d) (β : ℝ) (N : Fin 4 → ℕ) :
    ZW G (wilsonW G β) 1 N = ZqG G β N := by
  unfold ZW ZqG
  split_ifs with h
  · unfold partitionG
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [twist, ite_self, one_mul, wilsonW, boltz, wilsonAction]
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    rfl
  · rfl

/-- The general defect at the Wilson weight is the defect of `Target.lean`. -/
theorem defectW_wilson (G : UGroup d) (β : ℝ) (L : ℕ) :
    defectW G (wilsonW G β) L = defect G β L := by
  unfold defectW defect R5.FwG
  simp only [ZW_wilson]

/-- Number of plaquettes. -/
def nP (N : Fin 4 → ℕ) : ℝ := 6 * ∏ μ, (N μ : ℝ)

theorem nP_nonneg (N : Fin 4 → ℕ) : 0 ≤ nP N := by unfold nP; positivity

/-- A weight close to `1` has a partition function close to `1`, twisted or not. -/
theorem ZW_bounds {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    Real.exp (-(nP N * ε)) ≤ ZW G f z N ∧ ZW G f z N ≤ Real.exp (nP N * ε) := by
  unfold ZW
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    have hcard : (Fintype.card (Plaquette (QTorus N)) : ℝ) = nP N := by
      rw [card_plaquette, nP]; push_cast; simp [ZMod.card]
    have hc : Continuous fun U : GaugeConfig G (QTorus N) =>
        ∏ p : Plaquette (QTorus N), f (twist z p * plaquetteHolonomy U p) :=
      continuous_finsetProd _ fun p _ => hf.comp (continuous_const.mul (continuous_holonomy p))
    have hint := integrable_of_cont (haarConfigG G (Site := QTorus N)) hc
    have lo : ∀ x, Real.exp (-ε) ≤ f x := fun x => by
      rw [← Real.le_log_iff_exp_le (hf0 x)]; exact (abs_le.1 (h x)).1
    have hi : ∀ x, f x ≤ Real.exp ε := fun x => by
      rw [← Real.log_le_iff_le_exp (hf0 x)]; exact (abs_le.1 (h x)).2
    have e1 : Real.exp (-(nP N * ε)) = ∏ _p : Plaquette (QTorus N), Real.exp (-ε) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard]; ring_nf
    have e2 : Real.exp (nP N * ε) = ∏ _p : Plaquette (QTorus N), Real.exp ε := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard]
    constructor
    · calc Real.exp (-(nP N * ε)) = ∫ _U, Real.exp (-(nP N * ε))
            ∂(haarConfigG G (Site := QTorus N)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hint fun U => by
          simp only [e1]
          exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun _ _ => lo _
    · calc _ ≤ ∫ _U, Real.exp (nP N * ε) ∂(haarConfigG G (Site := QTorus N)) :=
          integral_mono hint (integrable_const _) fun U => by
            simp only [e2]
            exact Finset.prod_le_prod (fun _ _ => (hf0 _).le) fun _ _ => hi _
        _ = _ := by simp
  · have := mul_nonneg (nP_nonneg N) hε
    exact ⟨Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp this⟩

theorem abs_log_ZW_le {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    |Real.log (ZW G f z N)| ≤ nP N * ε := by
  obtain ⟨h1, h2⟩ := ZW_bounds hf hf0 hε h z N
  have hp := (Real.exp_pos _).trans_le h1
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le hp).2 h1, (Real.log_le_iff_le_exp hp).2 h2⟩

/-- The decimated Wilson weight after `n` steps, in four dimensions. -/
def decW (G : UGroup d) (b : ℕ) (β : ℝ) (n : ℕ) : G.carrier → ℝ :=
  mkFlow (haarG G) b 4 (wilsonW G β) n

/-- The groups to which the flow theorem applies: the Wilson weight has a finite curvature
constant. Proved for SU(2) and U(1) below. -/
def Flows (G : UGroup d) : Prop :=
  ∃ T : MaxTorus G.carrier, ∀ β, 0 ≤ β → Curv T (wilsonW G β) β

theorem flows_su2 : Flows UGroup.su2 := ⟨torusSU2, fun _ h => curv_wilson_su2 h⟩
theorem flows_u1 : Flows u1 := ⟨torusU1, fun _ h => curv_wilson_u1 h⟩

theorem decW_small {G : UGroup d} (hG : Flows G) {b : ℕ} (hb : 2 ≤ b) {β : ℝ} (hβ : 0 ≤ β)
    {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ∀ x, |Real.log (decW G b β n x)| ≤ ε := by
  obtain ⟨T, hT⟩ := hG
  exact mkFlow_eventually_small _ (continuous_wilsonW G β) (wilsonW_pos G β) hβ (hT β hβ) hb
    le_rfl hε

theorem decW_cont_pos (G : UGroup d) (b : ℕ) (β : ℝ) (n : ℕ) :
    Continuous (decW G b β n) ∧ ∀ x, 0 < decW G b β n x :=
  mkFlow_cont_pos _ (continuous_wilsonW G β) (wilsonW_pos G β) b 4 n

/-- **The decimated defect on a fixed torus tends to `0`**, at every coupling. -/
theorem decimated_defect_small {G : UGroup d} (hG : Flows G) {b : ℕ} (hb : 2 ≤ b) {β : ℝ}
    (hβ : 0 ≤ β) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, |defectW G (decW G b β n) M| ≤ ε := by
  set A := nP ![M, 2 * M, 2 * M, 2 * M] with hA
  set B := nP ![2 * M, 2 * M, 2 * M, 2 * M] with hB
  have hA0 : 0 ≤ A := nP_nonneg _
  have hB0 : 0 ≤ B := nP_nonneg _
  have hD : 0 < 2 * A + B + 1 := by linarith
  obtain ⟨N, hN⟩ := decW_small hG hb hβ (div_pos hε hD)
  refine ⟨N, fun n hn => ?_⟩
  have hc := decW_cont_pos G b β n
  have h1 := abs_le.1 (abs_log_ZW_le hc.1 hc.2 (div_pos hε hD).le (hN n hn) 1 ![M, 2 * M, 2 * M, 2 * M])
  have h2 := abs_le.1 (abs_log_ZW_le hc.1 hc.2 (div_pos hε hD).le (hN n hn) 1
    ![2 * M, 2 * M, 2 * M, 2 * M])
  rw [← hA] at h1
  rw [← hB] at h2
  have h3 : (2 * A + B) * (ε / (2 * A + B + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hD]; nlinarith
  unfold defectW E8.seed0
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ## The seed comparison -/

/-- **MISSING INEQUALITY (unproved).** For every coupling there are arbitrarily large `n` with
`defect(β, 256 bⁿ) ≤ defect(decimated weight after n steps, 256) + 1/20`.

The additive `1/20` is deliberate. Heuristically (not proved) the version without it fails at strong coupling: the true
defect contains tube-shaped surfaces of area `~ 4L`, while the decimated one only sees sheets, whose
activity is suppressed like `b^(2n)`. Since the decimated defect tends to `0`
(`decimated_defect_small`), this statement has the strength of the seed itself; see
`comparison_gives` and `comparison_of`. -/
def DecimationComparison (G : UGroup d) (b : ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∀ N, ∃ n ≥ N,
    defect G β (b ^ n * 256) ≤ defectW G (decW G b β n) 256 + 1 / 20

/-- The comparison gives a defect at most `1/20 + ε` at infinitely many block scales. -/
theorem comparison_gives {G : UGroup d} (hG : Flows G) {b : ℕ} (hb : 2 ≤ b)
    (h : DecimationComparison G b) {β : ℝ} (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n ≥ N, defect G β (b ^ n * 256) ≤ 1 / 20 + ε := by
  obtain ⟨N₁, h₁⟩ := decimated_defect_small hG hb hβ 256 hε
  obtain ⟨n, hn, hle⟩ := h β hβ (max N N₁)
  exact ⟨n, le_of_max_le_left hn, by linarith [(abs_le.1 (h₁ n (le_of_max_le_right hn))).2]⟩

/-- Conversely a defect below `1/20 - ε` at infinitely many block scales gives the comparison:
the decimated theory carries no information beyond its triviality. -/
theorem comparison_of {G : UGroup d} (hG : Flows G) {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ β, 0 ≤ β → ∀ N, ∃ n ≥ N, defect G β (b ^ n * 256) ≤ 1 / 20 - ε) :
    DecimationComparison G b := by
  intro β hβ N
  obtain ⟨N₁, h₁⟩ := decimated_defect_small hG hb hβ 256 hε
  obtain ⟨n, hn, hle⟩ := h β hβ (max N N₁)
  exact ⟨n, le_of_max_le_left hn, by linarith [(abs_le.1 (h₁ n (le_of_max_le_right hn))).1]⟩

theorem seed_of_comparison {G : UGroup d} (hG : Flows G) {b : ℕ} (hb : 2 ≤ b)
    (h : DecimationComparison G b) : ∀ β, 0 ≤ β → ∃ L, SeedAt G β L := by
  intro β hβ
  obtain ⟨n, -, hn⟩ := comparison_gives hG hb h hβ (ε := 0.008) (by norm_num) 0
  refine ⟨b ^ n * 256, ?_, hn.trans (by norm_num)⟩
  exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) n)

/-- **T2 follows from the missing comparison.** -/
theorem su2AllCouplings_of_comparison {b : ℕ} (hb : 2 ≤ b)
    (h : DecimationComparison UGroup.su2 b) : SU2AllCouplings :=
  seed_of_comparison flows_su2 hb h

/-- **The U(1) test.** The same comparison for U(1) gives the seed at every U(1) coupling. -/
theorem u1_seed_of_comparison {b : ℕ} (hb : 2 ≤ b) (h : DecimationComparison u1 b) :
    ∀ β, 0 ≤ β → ∃ L, SeedAt u1 β L :=
  seed_of_comparison flows_u1 hb h

/-! ## The twisted comparison of Tomboulis -/

/-- The vortex ratio `Z^(z) / Z`. -/
def vortexRatio (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  ZW G f z N / ZW G f 1 N

/-- **MISSING INEQUALITY (unproved), Tomboulis (5.22) at `r = 1`:**
`Z⁻_{Λ(n)}(cⁿ) / Z_{Λ(n)}(cⁿ) ≤ Z⁻_Λ(β) / Z_Λ(β)`, `Λ = bⁿ Λ(n)`.
Numerator and denominator are each bounded above by their decimations; the quotient is not
controlled by that. The step that fails is the common interpolation parameter, Appendix C
(`implicit_function_gap`). `M` is the final torus `Λ(n)`, kept as a parameter. -/
def TwistComparison (G : UGroup d) (z : G.carrier) (b : ℕ) (M : Fin 4 → ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∀ n : ℕ,
    vortexRatio G (decW G b β n) z M ≤ vortexRatio G (wilsonW G β) z (fun μ => b ^ n * M μ)

theorem vortex_ratio_tendsto_of_twistComparison {G : UGroup d} (hG : Flows G) {z : G.carrier}
    {b : ℕ} (hb : 2 ≤ b) {M : Fin 4 → ℕ} (h : TwistComparison G z b M) {β : ℝ} (hβ : 0 ≤ β)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, 1 - δ ≤ vortexRatio G (wilsonW G β) z (fun μ => b ^ n * M μ) := by
  have hD : 0 < 2 * nP M + 1 := by linarith [nP_nonneg M]
  obtain ⟨N, hN⟩ := decW_small hG hb hβ (div_pos hδ hD)
  refine ⟨N, fun n hn => le_trans ?_ (h β hβ n)⟩
  have hc := decW_cont_pos G b β n
  have h1 := ZW_bounds hc.1 hc.2 (div_pos hδ hD).le (hN n hn) z M
  have h2 := ZW_bounds hc.1 hc.2 (div_pos hδ hD).le (hN n hn) 1 M
  set E := nP M * (δ / (2 * nP M + 1))
  have hE : 2 * E ≤ δ := by
    simp only [E]; rw [← mul_assoc, mul_div_assoc', div_le_iff₀ hD]; nlinarith
  have hp := (Real.exp_pos _).trans_le h2.1
  unfold vortexRatio
  calc 1 - δ ≤ Real.exp (-(2 * E)) := by linarith [Real.add_one_le_exp (-(2 * E))]
    _ = Real.exp (-E) / Real.exp E := by rw [← Real.exp_sub]; ring_nf
    _ ≤ _ := div_le_div₀ ((Real.exp_pos _).le.trans h1.1) h1.1 hp h2.2

/-- **Obstruction.** `coulomb` is the U(1) Coulomb phase as an explicit, unproved input (Guth 1980;
Fröhlich–Spencer 1982; compare Ito–Seiler, arXiv:0803.3019, Theorem 2.2(2), which is stated for
`L₃L₄ → ∞` rather than for the tori used here): at some coupling the
vortex free energy stays bounded below on the tori `bⁿ M`. It refutes the U(1) comparison. -/
theorem u1_twistComparison_false_of {b : ℕ} (hb : 2 ≤ b) (z : u1.carrier) (M : Fin 4 → ℕ)
    (coulomb : ∃ β, 0 ≤ β ∧ ∃ δ, 0 < δ ∧
      ∀ n, vortexRatio u1 (wilsonW u1 β) z (fun μ => b ^ n * M μ) ≤ 1 - δ) :
    ¬ TwistComparison u1 z b M := by
  intro h
  obtain ⟨β, hβ, δ, hδ, hle⟩ := coulomb
  obtain ⟨N, hN⟩ := vortex_ratio_tendsto_of_twistComparison flows_u1 hb h hβ (half_pos hδ)
  linarith [hN N le_rfl, hle N]

/-- **The logical gap in Appendix C of arXiv:0707.2179** (Kanazawa's example, quoted by
Ito–Seiler): `∂Ψ/∂t ≠ 0` everywhere and a zero at `λ = 0` do not give a zero at `λ = 1`. -/
theorem implicit_function_gap : ∃ Ψ : ℝ → ℝ → ℝ, ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Ψ p.1 p.2) ∧
    (∀ l t, deriv (Ψ l) t ≠ 0) ∧ Ψ 0 0 = 0 ∧ ∀ t, Ψ 1 t ≠ 0 := by
  refine ⟨fun l t => Real.exp (-t) - 1 + 2 * l, by fun_prop, fun l t => ?_, by simp, fun t => ?_⟩
  · have : HasDerivAt (fun t : ℝ => Real.exp (-t) - 1 + 2 * l) (-Real.exp (-t)) t := by
      simpa using (((hasDerivAt_neg t).exp).sub_const 1).add_const (2 * l)
    rw [this.deriv]
    exact neg_ne_zero.2 (Real.exp_pos _).ne'
  · have := Real.exp_pos (-t)
    show Real.exp (-t) - 1 + 2 * 1 ≠ 0
    linarith

end YangMills.TrackF

#print axioms YangMills.TrackF.su2AllCouplings_of_comparison
#print axioms YangMills.TrackF.u1_seed_of_comparison
#print axioms YangMills.TrackF.u1_twistComparison_false_of
#print axioms YangMills.TrackF.comparison_of
#print axioms YangMills.TrackF.vortex_ratio_tendsto_of_twistComparison
#print axioms YangMills.TrackF.implicit_function_gap
