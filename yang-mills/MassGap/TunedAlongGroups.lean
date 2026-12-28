import MassGap.TunedAlong

/-! # The tuned decimation for every compact gauge group

Not a proof of the mass gap. `TunedStepAlongG` is **open**.

Track TD measures the width along one circle whose conjugates cover the group (`MaxTorus`). That exists for
SU(2), SO(3) and U(1) only. Here the width is measured along all one-parameter subgroups, with the speed fixed
by the Wilson weight itself, and the oscillation is bounded as well (`Wide`). No torus is needed, so the
theorem holds for every closed subgroup of `U(n)`.

The oscillation bound has a constant `R`. For a connected group it should follow from the first bound when `R` is
at least the squared diameter, since every element lies on a one-parameter subgroup. That is not used and not
proved here.

* `seedAlong_of_tunedStepAlongG`: the inequality gives the seed along the couplings, for every group.
* `yangMillsMassGapStrong_of_tunedStepAlong`: the strong goal for all connected simple groups, with local
  decay (also **open**) for the groups that are not simply connected.
* `dropG_le`: the published slope of each group makes one step one halving of the spacing. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open MeasureTheory Filter TrackF TrackME TrackTD

namespace TunedAlong
variable {d : ℕ}

/-- `log f` at `a x` and `b x`, minus twice its value at `x`. -/
def second {K : Type*} [Mul K] (f : K → ℝ) (a b x : K) : ℝ :=
  Real.log (f (a * x)) + Real.log (f (b * x)) - 2 * Real.log (f x)

/-- One-parameter subgroups along which the Wilson weight at `β = 1` has width at most `1`. For SU(2)
these are the conjugates of `diag(e^{is}, e^{-is})` and slower ones. -/
def directions (G : G5A.UGroup d) : Set (ℝ → G.carrier) :=
  {γ | (∀ s t, γ (s + t) = γ s * γ t) ∧ ∀ s x, -s ^ 2 ≤ second (wilsonW G 1) (γ s) (γ (-s)) x}

/-- Width at most `κ` in every direction, and oscillation at most `κ R`. -/
def Wide (G : G5A.UGroup d) (R : ℝ) (f : G.carrier → ℝ) (κ : ℝ) : Prop :=
  (∀ γ ∈ directions G, ∀ s x, -(κ * s ^ 2) ≤ second f (γ s) (γ (-s)) x) ∧
    ∀ x y, Real.log (f x) - Real.log (f y) ≤ κ * R

/-- The Wilson weight at coupling `β` has width `β` in every direction. -/
theorem wilson_directions (G : G5A.UGroup d) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ γ ∈ directions G, ∀ s x, -(β * s ^ 2) ≤ second (wilsonW G β) (γ s) (γ (-s)) x := by
  intro γ hγ s x
  have h := mul_le_mul_of_nonneg_left (hγ.2 s x) hβ
  unfold second wilsonW at h ⊢
  simp only [Real.log_exp] at h ⊢
  linarith

/-- The powers in `[0, 8]` whose output has width at most `κ`. -/
def goodG (G : G5A.UGroup d) (R : ℝ) (f : G.carrier → ℝ) (κ : ℝ) : Set ℝ :=
  Set.Icc 0 8 ∩ {ζ | Wide G R (rstep (G5B.haarG G) ζ f) κ}

/-- **The tuned step**: the largest such power. -/
def tuneG (G : G5A.UGroup d) (R : ℝ) (f : G.carrier → ℝ) (κ : ℝ) : G.carrier → ℝ :=
  rstep (G5B.haarG G) (sSup (goodG G R f κ)) f

section step
variable {G : G5A.UGroup d} {R κ : ℝ} {f : G.carrier → ℝ}

theorem log_rstep (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (ζ : ℝ) (x : G.carrier) :
    Real.log (rstep (G5B.haarG G) ζ f x) =
      Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 x) -
        Real.log ((∫ y, f y ^ ζ ∂(G5B.haarG G)) ^ 4) :=
  Real.log_div ((convPow_cont_pos _ (cont_rpow hf hf0 ζ)
    (fun x => Real.rpow_pos_of_pos (hf0 x) _) 3).2 x).ne' (norm_pos _ hf hf0 ζ).ne'

theorem isClosed_goodG (hf : Continuous f) (hf0 : ∀ x, 0 < f x) : IsClosed (goodG G R f κ) := by
  refine isClosed_Icc.inter ?_
  have c : ∀ z : G.carrier, Continuous fun ζ : ℝ =>
      Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 z) := fun z =>
    ((cont_joint (G5B.haarG G) hf hf0 3).comp
      (by fun_prop : Continuous fun ζ : ℝ => ((ζ, z) : ℝ × G.carrier))).log
      fun ζ => ((convPow_cont_pos _ (cont_rpow hf hf0 ζ)
        (fun x => Real.rpow_pos_of_pos (hf0 x) _) 3).2 z).ne'
  have e : {ζ | Wide G R (rstep (G5B.haarG G) ζ f) κ} =
      (⋂ γ ∈ directions G, ⋂ (s : ℝ) (x : G.carrier), {ζ | -(κ * s ^ 2) ≤
        Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 (γ s * x)) +
        Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 (γ (-s) * x)) -
        2 * Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 x)}) ∩
      ⋂ (x : G.carrier) (y : G.carrier), {ζ |
        Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 x) -
        Real.log (convPow (G5B.haarG G) (fun y => f y ^ ζ) 3 y) ≤ κ * R} := by
    ext ζ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Wide, second,
      log_rstep hf hf0]
    refine and_congr (forall₂_congr fun γ _ => forall₂_congr fun s x => ?_)
      (forall₂_congr fun x y => ?_)
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  rw [e]
  refine (isClosed_biInter fun γ _ => isClosed_iInter fun s => isClosed_iInter fun x =>
    isClosed_le continuous_const (((c _).add (c _)).sub (continuous_const.mul (c _)))).inter
    (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le ((c x).sub (c y)) continuous_const)

/-- **The output has the target width**, for every compact group. -/
theorem tuneG_wide (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hR : 0 ≤ R) (hκ : 0 ≤ κ) :
    Wide G R (tuneG G R f κ) κ := by
  have hc : IsCompact (goodG G R f κ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_goodG hf hf0) Set.inter_subset_left
  refine (hc.sSup_mem ⟨0, by simp, ?_⟩).2
  show Wide G R (rstep (G5B.haarG G) 0 f) κ
  rw [rstep_zero]
  refine ⟨fun γ _ s x => ?_, fun x y => ?_⟩
  · have := mul_nonneg hκ (sq_nonneg s)
    simp only [second, Real.log_one]; linarith
  · simp only [Real.log_one, sub_self]; positivity

end step

/-- The Wilson weight, then tuned steps with target widths `w 1, w 2, …`. -/
def orbitG (G : G5A.UGroup d) (R : ℝ) (w : ℕ → ℝ) (β : ℝ) : ℕ → G.carrier → ℝ
  | 0 => wilsonW G β
  | n + 1 => tuneG G R (orbitG G R w β n) (w (n + 1))

/-- A width at which the box `L₀` passes trivially. -/
def endWidthG (R : ℝ) (L₀ : ℕ) : ℝ := 0.0385 / (R * (plaq L₀ + 1))

theorem endWidthG_pos {R : ℝ} (hR : 0 < R) (L₀ : ℕ) : 0 < endWidthG R L₀ := by
  have := plaq_nonneg L₀
  unfold endWidthG; positivity

section orbit
variable {G : G5A.UGroup d} {R β : ℝ} {w : ℕ → ℝ}

theorem orbitG_cont_pos (n : ℕ) :
    Continuous (orbitG G R w β n) ∧ ∀ x, 0 < orbitG G R w β n x := by
  induction n with
  | zero => exact ⟨continuous_wilsonW G β, wilsonW_pos G β⟩
  | succ n ih => exact rstep_cont_pos _ ih.1 ih.2 _

theorem orbitG_end (hR : 0 < R) {N L₀ : ℕ} (hN : 0 < N) (hw : w N = endWidthG R L₀) :
    defectW G (orbitG G R w β N) L₀ ≤ 0.0385 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hV := plaq_nonneg L₀
  have he := endWidthG_pos hR L₀
  have h1 := orbitG_cont_pos (G := G) (R := R) (w := w) (β := β) n
  have h2 := orbitG_cont_pos (G := G) (R := R) (w := w) (β := β) (n + 1)
  have hW : Wide G R (orbitG G R w β (n + 1)) (endWidthG R L₀) := by
    rw [← hw]
    exact tuneG_wide h1.1 h1.2 hR.le (by rw [hw]; exact he.le)
  have hlog := abs_log_le_of_osc (G5B.haarG G) h2.1 h2.2
    (integral_rstep (G5B.haarG G) h1.1 h1.2 _) hW.2
  refine (TrackSF.defectW_le h2.1 h2.2 (by positivity) hlog L₀).trans ?_
  change plaq L₀ * _ ≤ _
  have e : plaq L₀ * (endWidthG R L₀ * R) = 0.0385 * (plaq L₀ / (plaq L₀ + 1)) := by
    unfold endWidthG; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by linarith)).2 (by linarith))

end orbit
end TunedAlong

open TunedAlong

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- The target widths. `lam` rescales the coupling to that of SU(2): the two-loop length of any simple
group is `Psi (β / lam)` with `lam = c₀ · 2 oneLoop`, since `51/121` is the same for all groups. -/
def tunedWidthG (lam R : ℝ) (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p : ℕ) (n : ℕ) : ℝ :=
  lam * width k₀ (C.scaleSteps k₁ N) M (C.beta N p / lam) (endWidthG R L₀ / lam) n

/-- The tuned weights. -/
def tunedOrbitG (lam R : ℝ) (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p : ℕ) :
    ℕ → (BoxBridge.toUGroup g).carrier → ℝ :=
  orbitG (BoxBridge.toUGroup g) R (C.tunedWidthG lam R k₀ k₁ M L₀ N p) (C.beta N p)

/-- **OPEN.** The one inequality for a general gauge group; see `TunedStepAlong`. -/
def TunedStepAlongG (lam R : ℝ) (k₀ k₁ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∀ n m : ℕ, n + m + 1 ≤ k₀ + C.scaleSteps k₁ N →
    defectW (BoxBridge.toUGroup g) (C.tunedOrbitG lam R k₀ k₁ M L₀ N p n) (2 * (2 ^ m * L₀)) ≤
      max (defectW (BoxBridge.toUGroup g) (C.tunedOrbitG lam R k₀ k₁ M L₀ N p (n + 1))
        (2 ^ m * L₀)) δ

variable {C}

/-- **The seed along the couplings from the one inequality, for every gauge group.** -/
theorem seedAlong_of_tunedStepAlongG (reg : WilsonRegularity C) {k₀ k₁ L₀ : ℕ} {lam R M δ : ℝ}
    (hlam : 0 < lam) (hR : 0 < R) (hM : 0 < M) (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.058)
    (h : C.TunedStepAlongG lam R k₀ k₁ M δ L₀) : C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine seedAlong_of_boxes (k₀ := k₀) (k₁ := k₁) (L₀ := L₀) (by omega) (h.mono fun p hp =>
    (hp.and_eventually ((reg.tendsto_beta (endWidthG R L₀)).and
      (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2))).mono ?_)
  rintro N ⟨step, hβ, hD⟩ L hL
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have he := endWidthG_pos hR L₀
  have hw : C.tunedWidthG lam R k₀ k₁ M L₀ N p (k₀ + C.scaleSteps k₁ N) = endWidthG R L₀ := by
    unfold tunedWidthG
    rw [width_end hM (div_pos he hlam) (div_le_div_of_nonneg_right (hβ p) hlam.le) hm,
      mul_div_cancel₀ _ hlam.ne']
  have hend : defectW (BoxBridge.toUGroup g)
      (C.tunedOrbitG lam R k₀ k₁ M L₀ N p (k₀ + C.scaleSteps k₁ N)) L₀ ≤ max 0.0385 δ :=
    (orbitG_end hR (by omega) hw).trans (le_max_left _ _)
  have t := (passes_iff_diagonal le_rfl hend).1
    (fun n m hnm => (step n m hnm.le).trans (max_le_max_left _ (le_max_right _ _)))
    0 (k₀ + C.scaleSteps k₁ N) (by omega)
  rw [boxTest_iff_defect, hL]
  have e : defect (BoxBridge.toUGroup g) (C.beta N p) (2 ^ (k₀ + C.scaleSteps k₁ N) * L₀) =
      defectW (BoxBridge.toUGroup g) (C.tunedOrbitG lam R k₀ k₁ M L₀ N p 0)
        (2 ^ (k₀ + C.scaleSteps k₁ N) * L₀) := (defectW_wilson _ _ _).symm
  rw [e]
  exact t.trans (max_le (by norm_num) hδ)

/-- **Controls.** For any gauge group, U(1) and `ℤ₂` included, and any couplings that tend to infinity: if
no box passes at the couplings used, the inequality is false for every choice of the constants. -/
theorem not_tunedStepAlongG (reg : WilsonRegularity C)
    (no : ∃ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ L : ℕ+, 256 ≤ (L : ℕ) →
      ¬ BoxTest g C.haar (C.beta N p) L)
    {k₀ k₁ L₀ : ℕ} {lam R M δ : ℝ} (hlam : 0 < lam) (hR : 0 < R) (hM : 0 < M) (hL₀ : 2 ≤ L₀)
    (hδ : δ ≤ 0.058) : ¬ C.TunedStepAlongG lam R k₀ k₁ M δ L₀ := fun h => by
  obtain ⟨K, seed⟩ := seedAlong_of_tunedStepAlongG reg hlam hR hM hL₀ hδ h
  obtain ⟨p, h1, h2⟩ := (no.and_eventually seed).exists
  obtain ⟨N, ⟨L, h3, h4, -⟩, h5⟩ := (h2.and_eventually h1).exists
  exact h5 L h3 h4

/-- The scale of the coupling for a group: `lam = 1` for SU(2). -/
def couplingScale (B : Upstream.ColorFrame g) : ℝ := c₀ * (2 * Upstream.oneLoop B)

theorem couplingScale_SU2 (B : Upstream.ColorFrame Sanity.SU2) : couplingScale B = 1 := by
  have := Real.pi_pos
  rw [couplingScale, oneLoop_SU2, c₀]; field_simp

/-- **The published slope makes one step one halving of the spacing**, for every group, uniformly in the
period and with every drift that the published clauses allow. -/
theorem dropG_le {B : Upstream.ColorFrame g} (D : Upstream.LatticeData B C) {M s ε : ℝ} (hM : 0 < M)
    (hs : 0 < s) (hε : 0 < ε) (k₁ : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ p,
      drop M (C.beta N p / couplingScale B) s (C.scaleSteps k₁ N) ≤ (1 + ε) * Real.log 2 := by
  have hb : 0 < 2 * Upstream.oneLoop B := by have := D.positive; positivity
  have hc := c₀_pos
  have hl : 0 < couplingScale B := mul_pos hc hb
  set K := 3 * M - Psi s - M * Real.log (s / (1 + s)) with hK
  have hlog := Real.tendsto_log_atTop.comp C.tendsto_den
  filter_upwards [D.running (ε / 2 * (2 * Upstream.oneLoop B)) (by positivity),
    D.regular.tendsto_beta (couplingScale B), hlog.eventually_ge_atTop (2 * K / ε),
    hlog.eventually_gt_atTop 0,
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 2] with N h1 h2 h3 h4 hD p
  simp only [Function.comp] at h3 h4
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) hD) _
  have hm' : (0 : ℝ) < C.scaleSteps k₁ N := by exact_mod_cast hm
  have h5 := (abs_lt.1 (h1 p)).2
  simp only [WilsonFamily.mesh, inv_inv] at h5
  have h5' : C.beta N p ≤ (1 + ε / 2) * (2 * Upstream.oneLoop B) * Real.log (C.spacingInv N) := by
    rw [← div_le_iff₀ h4]; unfold spacingInv; linarith
  have h6 : c₀ * (C.beta N p / couplingScale B) ≤ (1 + ε / 2) * Real.log (C.spacingInv N) := by
    have e : c₀ * (C.beta N p / couplingScale B) = C.beta N p / (2 * Upstream.oneLoop B) := by
      unfold couplingScale; field_simp
    rw [e, div_le_iff₀ hb]; linarith
  have h7 : 1 ≤ C.beta N p / couplingScale B := (one_le_div hl).2 (h2 p)
  have h8 := (fall_bounds hM hs h7).1
  have h9 := Psi_diff_le le_rfl (show 0 ≤ C.beta N p / couplingScale B by linarith)
  have e0 : Psi 0 = 0 := by simp [Psi]
  rw [div_le_iff₀ hε] at h3
  have h10 := mul_le_mul_of_nonneg_left (log_den_le (C := C) k₁ N) (show 0 ≤ 1 + ε by linarith)
  rw [drop, div_le_iff₀ hm']
  rw [e0] at h9
  linarith

end WilsonFamily

open WilsonFamily

/-- **The strong goal for all connected simple groups.** `published` is the published existence theorem,
not verified by us. `step` is **open**: the one inequality, for simply connected groups. `openDecay` is
**open** too: local decay for the other groups, where magnetic flux should make every box test fail. -/
theorem yangMillsMassGapStrong_of_tunedStepAlong (published : UpstreamFullExistence)
    (step : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ (k₀ k₁ L₀ : ℕ) (R M δ : ℝ), 0 < R ∧ 0 < M ∧ 2 ≤ L₀ ∧ δ ≤ 0.058 ∧
          C.TunedStepAlongG (couplingScale B.frame) R k₀ k₁ M δ L₀)
    (openDecay : ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
        ∃ m : ℝ, 0 < m ∧ C.LocalDecay m) : YangMillsMassGapStrong :=
  yangMillsMassGapStrong_of_seed_or_localDecay published (fun g hg hs B C hC => by
    obtain ⟨k₀, k₁, L₀, R, M, δ, hR, hM, hL₀, hδ, h⟩ := step g hg hs B C hC
    obtain ⟨-, lattice, -⟩ := hC
    have hpos : 0 < couplingScale B.frame :=
      mul_pos c₀_pos (mul_pos two_pos lattice.toLatticeData.positive)
    exact seedAlong_of_tunedStepAlongG lattice.toLatticeData.regular hpos hR hM hL₀ hδ h) openDecay

end YangMills

#print axioms YangMills.WilsonFamily.seedAlong_of_tunedStepAlongG
#print axioms YangMills.WilsonFamily.not_tunedStepAlongG
#print axioms YangMills.WilsonFamily.dropG_le
#print axioms YangMills.yangMillsMassGapStrong_of_tunedStepAlong
