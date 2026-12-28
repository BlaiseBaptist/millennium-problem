import MassGap.VacuumConstantMix
import MassGap.RefereeDefect

/-! # The mass gap from a box condition for blocked fields at a fixed scale

**The mass gap is not proved.** The hypotheses `Readout` and `LimitBox` are **open**.

`S : BlockedLaws C r` holds the laws of the blocked field at level `r`: a gauge field on the lattice of spacing
`1 / denominator r`, one law for each cutoff `N` and period `p`, and a limit law for each `p`. Densities count up to a constant, so
no vacuum constant occurs, and no two tori are compared.

* `Readout` (ultraviolet): at half the period, the connected correlation of a word is the covariance of two local functions of the
  blocked field, up to an error `exp (-c P)`.
* `LimitBox` (infrared): in boxes of a fixed size, the limit laws satisfy the weighted influence condition `TiltBox`.

`halfDecay_of_blocked`: both give decay of words at half the period. `su2_massGapStrong_of_blocked`: so the published theorem and
both hypotheses give the strong goal for `SU(2)`. See `VacuumConstant.md`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.VacuumConstant
open MeasureTheory Filter Finset YangMills.LocalBox YangMills.Transfer
open scoped InnerProductSpace ComplexConjugate Topology

/-! ## Norms and truncation -/

section Trunc
variable {T X Q : Type*} [Fintype T] [DecidableEq Q] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {w : Weight T μ}

theorem norm_sq_real (f : Obs w) : ‖f‖ ^ 2 = meanSq μ w.toFun f := by
  have h := Obs.norm_sq w f
  have e : (w.mean fun U => ((‖f U‖ ^ 2 : ℝ) : ℂ)) = ((meanSq μ w.toFun f : ℝ) : ℂ) := by
    unfold Weight.mean meanSq
    rw [Complex.ofReal_div]
    congr 1
    rw [← integral_complex_ofReal]
    congr 1; funext U; push_cast; rfl
  rw [e] at h
  exact_mod_cast h

theorem norm_mono {f h : Obs w} (le : ∀ U, ‖f U‖ ≤ ‖h U‖) : ‖f‖ ≤ ‖h‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sq_real, norm_sq_real]
  have int : ∀ f : Obs w, Integrable (fun U => ‖f U‖ ^ 2 * w.toFun U) (Measure.pi fun _ : T => μ) := fun f => by
    obtain ⟨hm, C, hC⟩ := f.2
    obtain ⟨M, hM⟩ := w.bdd
    refine Integrable.of_bound ((hm.norm.pow_const 2).mul w.meas).aestronglyMeasurable (C ^ 2 * M) (Eventually.of_forall fun U => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (w.nonneg U))]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC U) 2) (hM U) (w.nonneg U) (sq_nonneg _)
  unfold meanSq
  exact div_le_div_of_nonneg_right (integral_mono (int f) (int h) fun U =>
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (le U) 2) (w.nonneg U)) w.pos.le

/-- The square of an observable. Its norm is the root of the fourth moment. -/
def sqObs (A : Obs w) : Obs w := ⟨fun U => A U * A U, by
  obtain ⟨hm, C, hC⟩ := A.2
  exact ⟨hm.mul hm, C * C, fun U => by
    rw [norm_mul]; exact mul_le_mul (hC U) (hC U) (norm_nonneg _) ((norm_nonneg _).trans (hC U))⟩⟩

/-- Cutting an observable at height `l` costs its fourth moment. -/
theorem exists_trunc (cell : T → Q) (A : Obs w) {Y : Finset Q} (hA : A ∈ reads cell w Y) {l : ℝ} (hl : 0 < l) :
    ∃ F : Obs w, (∀ U, ‖F U‖ ≤ l) ∧ F ∈ reads cell w Y ∧ ‖A - F‖ ≤ l⁻¹ * ‖sqObs A‖ := by
  classical
  refine ⟨⟨fun U => if ‖A U‖ ≤ l then A U else 0, Measurable.ite (measurableSet_le A.2.1.norm measurable_const) A.2.1
    measurable_const, l, fun U => ?_⟩, fun U => ?_, fun U V h => ?_, ?_⟩
  · dsimp only; split_ifs with h; exacts [h, by simpa using hl.le]
  · show ‖if ‖A U‖ ≤ l then A U else 0‖ ≤ l
    split_ifs with h; exacts [h, by simpa using hl.le]
  · show (if ‖A U‖ ≤ l then A U else 0) = if ‖A V‖ ≤ l then A V else 0
    rw [hA U V h]
  · have e : l⁻¹ * ‖sqObs A‖ = ‖((l⁻¹ : ℝ) : ℂ) • sqObs A‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    rw [e]
    refine norm_mono fun U => ?_
    show ‖A U - (if ‖A U‖ ≤ l then A U else 0)‖ ≤ ‖((l⁻¹ : ℝ) : ℂ) * (A U * A U)‖
    split_ifs with h
    · rw [sub_self, norm_zero]; exact norm_nonneg _
    · rw [sub_zero, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hl.le), ← mul_assoc]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [inv_mul_eq_div, one_le_div hl]
      exact (not_le.1 h).le

theorem cov_le (F B : Obs w) : ‖⟪F, B⟫_ℂ - ⟪F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ‖ ≤ 2 * ‖F‖ * ‖B‖ := by
  have b1 := norm_inner_le_norm (𝕜 := ℂ) F B
  have b2 := norm_inner_le_norm (𝕜 := ℂ) F (Obs.one w)
  have b3 := norm_inner_le_norm (𝕜 := ℂ) (Obs.one w) B
  rw [Obs.norm_one, mul_one] at b2
  rw [Obs.norm_one, one_mul] at b3
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul b2 b3 (norm_nonneg _) (norm_nonneg _)
  linarith

end Trunc

/-! ## One torus -/

section Torus
variable {P : ℕ+}

/-- The largest circular distance of the coordinates. -/
def far (y z : Site P) : ℕ := univ.sup fun a => cdist (y a) (z a)

theorem cdist_le_far (y z : Site P) (a : Axis) : cdist (y a) (z a) ≤ far y z := le_sup (f := fun a => cdist (y a) (z a)) (mem_univ a)

theorem far_triangle (x y z : Site P) : far x z ≤ far x y + far y z := Finset.sup_le fun a _ =>
  (cdist_triangle _ (y a) _).trans (add_le_add (cdist_le_far x y a) (cdist_le_far y z a))

theorem far_ball {z c : Site P} {h : ℕ} (hz : z ∈ ball c h) : far z c ≤ h := Finset.sup_le fun a _ => mem_ball.1 hz a

variable {T X : Type*} [Fintype T] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Site P} {w : Weight T μ}

/-- The constant of `torus_decay`. -/
def lead (R : ℕ) (κ δ : ℝ) : ℝ := 4 * (2 * R + 1) ^ 4 / δ * Real.exp (κ * (2 * R + 1))

/-- **The box condition on one torus.** `F` is read near time `0` and `B` near time `s`. -/
theorem torus_decay (hw : ∀ U, 0 < w.toFun U) {R : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (box : TiltBox μ cell w.toFun (fun c : Site P => ball c R) (fun y z => (far y z : ℝ)) κ δ) {s h : ℕ} (hs : 2 * s ≤ (P : ℕ))
    {F B : Obs w} (hF : F ∈ reads cell w (ball 0 h)) (hB : B ∈ reads cell w (ball (timeCell P s) h)) {l : ℝ} (hl : 0 ≤ l)
    (bd : ∀ U, ‖F U‖ ≤ l) :
    ‖⟪F, B⟫_ℂ - ⟪F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ‖ ≤
      lead R κ δ * ((2 * h + 1) ^ 4 * l) * Real.exp (-(κ * ((s : ℝ) + 1 - 2 * h))) * ‖B‖ := by
  classical
  obtain ⟨k, k0, k1, k2⟩ := box
  let ψ : Site P → ℝ := fun z => Real.exp (κ * ((far z 0 - h : ℕ) : ℝ))
  have ψ1 : ∀ z, 1 ≤ ψ z := fun z => Real.one_le_exp (by positivity)
  have lip : ∀ y z, ψ y ≤ Real.exp (κ * far y z) * ψ z := fun y z => by
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add, ← mul_add]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hκ.le)
    have := far_triangle y z 0
    exact_mod_cast (by omega : far y 0 - h ≤ far y z + (far z 0 - h))
  have k2' : ∀ z, (∑ i with z ∈ ball i R, ∑ y, ψ y * k i y z) + δ * ψ z ≤ #{i | z ∈ ball i R} * ψ z := fun z => by
    have h1 : ∑ i with z ∈ ball i R, ∑ y, ψ y * k i y z ≤
        (∑ i with z ∈ ball i R, ∑ y, Real.exp (κ * far y z) * k i y z) * ψ z := by
      rw [sum_mul]
      refine sum_le_sum fun i _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun y _ => ?_
      calc _ ≤ Real.exp (κ * far y z) * ψ z * k i y z := mul_le_mul_of_nonneg_right (lip y z) (k0 i y z)
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_right (k2 z) (one_pos.trans_le (ψ1 z)).le
    rw [add_mul] at h2
    linarith
  have hK : ∀ z : Site P, (#{i | z ∈ ball i R} : ℝ) ≤ (2 * R + 1) ^ 4 := fun z => by
    have e : ({i | z ∈ ball i R} : Finset (Site P)) = ball z R := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_ball]
      exact forall_congr' fun a => by rw [cdist_comm]
    rw [e]; exact_mod_cast card_ball z R
  have hL : ∀ i : Site P, ¬ Disjoint (ball i R) (ball (timeCell P s) h) → ∀ z ∈ ball i R,
      Real.exp (κ * ((s : ℝ) - 2 * h - 2 * R)) ≤ ψ z := fun i hi z hz => by
    obtain ⟨b, hb, hb'⟩ := not_disjoint_iff.1 hi
    have a1 := mem_ball.1 hz timeAxis
    have a2 := mem_ball.1 hb timeAxis
    have a3 := mem_ball.1 hb' timeAxis
    have e1 : timeCell P s timeAxis = ((s : ℕ) : ZMod P.val) := by simp [timeCell]
    rw [e1, cdist_comm] at a3
    have a4 : cdist ((s : ℕ) : ZMod P.val) 0 = s := by
      unfold cdist
      rw [sub_zero, ZMod.valMinAbs_natCast_of_le_half (by have : P.val = (P : ℕ) := rfl; omega)]
      simp
    have b1 := cdist_triangle ((s : ℕ) : ZMod P.val) (b timeAxis) 0
    have b2 := cdist_triangle (b timeAxis) (i timeAxis) 0
    have b3 := cdist_triangle (i timeAxis) (z timeAxis) 0
    rw [cdist_comm (i timeAxis) (z timeAxis)] at b3
    have b4 : cdist (z timeAxis) 0 ≤ far z 0 := cdist_le_far z 0 timeAxis
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hκ.le)
    have : (s : ℝ) ≤ ((far z 0 - h : ℕ) : ℝ) + 2 * h + 2 * R := by
      exact_mod_cast (by omega : s ≤ (far z 0 - h) + 2 * h + 2 * R)
    linarith
  let a : Site P → ℝ := fun z => if z ∈ ball 0 h then 2 * l else 0
  have a0 : ∀ z, 0 ≤ a z := fun z => by dsimp only [a]; split_ifs <;> positivity
  have oF : Osc cell w.toFun F a := fun y U V _ _ hUV => by
    dsimp only [a]
    split_ifs with hy
    · exact (norm_sub_le _ _).trans (by linarith [bd U, bd V])
    · rw [hF U V fun e he => hUV e fun h => hy (h ▸ he), sub_self, norm_zero]
  have sum : ∑ z, ψ z * a z ≤ (2 * h + 1) ^ 4 * (2 * l) := by
    have e : ∑ z, ψ z * a z = ∑ z ∈ ball (0 : Site P) h, 2 * l := by
      simp only [a, mul_ite, mul_zero]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      refine sum_congr rfl fun z hz => ?_
      have : far z 0 - h = 0 := Nat.sub_eq_zero_of_le (far_ball hz)
      simp only [ψ, this, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    rw [e, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast card_ball (0 : Site P) h
  refine (tilt_decay hw k0 k1 ψ1 hδ k2' hK (Real.exp_pos _) hL hB a0 oF).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sum (by positivity)) (norm_nonneg _)).trans (le_of_eq ?_)
  have e : Real.exp (-(κ * ((s : ℝ) + 1 - 2 * h))) =
      (Real.exp (κ * ((s : ℝ) - 2 * h - 2 * R)))⁻¹ * (Real.exp (κ * (2 * R + 1)))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [e]; unfold lead
  field_simp
  ring

/-- With moments in place of a bound for the first observable. -/
theorem torus_decay_moment (hw : ∀ U, 0 < w.toFun U) {R : ℕ} {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (box : TiltBox μ cell w.toFun (fun c : Site P => ball c R) (fun y z => (far y z : ℝ)) κ δ) {s h : ℕ} (hs : 2 * s ≤ (P : ℕ))
    {A B : Obs w} (hA : A ∈ reads cell w (ball 0 h)) (hB : B ∈ reads cell w (ball (timeCell P s) h)) {l : ℝ} (hl : 0 < l) :
    ‖⟪A, B⟫_ℂ - ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ‖ ≤
      (lead R κ δ * ((2 * h + 1) ^ 4 * l) * Real.exp (-(κ * ((s : ℝ) + 1 - 2 * h))) + 2 * (l⁻¹ * ‖sqObs A‖)) * ‖B‖ := by
  obtain ⟨F, bd, hF, hd⟩ := exists_trunc cell A hA hl
  have h1 := torus_decay hw hκ hδ box hs hF hB hl.le bd
  have h2 := (cov_le (A - F) B).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two) (norm_nonneg _))
  have e : ⟪A, B⟫_ℂ - ⟪A, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ = (⟪F, B⟫_ℂ - ⟪F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ) +
      (⟪A - F, B⟫_ℂ - ⟪A - F, Obs.one w⟫_ℂ * ⟪Obs.one w, B⟫_ℂ) := by rw [inner_sub_left, inner_sub_left]; ring
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Torus

/-! ## Blocked laws of a family -/

variable {g : GaugeGroup}

/-- A weight for gauge fields on the lattice of spacing `1 / denominator r` in the period `p`. -/
abbrev BlockedWeight (C : WilsonFamily g) (r p : ℕ) : Type := Weight (Site (side C r p) × Axis) C.haar

/-- **Blocked laws at a fixed level.** Meant: the densities of the published tower at level `r`, without the scalar. The number of links
does not depend on the cutoff `N`. `near` is the convergence at a fixed period; the free constant in `LogNear` is the vacuum
constant. -/
structure BlockedLaws (C : WilsonFamily g) (r : ℕ) where
  law : ℕ → (p : ℕ) → BlockedWeight C r p
  limit : (p : ℕ) → BlockedWeight C r p
  law_pos : ∀ N p U, 0 < (law N p).toFun U
  limit_pos : ∀ p U, 0 < (limit p).toFun U
  near : ∀ p, ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, LogNear (law N p).toFun (limit p).toFun η

instance (C : WilsonFamily g) : IsProbabilityMeasure C.haar := C.probability

/-- **OPEN, ultraviolet. Words are read from the blocked field.** At half the period the connected correlation of a word is the
covariance of two functions of the blocked field, near time `0` and near half the period, with an error `exp (-c P)`. Their moments
may grow slower than every exponential. Nothing is said about the size of this covariance. -/
def Readout {C : WilsonFamily g} {r : ℕ} (S : BlockedLaws C r) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ A B : Obs (S.law N p),
      A ∈ reads (linkCell (C.period p) (C.denominator r)) (S.law N p) (ball 0 ((C.period p : ℕ) / 8)) ∧
      B ∈ reads (linkCell (C.period p) (C.denominator r)) (S.law N p)
        (ball (timeCell _ ((C.period p : ℕ) / 2)) ((C.period p : ℕ) / 8)) ∧
      ‖sqObs A‖ ≤ Real.exp (ε * (C.period p : ℕ)) ∧ ‖B‖ ≤ Real.exp (ε * (C.period p : ℕ)) ∧
      ‖(wholeSector C N p).connected ((C.period p : ℕ) / 2) (word C N p v f) -
        (⟪A, B⟫_ℂ - ⟪A, Obs.one _⟫_ℂ * ⟪Obs.one _, B⟫_ℂ)‖ ≤ Real.exp (-(c * (C.period p : ℕ)))

/-- The weighted influence condition for boxes of `2 R + 1` unit cells, at level `r`. -/
def BlockedBox {C : WilsonFamily g} {r p : ℕ} (w : BlockedWeight C r p) (R : ℕ) (κ δ : ℝ) : Prop :=
  TiltBox C.haar (linkCell (C.period p) (C.denominator r)) w.toFun (fun c : Site (C.period p) => ball c R)
    (fun y z => (far y z : ℝ)) κ δ

/-- **OPEN, infrared. The box condition for the limit laws**, with one box size and one margin at all large periods. -/
def LimitBox {C : WilsonFamily g} {r : ℕ} (S : BlockedLaws C r) : Prop :=
  ∃ (R : ℕ) (κ δ : ℝ), 0 < κ ∧ 0 < δ ∧ ∀ᶠ p : ℕ in atTop, BlockedBox (S.limit p) R κ δ

/-- The limit condition holds with half the margin at all late cutoffs. -/
theorem LimitBox.late {C : WilsonFamily g} {r : ℕ} {S : BlockedLaws C r} (box : LimitBox S) :
    ∃ (R : ℕ) (κ δ : ℝ), 0 < κ ∧ 0 < δ ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, BlockedBox (S.law N p) R κ δ := by
  obtain ⟨R, κ, δ, hκ, hδ, box⟩ := box
  refine ⟨R, κ, δ / 2, hκ, by positivity, box.mono fun p hp => ?_⟩
  obtain ⟨η, hη, pass⟩ := hp.near (S.limit_pos p) hδ
  exact (S.near p η hη).mono fun N h => pass _ (S.law_pos N p) h

theorem poly_exp (K : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x : ℝ in atTop, K * (x + 1) ^ 4 * Real.exp (-(b * x)) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => K * Real.exp b * ((x + 1) ^ 4 * Real.exp (-b * (x + 1)))) atTop (𝓝 (K * Real.exp b * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp ((tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).const_mul_atTop hb)
      |>.const_mul (b ^ 4)⁻¹ |>.congr fun x => by
        simp only [Function.comp_apply, id]; field_simp) |>.const_mul _ |> fun h => by simpa using h
  rw [mul_zero] at h1
  refine (h1.eventually_le_const one_pos).mono fun x hx => le_trans (le_of_eq ?_) hx
  have : Real.exp (-(b * x)) = Real.exp b * Real.exp (-b * (x + 1)) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]; ring

/-- **Decay of words at half the period from blocked fields at one scale.** -/
theorem halfDecay_of_blocked {C : WilsonFamily g} {r : ℕ} (S : BlockedLaws C r) {c : ℝ} (hc : 0 < c) (read : Readout S c)
    (box : LimitBox S) : ∃ m : ℝ, 0 < m ∧ RefereeDefect.HalfDecay C m := by
  obtain ⟨R, κ, δ, hκ, hδ, box⟩ := box.late
  set b : ℝ := min (c / 2) (κ / 40) with hb
  have b0 : 0 < b := lt_min (by positivity) (by positivity)
  have b1 : 2 * b ≤ c := by linarith [min_le_left (c / 2) (κ / 40)]
  have b2 : 40 * b ≤ κ := by linarith [min_le_right (c / 2) (κ / 40)]
  refine ⟨b, b0, fun n v f hf => ?_⟩
  have hP : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [read n v f hf b b0, box, hP.eventually (poly_exp (lead R κ δ + 3) b0)] with p read box small
  refine (read.and box).frequently.mono ?_
  rintro N ⟨⟨A, B, hA, hB, mA, mB, err⟩, box⟩
  set P : ℕ := (C.period p : ℕ) with hPdef
  set x : ℝ := (P : ℝ) with hx
  have x0 : 0 ≤ x := Nat.cast_nonneg _
  have cov := torus_decay_moment (S.law_pos N p) hκ hδ box (s := P / 2) (h := P / 8) (by omega) hA hB (Real.exp_pos (4 * b * x))
  have lead0 : 0 ≤ lead R κ δ := by unfold lead; positivity
  have geo : x / 4 ≤ ((P / 2 : ℕ) : ℝ) + 1 - 2 * ((P / 8 : ℕ) : ℝ) := by
    have : (P : ℝ) + 8 * ((P / 8 : ℕ) : ℝ) ≤ 4 * ((P / 2 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : P + 8 * (P / 8) ≤ 4 * (P / 2) + 4)
    linarith
  have wid : (2 * ((P / 8 : ℕ) : ℝ) + 1) ^ 4 ≤ (x + 1) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    have : 2 * ((P / 8 : ℕ) : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 2 * (P / 8) ≤ P)
    linarith
  have one : (1 : ℝ) ≤ (x + 1) ^ 4 := one_le_pow₀ (by linarith)
  have t3 : lead R κ δ * ((2 * ((P / 8 : ℕ) : ℝ) + 1) ^ 4 * Real.exp (4 * b * x)) *
      Real.exp (-(κ * (((P / 2 : ℕ) : ℝ) + 1 - 2 * ((P / 8 : ℕ) : ℝ)))) * Real.exp (b * x) ≤
        lead R κ δ * (x + 1) ^ 4 * Real.exp (-(2 * b * x)) := by
    have e1 : Real.exp (-(κ * (((P / 2 : ℕ) : ℝ) + 1 - 2 * ((P / 8 : ℕ) : ℝ)))) ≤ Real.exp (-(10 * b * x)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      nlinarith [mul_le_mul_of_nonneg_left geo hκ.le, mul_le_mul_of_nonneg_right b2 x0]
    calc _ ≤ lead R κ δ * ((x + 1) ^ 4 * Real.exp (4 * b * x)) * Real.exp (-(10 * b * x)) * Real.exp (b * x) := by gcongr
      _ = lead R κ δ * (x + 1) ^ 4 * (Real.exp (4 * b * x) * Real.exp (-(10 * b * x)) * Real.exp (b * x)) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg b0.le x0])
  have t2 : 2 * ((Real.exp (4 * b * x))⁻¹ * ‖sqObs A‖) * Real.exp (b * x) ≤ 2 * (x + 1) ^ 4 * Real.exp (-(2 * b * x)) := by
    calc _ ≤ 2 * ((Real.exp (4 * b * x))⁻¹ * Real.exp (b * x)) * Real.exp (b * x) := by gcongr
      _ = 2 * Real.exp (-(2 * b * x)) := by
        rw [← Real.exp_neg, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        linarith
  have t1 : Real.exp (-(c * x)) ≤ (x + 1) ^ 4 * Real.exp (-(2 * b * x)) := by
    calc _ ≤ Real.exp (-(2 * b * x)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right b1 x0))
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le one
  have cov' : ‖⟪A, B⟫_ℂ - ⟪A, Obs.one _⟫_ℂ * ⟪Obs.one _, B⟫_ℂ‖ ≤ (lead R κ δ + 2) * (x + 1) ^ 4 * Real.exp (-(2 * b * x)) := by
    refine cov.trans ((mul_le_mul_of_nonneg_left mB (by positivity)).trans ?_)
    rw [add_mul]
    refine (add_le_add t3 t2).trans (le_of_eq (by ring))
  have tri : ‖(wholeSector C N p).connected (P / 2) (word C N p v f)‖ ≤
      Real.exp (-(c * x)) + (lead R κ δ + 2) * (x + 1) ^ 4 * Real.exp (-(2 * b * x)) := by
    refine (norm_le_norm_sub_add _ (⟪A, B⟫_ℂ - ⟪A, Obs.one _⟫_ℂ * ⟪Obs.one _, B⟫_ℂ)).trans (add_le_add err cov')
  refine tri.trans ?_
  calc _ ≤ (lead R κ δ + 3) * (x + 1) ^ 4 * Real.exp (-(b * x)) * Real.exp (-(b * x)) := by
        have : Real.exp (-(2 * b * x)) = Real.exp (-(b * x)) * Real.exp (-(b * x)) := by rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc _ (Real.exp (-(b * x))), ← this]
        linarith
    _ ≤ 1 * Real.exp (-(b * x)) := mul_le_mul_of_nonneg_right small (Real.exp_pos _).le
    _ = _ := one_mul _

/-- **The strong goal for `SU(2)` from blocked fields at one scale.** `published` is the published theorem, not verified here. `openBlocked` is
**open**: blocked laws at one level with the ultraviolet clause `Readout` and the infrared clause `LimitBox`. -/
theorem su2_massGapStrong_of_blocked (published : UpstreamFullExistence)
    (openBlocked : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ∃ (r : ℕ) (S : BlockedLaws C r) (c : ℝ), 0 < c ∧ Readout S c ∧ LimitBox S) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C real => by
    obtain ⟨r, S, c, hc, read, box⟩ := openBlocked B C real
    obtain ⟨m, hm, half⟩ := halfDecay_of_blocked S hc read box
    exact ⟨2 * m, by positivity, RefereeDefect.localDecay_of_halfDecay real.upstream hm half⟩

end YangMills.VacuumConstant

#print axioms YangMills.VacuumConstant.tilt_decay
#print axioms YangMills.VacuumConstant.TiltBox.near
#print axioms YangMills.VacuumConstant.halfDecay_of_blocked
#print axioms YangMills.VacuumConstant.su2_massGapStrong_of_blocked
