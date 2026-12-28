import YangMillsMassGap.R5_Wilson
import YangMills.TrackAA.Z2

/-!
# Track AA, part 2: the exact SO(3) × ℤ₂ decomposition of the Wilson theory

`G` is any `UGroup d` containing `-1` (SU(2) in particular). For `σ : Link → ℤˣ` put
`(act σ U) ℓ = σ ℓ • U ℓ`. Haar measure is invariant (`act_map`), a holonomy along a path `w`
picks up the sign `loopChar w σ` (`loopHol_act`), and therefore (`boltz_act`)

  `boltz β (act σ U) = exp (-β |P|) * wt χP (kap β U) σ`,  `kap β U p = β * (Re tr U_p) / d`,

the Boltzmann weight of the ℤ₂ gauge theory on the links with plaquette couplings `kap β U` of
either sign. Averaging over `σ`:

* `master`: `∫ F boltz = exp (-β|P|) / 2^|links| * ∫ ∑ σ, F (act σ U) * wt χP (kap β U) σ`;
* `partition_decomp`, `ZqG_su2_decomp`: `Z = exp (-β|P|) / 2^|links| * ∫ Zs χP (kap β U) dU`.

No hypothesis on `β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TrackAA

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

variable {d : ℕ} {G : UGroup d}

/-! ## The centre element `±1` -/

/-- `±1` as an element of the gauge group. -/
def zc (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (u : ℤˣ) : G.carrier :=
  if u = 1 then 1 else ⟨-1, h⟩

variable {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}

theorem zc_one : zc h 1 = 1 := if_pos rfl

theorem zc_neg_one : zc h (-1) = ⟨-1, h⟩ := if_neg (by decide)

theorem coe_zc (u : ℤˣ) :
    ((zc h u : G.carrier) : Matrix (Fin d) (Fin d) ℂ) = ((sg u : ℝ) : ℂ) • 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [zc_one]; simp
  · rw [zc_neg_one]; simp

theorem zc_central (u : ℤˣ) (g : G.carrier) : zc h u * g = g * zc h u := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_zc]
  simp

theorem zc_mul (u v : ℤˣ) : zc h (u * v) = zc h u * zc h v := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, coe_zc, coe_zc, coe_zc, sg_mul, Complex.ofReal_mul, Matrix.smul_mul,
    Matrix.one_mul, smul_smul]

theorem zc_inv (u : ℤˣ) : (zc h u)⁻¹ = zc h u :=
  inv_eq_of_mul_eq_one_left (by rw [← zc_mul, Int.units_mul_self, zc_one])

theorem re_trace_zc (u : ℤˣ) (g : G.carrier) :
    (Matrix.trace ((zc h u * g : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re =
      sg u * (Matrix.trace (g : Matrix (Fin d) (Fin d) ℂ)).re := by
  rw [Submonoid.coe_mul, coe_zc, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- `-1 ∈ SU(2)`. -/
theorem neg_one_mem_su2 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ UGroup.su2.carrier := by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · simp
  · simp [Matrix.det_fin_two]

/-! ## Paths, holonomies and their ℤ₂ characters -/

variable {X : Type} [Lattice4D X]

/-- One step of a path: a link, traversed forwards (`true`) or backwards. -/
def stepHol (U : GaugeConfig G X) (e : Link X × Bool) : G.carrier :=
  if e.2 then U e.1 else (U e.1)⁻¹

/-- Holonomy along a list of oriented links. -/
def loopHol (U : GaugeConfig G X) (w : List (Link X × Bool)) : G.carrier :=
  (w.map (stepHol U)).prod

/-- The ℤ₂ character of a path: the product of the link signs along it. -/
def loopChar (w : List (Link X × Bool)) : (Link X → ℤˣ) →* ℤˣ where
  toFun σ := (w.map fun e => σ e.1).prod
  map_one' := by simp
  map_mul' σ τ := by simp [List.prod_map_mul]

/-- The ℤ₂ link variables acting on the gauge field. -/
def act (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (σ : Link X → ℤˣ)
    (U : GaugeConfig G X) : GaugeConfig G X := fun ℓ => zc h (σ ℓ) * U ℓ

theorem stepHol_act (σ : Link X → ℤˣ) (U : GaugeConfig G X) (e : Link X × Bool) :
    stepHol (act h σ U) e = zc h (σ e.1) * stepHol U e := by
  unfold stepHol act
  cases e.2
  · simp only [Bool.false_eq_true, if_false]
    rw [mul_inv_rev, zc_inv, zc_central]
  · simp

theorem loopHol_cons (U : GaugeConfig G X) (e : Link X × Bool) (w : List (Link X × Bool)) :
    loopHol U (e :: w) = stepHol U e * loopHol U w := by
  simp [loopHol]

theorem loopChar_cons (σ : Link X → ℤˣ) (e : Link X × Bool) (w : List (Link X × Bool)) :
    loopChar (e :: w) σ = σ e.1 * loopChar w σ := by
  simp [loopChar]

theorem loopHol_act (σ : Link X → ℤˣ) (U : GaugeConfig G X) (w : List (Link X × Bool)) :
    loopHol (act h σ U) w = zc h (loopChar w σ) * loopHol U w := by
  induction w with
  | nil => simp [loopHol, loopChar, zc_one]
  | cons e w ih =>
    rw [loopHol_cons, loopHol_cons, loopChar_cons, ih, stepHol_act, zc_mul]
    calc zc h (σ e.1) * stepHol U e * (zc h (loopChar w σ) * loopHol U w)
        = zc h (σ e.1) * (stepHol U e * zc h (loopChar w σ)) * loopHol U w := by
          simp only [mul_assoc]
      _ = zc h (σ e.1) * zc h (loopChar w σ) * (stepHol U e * loopHol U w) := by
          rw [← zc_central]; simp only [mul_assoc]

/-- The boundary of a plaquette as a path. -/
def plaqLoop (p : Plaquette X) : List (Link X × Bool) :=
  [(⟨p.site, p.dir1⟩, true), (⟨Lattice4D.shift p.site p.dir1, p.dir2⟩, true),
    (⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, false), (⟨p.site, p.dir2⟩, false)]

theorem hol_eq_loopHol (U : GaugeConfig G X) (p : Plaquette X) :
    plaquetteHolonomy U p = loopHol U (plaqLoop p) := by
  simp [plaquetteHolonomy, loopHol, plaqLoop, stepHol, mul_assoc]

/-- `(1/d) Re tr U_p`, so that `plaqTerm U p = 1 - pt U p`. -/
def pt (U : GaugeConfig G X) (p : Plaquette X) : ℝ :=
  (Matrix.trace ((plaquetteHolonomy U p : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d

theorem plaqTerm_eq (U : GaugeConfig G X) (p : Plaquette X) : plaqTerm U p = 1 - pt U p := rfl

theorem abs_pt_le (U : GaugeConfig G X) (p : Plaquette X) : |pt U p| ≤ 1 :=
  abs_re_trace_div_le _

theorem continuous_pt (p : Plaquette X) : Continuous fun U : GaugeConfig G X => pt U p := by
  have := (continuous_plaqTerm (G := G) p)
  have e : (fun U : GaugeConfig G X => pt U p) = fun U => 1 - plaqTerm U p := by
    funext U; rw [plaqTerm_eq]; ring
  rw [e]; exact continuous_const.sub this

/-- The plaquette characters of the ℤ₂ gauge theory on the links. -/
def χP (p : Plaquette X) : (Link X → ℤˣ) →* ℤˣ := loopChar (plaqLoop p)

theorem pt_act (σ : Link X → ℤˣ) (U : GaugeConfig G X) (p : Plaquette X) :
    pt (act h σ U) p = sg (χP p σ) * pt U p := by
  unfold pt χP
  rw [hol_eq_loopHol, loopHol_act, re_trace_zc, hol_eq_loopHol, mul_div_assoc]

/-- The ℤ₂ plaquette couplings induced by the gauge field: `K_p(U) = β (1/d) Re tr U_p`. -/
def kap (β : ℝ) (U : GaugeConfig G X) (p : Plaquette X) : ℝ := β * pt U p

theorem abs_kap_le {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig G X) (p : Plaquette X) :
    |kap β U p| ≤ β := by
  unfold kap
  rw [abs_mul, abs_of_nonneg hβ]
  exact mul_le_of_le_one_right hβ (abs_pt_le U p)

theorem kap_act (β : ℝ) (σ : Link X → ℤˣ) (U : GaugeConfig G X) :
    kap β (act h σ U) = fun p => kap β U p * sg (χP p σ) := by
  funext p; unfold kap; rw [pt_act]; ring

variable [Fintype X] [DecidableEq X]

/-- **The Boltzmann weight along a ℤ₂ orbit is a ℤ₂ gauge weight.** -/
theorem boltz_act (β : ℝ) (σ : Link X → ℤˣ) (U : GaugeConfig G X) :
    boltz β (act h σ U) =
      Real.exp (-(β * Fintype.card (Plaquette X))) * wt χP (kap β U) σ := by
  unfold boltz wilsonAction wt kap
  rw [← Real.exp_add]
  congr 1
  simp only [plaqTerm_eq, pt_act, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [mul_sub, Finset.mul_sum]
  have : ∀ p : Plaquette X, β * (sg (χP p σ) * pt U p) = β * pt U p * sg (χP p σ) :=
    fun p => by ring
  rw [Finset.sum_congr rfl fun p _ => this p]
  ring

theorem measurable_act (σ : Link X → ℤˣ) :
    Measurable (act h σ : GaugeConfig G X → GaugeConfig G X) :=
  measurable_pi_lambda _ fun ℓ =>
    (continuous_const.mul continuous_id).measurable.comp (measurable_pi_apply ℓ)

/-- **Haar measure is invariant under the ℤ₂ link variables.** -/
theorem act_map (σ : Link X → ℤˣ) :
    (haarConfigG G (Site := X)).map (act h σ) = haarConfigG G := by
  have hf : ∀ ℓ : Link X, AEMeasurable (fun u : G.carrier => zc h (σ ℓ) * u) (haarG G) :=
    fun ℓ => (continuous_const.mul continuous_id).measurable.aemeasurable
  have hact : (act h σ : GaugeConfig G X → GaugeConfig G X) =
      fun U ℓ => (fun u : G.carrier => zc h (σ ℓ) * u) (U ℓ) := rfl
  unfold haarConfigG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext ℓ
  exact haarSU2_map_mul_left _

theorem integral_act (σ : Link X → ℤˣ) (f : GaugeConfig G X → ℝ)
    (hf : AEStronglyMeasurable f (haarConfigG G (Site := X))) :
    ∫ U, f (act h σ U) ∂(haarConfigG G) = ∫ U, f U ∂(haarConfigG G (Site := X)) := by
  have hf' : AEStronglyMeasurable f ((haarConfigG G (Site := X)).map (act h σ)) := by
    rwa [act_map]
  rw [← integral_map (measurable_act σ).aemeasurable hf', act_map]

theorem integrable_act (σ : Link X → ℤˣ) (f : GaugeConfig G X → ℝ)
    (hf : Integrable f (haarConfigG G (Site := X))) :
    Integrable (fun U => f (act h σ U)) (haarConfigG G (Site := X)) := by
  have hf' : Integrable f ((haarConfigG G (Site := X)).map (act h σ)) := by rwa [act_map]
  exact hf'.comp_measurable (measurable_act σ)

/-- **Master identity.** Insert an average over ℤ₂ link variables: for every integrand,
`∫ f = 2^{-|links|} ∫ ∑ σ, f (σ U)`. -/
theorem integral_avg (f : GaugeConfig G X → ℝ)
    (hf : Integrable f (haarConfigG G (Site := X))) :
    ∫ U, f U ∂(haarConfigG G (Site := X)) =
      (Fintype.card (Link X → ℤˣ) : ℝ)⁻¹ *
        ∫ U, ∑ σ : Link X → ℤˣ, f (act h σ U) ∂(haarConfigG G (Site := X)) := by
  rw [integral_finsetSum _ fun σ _ => integrable_act σ f hf,
    Finset.sum_congr rfl fun σ _ => integral_act σ f hf.aestronglyMeasurable,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- **Master identity with the Wilson weight**: the ℤ₂ variables see the ℤ₂ gauge theory with
couplings `kap β U`. -/
theorem master (β : ℝ) (F : GaugeConfig G X → ℝ)
    (hF : Integrable (fun U => F U * boltz β U) (haarConfigG G (Site := X))) :
    ∫ U, F U * boltz β U ∂(haarConfigG G (Site := X)) =
      Real.exp (-(β * Fintype.card (Plaquette X))) * (Fintype.card (Link X → ℤˣ) : ℝ)⁻¹ *
        ∫ U, ∑ σ : Link X → ℤˣ, F (act h σ U) * wt χP (kap β U) σ
          ∂(haarConfigG G (Site := X)) := by
  have e : (fun U : GaugeConfig G X => ∑ σ : Link X → ℤˣ, F (act h σ U) * boltz β (act h σ U)) =
      fun U => Real.exp (-(β * Fintype.card (Plaquette X))) *
        ∑ σ : Link X → ℤˣ, F (act h σ U) * wt χP (kap β U) σ := by
    funext U
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [boltz_act]; ring
  rw [integral_avg (h := h) _ hF, e, integral_const_mul]
  ring

/-- **Decomposition of the partition function**: `Z = e^{-β|P|} 2^{-|links|} ∫ Z_{ℤ₂}(K(U)) dU`. -/
theorem partition_decomp (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ) :
    partitionG G (Site := X) β =
      Real.exp (-(β * Fintype.card (Plaquette X))) * (Fintype.card (Link X → ℤˣ) : ℝ)⁻¹ *
        ∫ U, Zs χP (kap β U) ∂(haarConfigG G (Site := X)) := by
  have hint : Integrable (fun U : GaugeConfig G X => (1 : ℝ) * boltz β U) (haarConfigG G) := by
    simp only [one_mul]
    exact (continuous_boltz β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have := master (h := h) β (fun _ => (1 : ℝ)) hint
  simp only [one_mul] at this
  exact this

/-- **The headline for the target's partition function**: SU(2) on the box `N`. -/
theorem ZqG_su2_decomp (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] :
    ZqG UGroup.su2 β N =
      Real.exp (-(β * Fintype.card (Plaquette (QTorus N)))) *
        (Fintype.card (Link (QTorus N) → ℤˣ) : ℝ)⁻¹ *
        ∫ U, Zs χP (kap β U) ∂(haarConfigG UGroup.su2 (Site := QTorus N)) := by
  rw [Zq_eq]; exact partition_decomp neg_one_mem_su2 β

end YangMills.TrackAA

#print axioms YangMills.TrackAA.master
#print axioms YangMills.TrackAA.ZqG_su2_decomp
