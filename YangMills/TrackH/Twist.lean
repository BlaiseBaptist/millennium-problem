import YangMillsMassGap.R5_Wilson

/-!
# Track H.1: centre twists of the Wilson partition function

`G` is any `UGroup d` with `-1 ∈ G` (SU(2) is `UGroup.su2`; U(1) also qualifies, so nothing here can
distinguish a confining theory from a Coulomb phase).

* `twPartition G β s = ∫ exp (-β Σ_p (1 - (-1)^{s p} Re tr U_p / d)) dHaar`, for a ℤ₂-valued
  2-cochain `s` on plaquettes.
* `twPartition_coboundary`: `s ↦ s + δσ` does not change it (substitution `U_ℓ ↦ (-1)^{σ ℓ} U_ℓ`).
* `stack m c`: the temporal twist `m ∈ (ℤ₂)³`; the plaquettes `(x; 0, i)` with `x₀ = (c i)₀` and
  `x_i = (c i)_i` carry the sign `(-1)^{m i}`. Each plane has its own position `c i`.
* `twPartition_stack`: the value does not depend on the positions `c`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackH

variable {d : ℕ} {G : UGroup d}

/-! ## Signs and the central elements `±1` -/

/-- `(-1)^a` for `a ∈ ℤ₂`. -/
def sgn (a : ZMod 2) : ℝ := (-1) ^ a.val

theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

@[simp] theorem sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] theorem sgn_one : sgn 1 = -1 := by
  have : (1 : ZMod 2).val = 1 := rfl
  simp [sgn, this]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [h]

theorem abs_sgn (a : ZMod 2) : |sgn a| = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- The central element `(-1)^a` of `G`. -/
def zc (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (a : ZMod 2) : G.carrier :=
  if a = 0 then 1 else ⟨-1, h⟩

variable {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}

theorem coe_zc (a : ZMod 2) :
    (zc h a : Matrix (Fin d) (Fin d) ℂ) = ((sgn a : ℝ) : ℂ) • 1 := by
  rcases zmod2_cases a with rfl | rfl <;> simp [zc]

theorem zc_central (a : ZMod 2) (u : G.carrier) : zc h a * u = u * zc h a := by
  apply Subtype.ext
  simp [coe_zc]

theorem zc_add (a b : ZMod 2) : zc h (a + b) = zc h a * zc h b := by
  apply Subtype.ext
  simp only [coe_zc, sgn_add, Submonoid.coe_mul, Complex.ofReal_mul, smul_mul_smul_comm, mul_one]

@[simp] theorem zc_zero : zc h 0 = 1 := by simp [zc]

theorem zc_inv (a : ZMod 2) : (zc h a)⁻¹ = zc h a := by
  rw [inv_eq_iff_mul_eq_one, ← zc_add]
  rcases zmod2_cases a with rfl | rfl
  · simp
  · rw [show (1 : ZMod 2) + 1 = 0 by decide, zc_zero]

theorem re_trace_zc (a : ZMod 2) (u : G.carrier) :
    (Matrix.trace ((zc h a * u : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re =
      sgn a * (Matrix.trace (u : Matrix (Fin d) (Fin d) ℂ)).re := by
  simp [coe_zc, Matrix.trace_smul]

/-- `-1 ∈ SU(2)`. -/
theorem neg_one_mem_su2 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ UGroup.su2.carrier := by
  show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · simp
  · simp [Matrix.det_fin_two]

/-! ## Twisted partition functions -/

section General

variable {X : Type} [Lattice4D X]

/-- Plaquette term with the sign `(-1)^{s p}`. -/
def twTerm (s : Plaquette X → ZMod 2) (U : GaugeConfig G X) (p : Plaquette X) : ℝ :=
  1 - sgn (s p) *
    (Matrix.trace ((plaquetteHolonomy U p : G.carrier) : Matrix (Fin d) (Fin d) ℂ)).re / d

theorem twTerm_zero (U : GaugeConfig G X) (p : Plaquette X) : twTerm 0 U p = plaqTerm U p := by
  simp [twTerm, plaqTerm]

theorem twTerm_nonneg (s : Plaquette X → ZMod 2) (U : GaugeConfig G X) (p : Plaquette X) :
    0 ≤ twTerm s U p := by
  have h1 := abs_re_trace_div_le (plaquetteHolonomy U p)
  have h2 : |sgn (s p) * (Matrix.trace ((plaquetteHolonomy U p : G.carrier) :
      Matrix (Fin d) (Fin d) ℂ)).re / d| ≤ 1 := by
    rw [mul_div_assoc, abs_mul, abs_sgn, one_mul]; exact h1
  unfold twTerm
  linarith [(abs_le.1 h2).2]

theorem continuous_twTerm (s : Plaquette X → ZMod 2) (p : Plaquette X) :
    Continuous fun U : GaugeConfig G X => twTerm s U p :=
  continuous_const.sub ((continuous_const.mul (Complex.continuous_re.comp
    ((continuous_subtype_val.comp (continuous_holonomy p)).matrix_trace))).div_const (d : ℝ))

/-- The ℤ₂ coboundary of a 1-cochain. -/
def cob : (Link X → ZMod 2) →ₗ[ZMod 2] (Plaquette X → ZMod 2) where
  toFun σ p := σ ⟨p.site, p.dir1⟩ + σ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ +
    σ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ + σ ⟨p.site, p.dir2⟩
  map_add' σ τ := by funext p; simp only [Pi.add_apply]; ring
  map_smul' a σ := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem hol_central4 {M : Type} [Group M] {a b c e : M} (hb : ∀ u, b * u = u * b) (hc : ∀ u, c * u = u * c) (he : ∀ u, e * u = u * e)
    (x y z w : M) : a * x * (b * y) * (c * z)⁻¹ * (e * w)⁻¹ =
      a * b * c⁻¹ * e⁻¹ * (x * y * z⁻¹ * w⁻¹) := by
  have hc' : ∀ u, c⁻¹ * u = u * c⁻¹ := fun u => ((show Commute c u from hc u).inv_left).eq
  have he' : ∀ u, e⁻¹ * u = u * e⁻¹ := fun u => ((show Commute e u from he u).inv_left).eq
  calc a * x * (b * y) * (c * z)⁻¹ * (e * w)⁻¹
      = a * (x * b) * y * (z⁻¹ * c⁻¹) * (w⁻¹ * e⁻¹) := by group
    _ = a * (b * x) * y * (c⁻¹ * z⁻¹) * (e⁻¹ * w⁻¹) := by rw [hb x, hc', he']
    _ = a * b * ((x * y) * c⁻¹) * (z⁻¹ * e⁻¹) * w⁻¹ := by group
    _ = a * b * (c⁻¹ * (x * y)) * (e⁻¹ * z⁻¹) * w⁻¹ := by rw [← hc' (x * y), ← he' z⁻¹]
    _ = a * b * c⁻¹ * ((x * y) * e⁻¹) * z⁻¹ * w⁻¹ := by group
    _ = a * b * c⁻¹ * (e⁻¹ * (x * y)) * z⁻¹ * w⁻¹ := by rw [← he' (x * y)]
    _ = _ := by group

theorem hol_signed (σ : Link X → ZMod 2) (U : GaugeConfig G X) (p : Plaquette X) :
    plaquetteHolonomy (fun ℓ => zc h (σ ℓ) * U ℓ) p = zc h (cob σ p) * plaquetteHolonomy U p := by
  have hc := fun a => zc_central (h := h) a
  show zc h _ * _ * (zc h _ * _) * (zc h _ * _)⁻¹ * (zc h _ * _)⁻¹ = _
  rw [hol_central4 (hc _) (hc _) (hc _), zc_inv, zc_inv, ← zc_add, ← zc_add, ← zc_add]
  rfl

theorem twTerm_signed (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier)
    (s : Plaquette X → ZMod 2) (σ : Link X → ZMod 2) (U : GaugeConfig G X)
    (p : Plaquette X) : twTerm s (fun ℓ => zc h (σ ℓ) * U ℓ) p = twTerm (s + cob σ) U p := by
  unfold twTerm
  rw [hol_signed, re_trace_zc, Pi.add_apply, sgn_add]
  ring

variable [Fintype X]

/-- Boltzmann weight with twist `s`. -/
def twBoltz (β : ℝ) (s : Plaquette X → ZMod 2) (U : GaugeConfig G X) : ℝ :=
  Real.exp (-(β * ∑ p, twTerm s U p))

theorem continuous_twBoltz (β : ℝ) (s : Plaquette X → ZMod 2) :
    Continuous fun U : GaugeConfig G X => twBoltz β s U :=
  Real.continuous_exp.comp
    (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_twTerm s p)).neg

variable (G) in
/-- **Twisted partition function** for the sign field `s`. -/
def twPartition (β : ℝ) (s : Plaquette X → ZMod 2) : ℝ :=
  ∫ U, twBoltz β s U ∂(haarConfigG G (Site := X))

theorem twPartition_zero (β : ℝ) :
    twPartition G β (0 : Plaquette X → ZMod 2) = partitionG G (Site := X) β := by
  unfold twPartition partitionG twBoltz boltz wilsonAction
  simp only [twTerm_zero]

theorem integrable_twBoltz {β : ℝ} (hβ : 0 ≤ β) (s : Plaquette X → ZMod 2) :
    Integrable (twBoltz β s) (haarConfigG G (Site := X)) :=
  Integrable.of_bound (continuous_twBoltz β s).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, twBoltz, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg hβ (Finset.sum_nonneg fun p _ => twTerm_nonneg s U p))))

/-- `0 < Z_s`, for every sign field. -/
theorem twPartition_pos {β : ℝ} (hβ : 0 ≤ β) (s : Plaquette X → ZMod 2) :
    0 < twPartition G β s := by
  refine (integral_pos_iff_support_of_nonneg (fun U => (Real.exp_pos _).le)
    (integrable_twBoltz hβ s)).2 ?_
  have : Function.support (twBoltz (G := G) β s) = Set.univ := by
    ext U; simp [twBoltz, (Real.exp_pos _).ne']
  show 0 < haarConfigG G (Function.support (twBoltz (G := G) β s))
  rw [this]
  simp

/-- **A coboundary can be absorbed**: `Z_{s + δσ} = Z_s`. -/
theorem twPartition_coboundary (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ)
    (s : Plaquette X → ZMod 2) (σ : Link X → ZMod 2) :
    twPartition G β (s + cob σ) = twPartition G β s := by
  have hf : ∀ ℓ : Link X, AEMeasurable (fun u : G.carrier => zc h (σ ℓ) * u * 1) (haarG G) :=
    fun ℓ => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hmap : (haarConfigG G (Site := X)).map (fun U ℓ => zc h (σ ℓ) * U ℓ * 1) =
      haarConfigG G := by
    unfold haarConfigG
    rw [Measure.pi_map_pi hf]
    congr 1
    funext ℓ
    exact haarSU2_map_mul_mul _ _
  have hm : Measurable (fun (U : GaugeConfig G X) ℓ => zc h (σ ℓ) * U ℓ * 1) :=
    measurable_pi_lambda _ fun ℓ =>
      ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp
        (measurable_pi_apply ℓ)
  have hi := integral_map (μ := haarConfigG G (Site := X)) hm.aemeasurable
    (f := twBoltz β s) (continuous_twBoltz β s).aestronglyMeasurable
  rw [hmap] at hi
  unfold twPartition
  rw [hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  simp only [twBoltz, mul_one, twTerm_signed h]

theorem twPartition_congr (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ)
    {s s' : Plaquette X → ZMod 2} (hs : s - s' ∈ LinearMap.range (cob (X := X))) :
    twPartition G β s = twPartition G β s' := by
  obtain ⟨σ, hσ⟩ := hs
  rw [← twPartition_coboundary h β s' σ, hσ, add_sub_cancel]

end General

/-! ## Temporal twists on `QTorus N` -/

/-- The group of temporal twists, and of electric fluxes. -/
abbrev K3 := Fin 3 → ZMod 2

variable {N : Fin 4 → ℕ}

/-- Indicator of the stack in the `(0, i)` planes at position `(c 0, c i)`. -/
def stack1 (i : Fin 3) (c : QTorus N) (p : Plaquette (QTorus N)) : ZMod 2 :=
  if p.dir1 = 0 ∧ p.dir2 = i.succ ∧ p.site 0 = c 0 ∧ p.site i.succ = c i.succ then 1 else 0

/-- The temporal twist `m`, with the stack of the plane `(0, i)` at position `c i`. -/
def stack (m : K3) (c : Fin 3 → QTorus N) : Plaquette (QTorus N) → ZMod 2 :=
  ∑ i, m i • stack1 i (c i)

theorem stack1_congr (i : Fin 3) {c c' : QTorus N} (h0 : c 0 = c' 0)
    (hi : c i.succ = c' i.succ) : stack1 i c = stack1 i c' := by
  funext p; simp only [stack1, h0, hi]

private theorem ind2 (P Q : Prop) [Decidable P] [Decidable Q] :
    (if Q then (1 : ZMod 2) else 0) - (if P then 1 else 0) =
      (if P then 1 else 0) + (if Q then 1 else 0) := by
  split_ifs <;> decide

theorem stack1_shift_time (i : Fin 3) (c : QTorus N) :
    stack1 i (qshift c 0) - stack1 i c ∈ LinearMap.range (cob (X := QTorus N)) := by
  refine ⟨fun ℓ => if ℓ.dir = i.succ ∧ ℓ.site 0 = c 0 + 1 ∧ ℓ.site i.succ = c i.succ
    then 1 else 0, ?_⟩
  funext ⟨x, μ, ν, hlt⟩
  have hν : ν ≠ 0 := ((Fin.zero_le _).trans_lt hlt).ne'
  have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  show _ + _ + _ + _ = stack1 i (qshift c 0) ⟨x, μ, ν, hlt⟩ - stack1 i c ⟨x, μ, ν, hlt⟩
  simp only [stack1, shift_qtorus, qshift, hi0, if_true, if_false, add_zero]
  by_cases hμ : μ = 0
  · subst hμ
    by_cases hνi : ν = i.succ
    · subst hνi
      simp only [hi0.symm, hi0, false_and, if_false, true_and, if_true, add_zero, zero_add,
        add_left_inj, ind2]
    · simp [hνi, hi0.symm]
  · have hμ' : (0 : Fin 4) ≠ μ := Ne.symm hμ
    have hν' : (0 : Fin 4) ≠ ν := Ne.symm hν
    simp only [hμ, hμ', hν', false_and, if_false, sub_zero, add_zero]
    by_cases h1 : μ = i.succ
    · have h3 : ν ≠ i.succ := fun e => hlt.ne (h1.trans e.symm)
      simp only [h1, h3, Ne.symm h3, false_and, if_false, add_zero, h2]
    · by_cases h3 : ν = i.succ
      · simp only [h1, h3, Ne.symm h1, false_and, if_false, add_zero, zero_add, h2]
      · simp [h1, h3]

theorem stack1_shift_space (i : Fin 3) (c : QTorus N) :
    stack1 i (qshift c i.succ) - stack1 i c ∈ LinearMap.range (cob (X := QTorus N)) := by
  refine ⟨fun ℓ => if ℓ.dir = 0 ∧ ℓ.site 0 = c 0 ∧ ℓ.site i.succ = c i.succ + 1
    then 1 else 0, ?_⟩
  funext ⟨x, μ, ν, hlt⟩
  have hν : ν ≠ 0 := ((Fin.zero_le _).trans_lt hlt).ne'
  have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  show _ + _ + _ + _ = stack1 i (qshift c i.succ) ⟨x, μ, ν, hlt⟩ - stack1 i c ⟨x, μ, ν, hlt⟩
  simp only [stack1, shift_qtorus, qshift, hi0.symm, if_true, if_false, add_zero]
  by_cases hμ : μ = 0
  · subst hμ
    have hν' : (0 : Fin 4) ≠ ν := Ne.symm hν
    by_cases hνi : ν = i.succ
    · subst hνi
      simp only [hi0.symm, hi0, false_and, if_false, true_and, if_true, add_zero,
        add_left_inj, ind2]
      exact add_comm _ _
    · have h3 : i.succ ≠ ν := Ne.symm hνi
      simp only [hν, hν', hνi, h3, false_and, if_false, true_and, add_zero, h2, sub_zero]
  · simp [hμ, hν]

theorem stack1_iterate (i : Fin 3) (μ : Fin 4)
    (H : ∀ c : QTorus N, stack1 i (qshift c μ) - stack1 i c ∈
      LinearMap.range (cob (X := QTorus N))) (k : ℕ) (c : QTorus N) :
    stack1 i (fun ν => c ν + if ν = μ then (k : ZMod (N ν)) else 0) - stack1 i c ∈
      LinearMap.range (cob (X := QTorus N)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (fun ν => c ν + if ν = μ then ((k + 1 : ℕ) : ZMod (N ν)) else 0) =
        qshift (fun ν => c ν + if ν = μ then (k : ZMod (N ν)) else 0) μ := by
      funext ν
      simp only [qshift]
      split_ifs <;> push_cast <;> ring
    rw [e]
    have := Submodule.add_mem _ (H (fun ν => c ν + if ν = μ then (k : ZMod (N ν)) else 0)) ih
    rwa [sub_add_sub_cancel] at this

variable [∀ μ, NeZero (N μ)]

/-- Two positions of a stack differ by a coboundary. -/
theorem stack1_move (i : Fin 3) (c c' : QTorus N) :
    stack1 i c' - stack1 i c ∈ LinearMap.range (cob (X := QTorus N)) := by
  have hi0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have h1 := stack1_iterate i 0 (stack1_shift_time i) (c' 0 - c 0).val c
  have h2 := stack1_iterate i i.succ (stack1_shift_space i) (c' i.succ - c i.succ).val
    (fun ν => c ν + if ν = 0 then (((c' 0 - c 0).val : ℕ) : ZMod (N ν)) else 0)
  have h3 := Submodule.add_mem _ h2 h1
  rw [sub_add_sub_cancel] at h3
  rwa [stack1_congr i (c' := c') (by simp [hi0.symm]) (by simp [hi0])] at h3

/-- **Independence of the position**: moving any of the three stacks does not change `Z`. -/
theorem twPartition_stack (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ) (m : K3)
    (c c' : Fin 3 → QTorus N) :
    twPartition G β (stack m c) = twPartition G β (stack m c') := by
  refine twPartition_congr h β ?_
  unfold stack
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (stack1_move i _ _)

end YangMills.TrackH
