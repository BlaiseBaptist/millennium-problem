import YangMills.TrackF.MK
import YangMillsMassGap.R5_Wilson

/-!
# Track F: the easy side. Moving bonds does not decrease the partition function

Replace the weight `f(U_p)` by `f(U_p)^(a p)`, where for each orientation the powers `a` average to
`1` over the torus. Then the partition function does not decrease (`bond_move_upper`). The
Kadanoff move is `a = b^(d-2)` on the receiving plaquettes and `a = 0` on the moved ones, so this is
the bond moving half of Tomboulis's Proposition III.1, in one step and without convexity in an
interpolation parameter: Jensen, and translation invariance of the original measure.
It holds for every gauge group, SU(2) and U(1) alike.

NOT done here: checking `ha` for the Kadanoff powers (a count of residues, `b ∣ N_μ`), and the exact two-dimensional integration that turns the moved system on `Λ` into the
decimated system on `Λ/b`.
-/

set_option autoImplicit false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMillsMassGap.LSymm

noncomputable section

namespace YangMills.TrackF

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ}

/-- Translate a plaquette. -/
def ptrans (v : QTorus N) : Plaquette (QTorus N) ≃ Plaquette (QTorus N) where
  toFun p := ⟨p.site + v, p.dir1, p.dir2, p.h_lt⟩
  invFun p := ⟨p.site - v, p.dir1, p.dir2, p.h_lt⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

theorem shift_add (x v : QTorus N) (μ : Fin 4) :
    Lattice4D.shift (x + v) μ = Lattice4D.shift x μ + v := by
  funext ν
  simp only [shift_qtorus, qshift, Pi.add_apply]
  ring

/-- Translate a configuration. -/
def ctrans (v : QTorus N) (U : GaugeConfig G (QTorus N)) : GaugeConfig G (QTorus N) :=
  fun l => U (linkMap (Equiv.addRight v) (Equiv.refl _) l)

theorem holonomy_ctrans (v : QTorus N) (U : GaugeConfig G (QTorus N)) (p : Plaquette (QTorus N)) :
    plaquetteHolonomy (ctrans v U) p = plaquetteHolonomy U (ptrans v p) := by
  simp only [plaquetteHolonomy, ctrans, linkMap, ptrans, Equiv.coe_fn_mk, Equiv.coe_addRight,
    Equiv.refl_apply, shift_add]

variable [∀ μ, NeZero (N μ)]

theorem integral_ctrans (v : QTorus N) (F : GaugeConfig G (QTorus N) → ℝ) :
    ∫ U, F (ctrans v U) ∂(haarConfigG G (Site := QTorus N)) =
      ∫ U, F U ∂(haarConfigG G (Site := QTorus N)) := by
  let e := linkMap (Equiv.addRight v : QTorus N ≃ QTorus N) (Equiv.refl (Fin 4))
  have hmp := measurePreserving_piCongrLeft (fun _ : Link (QTorus N) => haarG G) e
  have h := hmp.integral_comp' (g := fun V : GaugeConfig G (QTorus N) => F (ctrans v V))
  unfold haarConfigG
  refine h.symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show F (ctrans v (MeasurableEquiv.piCongrLeft (fun _ => G.carrier) e U)) = F U
  congr 1
  funext l
  exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) e U l

/-- **Bond moving gives an upper bound.** -/
theorem bond_move_upper {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (a : Plaquette (QTorus N) → ℝ)
    (ha : ∀ p, ∑ v : QTorus N, a (ptrans v p) = Fintype.card (QTorus N)) :
    ∫ U, ∏ p : Plaquette (QTorus N), f (plaquetteHolonomy U p)
        ∂(haarConfigG G (Site := QTorus N)) ≤
      ∫ U, ∏ p : Plaquette (QTorus N), f (plaquetteHolonomy U p) ^ (a p)
        ∂(haarConfigG G (Site := QTorus N)) := by
  set μ := haarConfigG G (Site := QTorus N)
  set w : GaugeConfig G (QTorus N) → ℝ := fun U => ∏ p, f (plaquetteHolonomy U p) with hw
  set l : Plaquette (QTorus N) → GaugeConfig G (QTorus N) → ℝ :=
    fun p U => Real.log (f (plaquetteHolonomy U p)) with hl
  have hL : Continuous fun x => Real.log (f x) := hf.log fun x => (hf0 x).ne'
  have cl : ∀ p, Continuous (l p) := fun p => hL.comp (continuous_holonomy p)
  have cw : Continuous w := continuous_finsetProd _ fun p _ => hf.comp (continuous_holonomy p)
  have w0 : ∀ U, 0 < w U := fun U => Finset.prod_pos fun p _ => hf0 _
  have cT : Continuous fun U => ∑ p, (a p - 1) * l p U :=
    continuous_finsetSum _ fun p _ => continuous_const.mul (cl p)
  have wt : ∀ v U, w (ctrans v U) = w U := fun v U => by
    simp only [hw, holonomy_ctrans]
    exact Equiv.prod_comp (ptrans v) fun p => f (plaquetteHolonomy U p)
  set m : Plaquette (QTorus N) → ℝ := fun p => ∫ U, w U * l p U ∂μ with hm
  have mt : ∀ v p, m (ptrans v p) = m p := fun v p => by
    simp only [hm]
    refine Eq.trans ?_ (integral_ctrans v fun U => w U * l p U)
    simp only [wt, hl, holonomy_ctrans]
    rfl
  have zero : ∑ p, (a p - 1) * m p = 0 := by
    have hcard : (0 : ℝ) < Fintype.card (QTorus N) := by exact_mod_cast Fintype.card_pos
    have h1 : ∀ v : QTorus N, ∑ p, (a (ptrans v p) - 1) * m p = ∑ p, (a p - 1) * m p := fun v => by
      rw [← Equiv.sum_comp (ptrans v) fun p => (a p - 1) * m p]
      simp only [mt]
    have h2 : ∑ v : QTorus N, ∑ p, (a (ptrans v p) - 1) * m p = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ha]
      simp
    simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hcard.ne'
  have J := jensen μ cw cT w0
  have e1 : ∫ U, w U * ∑ p, (a p - 1) * l p U ∂μ = 0 := by
    rw [← zero]
    simp only [Finset.mul_sum, hm]
    refine (integral_finsetSum (f := fun p U => w U * ((a p - 1) * l p U)) _ fun p _ =>
      integrable_of_cont μ (cw.mul (continuous_const.mul (cl p)))).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
  have e2 : ∀ U, w U * Real.exp (∑ p, (a p - 1) * l p U) =
      ∏ p : Plaquette (QTorus N), f (plaquetteHolonomy U p) ^ (a p) := fun U => by
    simp only [hw, hl]
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Real.rpow_def_of_pos (hf0 _)]
    nth_rewrite 1 [← Real.exp_log (hf0 (plaquetteHolonomy U p))]
    rw [← Real.exp_add]; ring_nf
  rw [e1, zero_div] at J
  simp only [e2] at J
  have p1 : 0 < ∫ U, w U ∂μ := integral_pos_of_cont μ cw w0
  have p2 : 0 < ∫ U, ∏ p : Plaquette (QTorus N), f (plaquetteHolonomy U p) ^ (a p) ∂μ := by
    simp only [← e2]
    exact integral_pos_of_cont μ (cw.mul (Real.continuous_exp.comp cT)) fun U =>
      mul_pos (w0 U) (Real.exp_pos _)
  exact (Real.log_le_log_iff p1 p2).1 (by linarith)

end YangMills.TrackF

#print axioms YangMills.TrackF.bond_move_upper
