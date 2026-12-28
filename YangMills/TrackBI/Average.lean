import YangMills.TrackBI.Paths
import YangMills.TrackG.PathBlocking
import YangMills.TrackD.Core

/-!
# Track BI, part 11: the block average of parallel transports, for SU(2)

The block point of `y` is `R y`. For an offset `b` in the cube of half-width `R/2` around it and an
ordering `σ` of the axes, the path goes from `R y` to `R y + b` along the axes in the order `σ`, then `R`
steps in direction `μ`, then back by the same contour. `avg R U (y, μ)` is the mean of the transports
over all `b` and `σ`, a quaternion of norm at most `1` and a nonnegative multiple of an SU(2) element.
It is covariant under gauge transformations, block translations, axis permutations and reflections.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMillsMassGap.LSymm YangMills.TrackG YangMills.TrackD

noncomputable section

namespace YangMills.TrackBI

variable {R : ℕ} [hR : NeZero R] {N : Fin 4 → ℕ} [hN : ∀ μ, NeZero (N μ)]

/-- The base point of a block. -/
def bs (R : ℕ) (y : QTorus N) : QTorus (fine R N) :=
  fun ν => ((R * (y ν).val : ℕ) : ZMod (fine R N ν))

/-- A signed leg: `j - r` steps in direction `ν`. -/
def leg (r : ℕ) (ν : Fin 4) (j : ℕ) : List Step :=
  List.replicate (j - r) (ν, true) ++ List.replicate (r - j) (ν, false)

/-- Offsets and orderings of the axes. -/
abbrev Idx (R : ℕ) := (Fin 4 → Fin (2 * (R / 2) + 1)) × Equiv.Perm (Fin 4)

/-- The contour from the block point to the offset. -/
def pre (i : Idx R) : List Step :=
  ((List.finRange 4).map fun k => leg (R / 2) (i.2 k) (i.1 (i.2 k))).flatten

/-- The whole path. -/
def wd (i : Idx R) (μ : Fin 4) : List Step :=
  pre i ++ List.replicate R (μ, true) ++ rev (pre i)

/-- The block average. -/
def avg (R : ℕ) [NeZero R] (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (ℓ : Link (QTorus N)) :
    ℍ[ℝ] :=
  (Fintype.card (Idx R) : ℝ)⁻¹ • ∑ i : Idx R, qt (tr U (bs R ℓ.site) (wd i ℓ.dir))

theorem continuous_avg (ℓ : Link (QTorus N)) :
    Continuous fun U : GaugeConfig UGroup.su2 (QTorus (fine R N)) => avg R U ℓ := by
  unfold avg
  have h : Continuous fun U : GaugeConfig UGroup.su2 (QTorus (fine R N)) =>
      ∑ i : Idx R, qt (tr U (bs R ℓ.site) (wd i ℓ.dir)) :=
    continuous_finsetSum _ fun i _ => continuous_qt.comp (continuous_tr _ _)
  exact h.const_smul ((Fintype.card (Idx R) : ℝ)⁻¹)

theorem norm_avg_le (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (ℓ : Link (QTorus N)) :
    ‖avg R U ℓ‖ ≤ 1 := by
  unfold avg
  have hc : (0 : ℝ) < Fintype.card (Idx R) := Nat.cast_pos.2 Fintype.card_pos
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, mul_one]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_qt]

/-- The average is a nonnegative multiple of an SU(2) element. -/
theorem avg_eq_smul (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (ℓ : Link (QTorus N)) :
    ∃ (r : ℝ) (W : S2), 0 ≤ r ∧ r ≤ 1 ∧ avg R U ℓ = r • qt W := by
  by_cases h : avg R U ℓ = 0
  · exact ⟨0, 1, le_rfl, zero_le_one, by rw [h, zero_smul]⟩
  · have hn : ‖avg R U ℓ‖ ≠ 0 := norm_ne_zero_iff.2 h
    obtain ⟨W, hW⟩ := exists_qt (q := ‖avg R U ℓ‖⁻¹ • avg R U ℓ) (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
    exact ⟨_, W, norm_nonneg _, norm_avg_le U ℓ, by rw [hW, smul_inv_smul₀ hn]⟩

/-! ## Geometry of the paths -/

theorem bs_shift (y : QTorus N) (μ : Fin 4) :
    bs R (Lattice4D.shift y μ) = bs R y + dsp (fine R N) (List.replicate R (μ, true)) := by
  funext ν
  have hd : dsp (fine R N) (List.replicate R (μ, true)) ν = if ν = μ then (R : ZMod (fine R N ν))
      else 0 := by
    rw [dsp, List.map_replicate, List.sum_replicate, Pi.smul_apply]
    by_cases h : ν = μ <;> simp [dsp1, h]
  rw [Pi.add_apply, hd]
  by_cases h : ν = μ
  · subst h
    rw [if_pos rfl]
    have hc : ∀ a b : ℕ, (a : ZMod (N ν)) = b → ((R * a : ℕ) : ZMod (fine R N ν)) = (R * b : ℕ) :=
      fun a b hab => (ZMod.natCast_eq_natCast_iff _ _ _).2
        (Nat.ModEq.mul_left' R ((ZMod.natCast_eq_natCast_iff _ _ _).1 hab))
    have := hc ((Lattice4D.shift y ν) ν).val ((y ν).val + 1) (by
      rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val]
      simp [shift_qtorus, qshift])
    unfold bs
    rw [this]; push_cast; ring
  · rw [if_neg h, add_zero]
    unfold bs; rw [shift_other y h]

theorem en_wd (i : Idx R) (y : QTorus N) (μ : Fin 4) :
    en (bs R y) (wd i μ) = bs R (Lattice4D.shift y μ) := by
  rw [en_eq, wd, dsp_append, dsp_append, dsp_rev, bs_shift]; abel

/-- **Gauge covariance of the average.** -/
theorem avg_gauge (g : GaugeTransformation UGroup.su2 (QTorus (fine R N)))
    (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (ℓ : Link (QTorus N)) :
    avg R (gaugeAction g U) ℓ = qt (g (bs R ℓ.site)) * avg R U ℓ *
      star (qt (g (bs R (Lattice4D.shift ℓ.site ℓ.dir)))) := by
  unfold avg
  simp only [tr_gauge, en_wd, qt_mul, qt_inv]
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_smul_comm, smul_mul_assoc]

theorem rev_map (f : Step → Step) (hf : ∀ s : Step, f (s.1, !s.2) = ((f s).1, !(f s).2))
    (w : List Step) : (rev w).map f = rev (w.map f) := by
  unfold rev
  rw [List.map_reverse, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun s _ => hf s

theorem rev_rev (w : List Step) : rev (rev w) = w := by
  unfold rev
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun s _ => by simp

theorem rev_append (w w' : List Step) : rev (w ++ w') = rev w' ++ rev w := by simp [rev]

/-- Action of an axis permutation on the labels. -/
def permIdx (R : ℕ) (π : Equiv.Perm (Fin 4)) : Idx R ≃ Idx R :=
  Equiv.prodCongr (Equiv.arrowCongr π (Equiv.refl _)) (Equiv.mulLeft π)

theorem wd_perm (π : Equiv.Perm (Fin 4)) (i : Idx R) (μ : Fin 4) :
    (wd i μ).map (fun s => (π s.1, s.2)) = wd (permIdx R π i) (π μ) := by
  have hp : (pre i).map (fun s => (π s.1, s.2)) = pre (permIdx R π i) := by
    unfold pre
    rw [List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    simp [leg, permIdx]
  unfold wd
  rw [List.map_append, List.map_append, rev_map _ (fun s => rfl), hp, List.map_replicate]

/-- **Covariance under lattice isomorphisms** that map block points to block points. -/
theorem avg_iso {N' : Fin 4 → ℕ} [∀ μ, NeZero (N' μ)] (φ : QTorus (fine R N) ≃ QTorus (fine R N'))
    (φ' : QTorus N ≃ QTorus N') (π : Equiv.Perm (Fin 4))
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) (π μ))
    (hb : ∀ y, φ (bs R y) = bs R (φ' y)) (U : GaugeConfig UGroup.su2 (QTorus (fine R N')))
    (ℓ : Link (QTorus N)) :
    avg R (fun m => U (linkMap φ π m)) ℓ = avg R U (linkMap φ' π ℓ) := by
  unfold avg
  congr 1
  refine Fintype.sum_equiv (permIdx R π) _ _ fun i => ?_
  rw [tr_iso φ π hφ, hb, wd_perm]
  rfl

/-- Action of the reflection of axis `μ` on the labels. -/
def reflIdx (R : ℕ) (μ : Fin 4) : Idx R ≃ Idx R where
  toFun i := (fun ν => if ν = μ then (i.1 ν).rev else i.1 ν, i.2)
  invFun i := (fun ν => if ν = μ then (i.1 ν).rev else i.1 ν, i.2)
  left_inv i := by ext ν <;> by_cases h : ν = μ <;> simp [h]
  right_inv i := by ext ν <;> by_cases h : ν = μ <;> simp [h]

theorem flp_rev (μ : Fin 4) (s : Step) : flp μ (s.1, !s.2) = ((flp μ s).1, !(flp μ s).2) := by
  unfold flp; by_cases h : s.1 = μ <;> simp [h]

theorem pre_refl (μ : Fin 4) (i : Idx R) : (pre i).map (flp μ) = pre (reflIdx R μ i) := by
  unfold pre
  rw [List.map_flatten, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ => ?_
  by_cases h : i.2 k = μ
  · have hv : ((i.1 μ).rev : ℕ) = 2 * (R / 2) - (i.1 μ : ℕ) := by rw [Fin.val_rev]; omega
    have hlt := (i.1 μ).2
    simp only [Function.comp_apply, leg, reflIdx, Equiv.coe_fn_mk, h, if_true, hv, List.map_append,
      List.map_replicate, flp, Bool.not_true, Bool.not_false]
    rcases le_total (i.1 μ : ℕ) (R / 2) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, show 2 * (R / 2) - (i.1 μ : ℕ) - R / 2 = R / 2 - i.1 μ by omega,
        show R / 2 - (2 * (R / 2) - (i.1 μ : ℕ)) = 0 by omega]
      simp
    · rw [Nat.sub_eq_zero_of_le hle, show 2 * (R / 2) - (i.1 μ : ℕ) - R / 2 = 0 by omega,
        show R / 2 - (2 * (R / 2) - (i.1 μ : ℕ)) = i.1 μ - R / 2 by omega]
      simp
  · simp [leg, reflIdx, h, flp]

theorem wd_refl_ne (μ : Fin 4) (i : Idx R) {ν : Fin 4} (h : ν ≠ μ) :
    (wd i ν).map (flp μ) = wd (reflIdx R μ i) ν := by
  unfold wd
  rw [List.map_append, List.map_append, rev_map _ (flp_rev μ), pre_refl, List.map_replicate]
  simp [flp, h]

theorem wd_refl_self (μ : Fin 4) (i : Idx R) :
    (wd i μ).map (flp μ) = rev (wd (reflIdx R μ i) μ) := by
  unfold wd
  rw [List.map_append, List.map_append, rev_map _ (flp_rev μ), pre_refl, List.map_replicate,
    rev_append, rev_append, rev_rev, ← List.append_assoc]
  simp [flp, rev]

theorem bs_rF (μ : Fin 4) (y : QTorus N) : rF μ 0 (bs R y) = bs R (rF μ 0 y) := by
  funext ν
  by_cases h : ν = μ
  · subst h
    have e : ((((-y ν : ZMod (N ν)).val + (y ν).val : ℕ)) : ZMod (N ν)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff _ _).1 e
    have e2 : ((R * (-y ν : ZMod (N ν)).val + R * (y ν).val : ℕ) : ZMod (fine R N ν)) = 0 := by
      rw [← mul_add, hc, ← mul_assoc]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (Dvd.intro _ rfl)
    rw [Nat.cast_add] at e2
    simp only [rF, bs, Function.update_self, mul_zero, sub_zero, zero_sub]
    exact (eq_neg_of_add_eq_zero_left e2).symm
  · simp [rF, bs, h]

/-- **Covariance under reflections**, links orthogonal to the reflected axis. -/
theorem avg_refl_ne (μ : Fin 4) (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (y : QTorus N)
    {ν : Fin 4} (h : ν ≠ μ) : avg R (Th μ 0 U) ⟨y, ν⟩ = avg R U ⟨rF μ 0 y, ν⟩ := by
  unfold avg
  congr 1
  refine Fintype.sum_equiv (reflIdx R μ) _ _ fun i => ?_
  rw [tr_refl, wd_refl_ne μ i h, bs_rF]

/-- **Covariance under reflections**, links along the reflected axis. -/
theorem avg_refl_self (μ : Fin 4) (U : GaugeConfig UGroup.su2 (QTorus (fine R N))) (y : QTorus N) :
    avg R (Th μ 0 U) ⟨y, μ⟩ = star (avg R U ⟨rT μ 0 y, μ⟩) := by
  unfold avg
  rw [Quaternion.star_smul, star_sum]
  congr 1
  refine Fintype.sum_equiv (reflIdx R μ) _ _ fun i => ?_
  rw [tr_refl, wd_refl_self, bs_rF, ← shift_rT_self, ← en_wd (reflIdx R μ i), tr_inv, qt_inv]

end YangMills.TrackBI
