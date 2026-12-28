import YangMills.TrackWC.Local

/-!
# Track WC, part 6: completing the square

`flx h` is an explicit link function, zero on the tree and the special links, whose exterior derivative is the
constant field of flux `[h μ, h ν]` minus the field concentrated at the corners (`dY_flx`). Shifting by it
separates the quadratic form exactly (`Qd_shift`):
`Qd h (z + flx h) = Q0 z + Wh h`, `Wh h = Σ_{μ<ν} V / (N_μ N_ν)² |[h μ, h ν]|²`.
The weights `V / (N_μ N_ν)²` depend on the shape of the box only (`Wh_double`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The commutator of two imaginary quaternions. -/
def cv (a b : V3) : V3 :=
  ![2 * (a 1 * b 2 - a 2 * b 1), 2 * (a 2 * b 0 - a 0 * b 2), 2 * (a 0 * b 1 - a 1 * b 0)]

theorem im_cv (a b : V3) : im (cv a b) = cq (im a) (im b) := by
  unfold cq cv
  ext <;> simp [im_apply] <;> ring

/-- Flux per plaquette. -/
def ph (N : Fin 4 → ℕ) (μ ν : Fin 4) : ℝ := ((N μ : ℝ) * N ν)⁻¹

/-- The flux link function. -/
def flx (h : Fin 4 → V3) (ℓ : Link (QTorus N)) : V3 :=
  (∑ μ, if μ < ℓ.dir then (ph N μ ℓ.dir * (ℓ.site μ).val) • cv (h μ) (h ℓ.dir) else 0) -
    if Wrap ℓ then ∑ ν, if ℓ.dir < ν then
      (ph N ℓ.dir ν * (N ℓ.dir * (ℓ.site ν).val)) • cv (h ℓ.dir) (h ν) else 0
    else 0

theorem val_add_one {n : ℕ} [NeZero n] (a : ZMod n) :
    ((a + 1).val : ℝ) = a.val + 1 - if a = -1 then (n : ℝ) else 0 := by
  split_ifs with h
  · subst h
    have h1 : (-1 : ZMod n).val + 1 = n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      rw [ZMod.val_neg_one]
    have h2 : (((-1 : ZMod n).val : ℕ) : ℝ) + 1 = n := by exact_mod_cast h1
    rw [neg_add_cancel, ZMod.val_zero, h2]; simp
  · have hlt := ZMod.val_lt a
    have h1 : a.val + 1 < n := by
      by_contra hc
      have : a.val + 1 = n := by omega
      have h2 := congrArg (Nat.cast : ℕ → ZMod n) this
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one] at h2
      exact h (eq_neg_of_add_eq_zero_left h2)
    have h2 : a + 1 = ((a.val + 1 : ℕ) : ZMod n) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp
    rw [h2, ZMod.val_natCast_of_lt h1]; push_cast; ring

/-- **The flux of `flx`.** -/
theorem dY_flx (h : Fin 4 → V3) (p : Plaquette (QTorus N)) :
    dY (flx h) p = (ph N p.dir1 p.dir2 - if Corner p then 1 else 0) • cv (h p.dir1) (h p.dir2) := by
  obtain ⟨x, α, β, hαβ⟩ := p
  have hN : ∀ μ, (N μ : ℝ) ≠ 0 := fun μ => Nat.cast_ne_zero.2 (NeZero.ne _)
  have e1 : flx h (⟨x, α⟩ : Link (QTorus N)) - flx h ⟨qshift x β, α⟩ =
      if x α = -1 then (ph N α β * (N α * (((x β + 1).val : ℝ) - (x β).val))) • cv (h α) (h β) else 0 := by
    have hw : Wrap (⟨qshift x β, α⟩ : Link (QTorus N)) ↔ x α = -1 := by
      show qshift x β α = -1 ↔ _; rw [qshift_ne _ hαβ.ne]
    have hw' : Wrap (⟨x, α⟩ : Link (QTorus N)) ↔ x α = -1 := Iff.rfl
    have h1 : ∀ μ, (if μ < α then (ph N μ α * (qshift x β μ).val) • cv (h μ) (h α) else (0 : V3)) =
        if μ < α then (ph N μ α * (x μ).val) • cv (h μ) (h α) else 0 := fun μ => by
      split_ifs with hμ
      · rw [qshift_ne _ (hμ.trans hαβ).ne]
      · rfl
    unfold flx
    simp only [hw, hw', h1]
    split_ifs with hx
    · rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_eq_single β]
      · simp only [if_pos hαβ, qshift_same]; module
      · intro ν _ hν
        split_ifs
        · rw [qshift_ne _ hν, sub_self]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp
  have e2 : flx h (⟨qshift x α, β⟩ : Link (QTorus N)) - flx h ⟨x, β⟩ =
      (ph N α β * (((x α + 1).val : ℝ) - (x α).val)) • cv (h α) (h β) := by
    have hw : Wrap (⟨qshift x α, β⟩ : Link (QTorus N)) ↔ x β = -1 := by
      show qshift x α β = -1 ↔ _; rw [qshift_ne _ hαβ.ne']
    have hw' : Wrap (⟨x, β⟩ : Link (QTorus N)) ↔ x β = -1 := Iff.rfl
    have h1 : ∀ ν, (if β < ν then (ph N β ν * (N β * (qshift x α ν).val)) • cv (h β) (h ν) else (0 : V3)) =
        if β < ν then (ph N β ν * (N β * (x ν).val)) • cv (h β) (h ν) else 0 := fun ν => by
      split_ifs with hν
      · rw [qshift_ne _ (hαβ.trans hν).ne']
      · rfl
    unfold flx
    simp only [hw, hw', h1]
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single α]
    · simp only [if_pos hαβ, qshift_same]; module
    · intro ν _ hν
      split_ifs
      · rw [qshift_ne _ hν, sub_self]
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  have e : dY (flx h) (⟨x, α, β, hαβ⟩ : Plaquette (QTorus N)) =
      (flx h (⟨x, α⟩ : Link (QTorus N)) - flx h ⟨qshift x β, α⟩) +
        (flx h (⟨qshift x α, β⟩ : Link (QTorus N)) - flx h ⟨x, β⟩) := by
    unfold dY la lb lc ld; dsimp only; abel
  rw [e, e1, e2, val_add_one, val_add_one]
  have hc : Corner (⟨x, α, β, hαβ⟩ : Plaquette (QTorus N)) ↔ x α = -1 ∧ x β = -1 := Iff.rfl
  have hph : ph N α β * (N α * N β) = 1 := inv_mul_cancel₀ (mul_ne_zero (hN _) (hN _))
  simp only [hc]
  by_cases ha : x α = -1
  · by_cases hb : x β = -1
    · simp only [ha, hb, if_true, and_self, ← add_smul]
      congr 1; linear_combination -hph
    · simp only [ha, hb, if_true, if_false, and_false, ← add_smul]
      congr 1; ring
  · simp only [ha, if_false, false_and, zero_add]
    congr 1; ring

theorem flx_eq_cfg (h : Fin 4 → V3) : (flx h : Link (QTorus N) → V3) = cfg 0 0 fun ℓ => flx h ℓ.1 := by
  have z : ∀ ℓ : Link (QTorus N), (∀ μ, μ < ℓ.dir → ℓ.site μ = 0) →
      (Wrap ℓ → ∀ ν, ℓ.dir < ν → ℓ.site ν = 0) → flx h ℓ = 0 := fun ℓ h1 h2 => by
    unfold flx
    rw [Finset.sum_eq_zero fun μ _ => by split_ifs with hμ; · simp [h1 μ hμ]
                                         · rfl]
    split_ifs with hw
    · rw [Finset.sum_eq_zero fun μ _ => by split_ifs with hμ; · simp [h2 hw μ hμ]
                                           · rfl]; simp
    · simp
  funext ℓ
  by_cases ht : Tree ℓ
  · rw [cfg_tree _ _ _ ht]; exact z ℓ ht.1 fun hw => absurd hw ht.not_wrap
  · by_cases hs : Spec ℓ
    · rw [cfg_spec _ _ _ hs]; exact z ℓ (fun μ hμ => hs.1 μ hμ.ne) fun _ ν hν => hs.1 ν hν.ne'
    · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩]

theorem cfg_add (y z : Off N → V3) : cfg 0 0 (y + z) = cfg 0 0 y + cfg 0 0 z := by
  funext ℓ
  simp only [Pi.add_apply]
  unfold cfg
  split_ifs <;> simp

theorem dY_add (Y Z : Link (QTorus N) → V3) (p : Plaquette (QTorus N)) :
    dY (Y + Z) p = dY Y p + dY Z p := by simp only [dY, Pi.add_apply]; abel

/-- The Gaussian form of the link variables. -/
def Q0 (z : Off N → V3) : ℝ := ∑ p, nsq (dY (cfg 0 0 z) p)

variable (N) in
/-- The commutator form of the constant modes. -/
def Wh (h : Fin 4 → V3) : ℝ :=
  ∑ p : Plaquette (QTorus N), ph N p.dir1 p.dir2 ^ 2 * nsq (cv (h p.dir1) (h p.dir2))

/-- Plaquettes as pairs. -/
def plEquiv (N : Fin 4 → ℕ) :
    Plaquette (QTorus N) ≃ {q : Fin 4 × Fin 4 // q.1 < q.2} × QTorus N where
  toFun p := (⟨(p.dir1, p.dir2), p.h_lt⟩, p.site)
  invFun q := ⟨q.2, q.1.1.1, q.1.1.2, q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_plaq {M : Type*} [AddCommMonoid M] (f : Plaquette (QTorus N) → M) :
    ∑ p, f p = ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2}, ∑ x, f ⟨x, q.1.1, q.1.2, q.2⟩ := by
  rw [← (plEquiv N).symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- Translation as a bijection. -/
def shE (μ : Fin 4) : QTorus N ≃ QTorus N where
  toFun x := qshift x μ
  invFun x := back x μ
  left_inv x := by funext ν; simp [qshift, back]
  right_inv x := qshift_back x μ

theorem sum_shift {M : Type*} [AddCommMonoid M] (f : QTorus N → M) (μ : Fin 4) :
    ∑ x, f (qshift x μ) = ∑ x, f x := (shE μ).sum_comp f

theorem sum_dY_zero (Y : Link (QTorus N) → V3) {μ ν : Fin 4} (h : μ < ν) :
    ∑ x : QTorus N, dY Y ⟨x, μ, ν, h⟩ = 0 := by
  unfold dY la lb lc ld
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_shift (fun x => Y ⟨x, ν⟩), sum_shift (fun x => Y ⟨x, μ⟩)]
  abel

/-- **Exact separation of the constant modes.** -/
theorem Qd_shift (h : Fin 4 → V3) (z : Off N → V3) :
    Qd h (z + fun ℓ => flx h ℓ.1) = Q0 z + Wh N h := by
  have e : ∀ p : Plaquette (QTorus N), ‖Lp h (z + fun ℓ => flx h ℓ.1) p‖ ^ 2 =
      nsq (dY (cfg 0 0 z) p) + ph N p.dir1 p.dir2 ^ 2 * nsq (cv (h p.dir1) (h p.dir2)) +
        2 * ph N p.dir1 p.dir2 * ∑ i, dY (cfg 0 0 z) p i * cv (h p.dir1) (h p.dir2) i := fun p => by
    have h1 : Lp h (z + fun ℓ => flx h ℓ.1) p =
        im (dY (cfg 0 0 z) p + ph N p.dir1 p.dir2 • cv (h p.dir1) (h p.dir2)) := by
      rw [Lp, cfg_add, ← flx_eq_cfg, dY_add, dY_flx, map_add, map_add, add_assoc]
      congr 1
      split_ifs
      · rw [← im_cv, ← map_add]; congr 1; module
      · simp
    rw [h1, norm_im_sq]
    unfold nsq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  unfold Qd
  simp only [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hz : ∑ p : Plaquette (QTorus N), 2 * ph N p.dir1 p.dir2 *
      ∑ i, dY (cfg 0 0 z) p i * cv (h p.dir1) (h p.dir2) i = 0 := by
    rw [sum_plaq]
    refine Finset.sum_eq_zero fun q _ => ?_
    dsimp only
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    rw [← Finset.sum_mul]
    have := congrFun (sum_dY_zero (cfg 0 0 z) q.2) i
    rw [Finset.sum_apply] at this
    rw [this]; simp
  rw [hz, add_zero]; rfl

/-- `Wh` in terms of planes. -/
theorem Wh_eq (h : Fin 4 → V3) : Wh N h = ∑ q : {q : Fin 4 × Fin 4 // q.1 < q.2},
    ((∏ μ, (N μ : ℝ)) * ph N q.1.1 q.1.2 ^ 2) * nsq (cv (h q.1.1) (h q.1.2)) := by
  unfold Wh
  rw [sum_plaq]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast; ring

/-- **The constant-mode form depends on the shape only.** -/
theorem Wh_double (h : Fin 4 → V3) {b : ℕ} [NeZero b] : Wh (fun μ => b * N μ) h = Wh N h := by
  rw [Wh_eq, Wh_eq]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  have hb : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  have hN : ∀ μ, (N μ : ℝ) ≠ 0 := fun μ => Nat.cast_ne_zero.2 (NeZero.ne _)
  have h1 := hN q.1.1
  have h2 := hN q.1.2
  unfold ph
  push_cast
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp

theorem continuous_cv : Continuous fun p : V3 × V3 => cv p.1 p.2 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [cv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem continuous_Wh : Continuous (Wh N) := by
  unfold Wh
  refine continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_nsq.comp ?_)
  exact continuous_cv.comp (f := fun h : Fin 4 → V3 => (h p.dir1, h p.dir2))
    ((continuous_apply _).prodMk (continuous_apply _))

end YangMills.TrackWC
