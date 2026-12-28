import YangMills.TrackBI.Chess
import YangMills.TrackE.SpectralLower

/-!
# Track BI, part 6: an upper bound for the partition function by successive integration

If every link `ℓ` of a set `A` has a plaquette `p ℓ` through it, and the links of `A` can be ordered so
that `p ℓ` contains no later link, then `Z(β) ≤ J(β) ^ |A|`, `J` the single-link integral (`peel`).
On a torus with sides `≥ 2` there is such a set with `|A| = 3V - 3V/(N₀N₁)` (`partition_le_peel`).
The exponent `3V` is the right one to leading order, so no factor `log β` per site is lost.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMillsMassGap.G5C YangMills.TrackE

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- `ℓ` is one of the four links of `p`. -/
def InP (ℓ : Link (QTorus N)) (p : Plaquette (QTorus N)) : Prop :=
  ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
    ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩

variable (G) in
/-- As a function of the link `ℓ`, the plaquette term of `p` is that of a single translated link. -/
def Free (ℓ : Link (QTorus N)) (p : Plaquette (QTorus N)) : Prop :=
  ∀ V : GaugeConfig G (QTorus N), ∃ a b : G.carrier, ∀ U : GaugeConfig G (QTorus N),
    (∀ ℓ', ℓ' ≠ ℓ → U ℓ' = V ℓ') → plaqTerm U p = 1 - reTrG G (a * U ℓ * b) / d

/-- Integral of one free plaquette term over its link. -/
theorem integral_free {ℓ : Link (QTorus N)} {p : Plaquette (QTorus N)} (hf : Free G ℓ p) (β : ℝ)
    (s : Link (QTorus N) → Fin 3) (hs : ∀ ℓ', s ℓ' = 0 ↔ ℓ' ≠ ℓ)
    (V : {ℓ' // s ℓ' = 0} → G.carrier) :
    ∫ U, Real.exp (-β * plaqTerm (ow s V U) p) ∂haarConfigG G (Site := QTorus N) =
      singleLink G β := by
  obtain ⟨a, b, hab⟩ := hf (ow s V 1)
  have hl : ∀ U : GaugeConfig G (QTorus N), ow s V U ℓ = U ℓ := fun U =>
    ow_off s V U fun h => (hs ℓ).1 h rfl
  have e : ∀ U : GaugeConfig G (QTorus N), plaqTerm (ow s V U) p =
      1 - reTrG G (a * U ℓ * b) / d := fun U => by
    rw [hab (ow s V U) fun ℓ' h => by
      rw [ow_plane s _ _ ((hs ℓ').2 h), ow_plane s _ _ ((hs ℓ').2 h)], hl]
  simp only [e]
  have hmp := measurePreserving_eval (fun _ : Link (QTorus N) => haarG G) ℓ
  rw [← singleLink_translate β a b, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable]
  · rfl
  · exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      ((continuous_reTr.comp ((continuous_const.mul continuous_id).mul
        continuous_const)).div_const _)))).aestronglyMeasurable

/-- Integrate out the non-plane variables of one factor. -/
theorem integral_factor {ι X : Type*} [Fintype ι] [Group X] [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (s : ι → Fin 3) {F H : (ι → X) → ℝ} (cF : Continuous F)
    (cH : Continuous H) {J : ℝ} (hF : ∀ V U, F (ow s V U) = F (ow s V 1))
    (hH : ∀ V, ∫ U, H (ow s V U) ∂(Measure.pi fun _ : ι => ν) = J) :
    ∫ U, F U * H U ∂(Measure.pi fun _ : ι => ν) = (∫ U, F U ∂(Measure.pi fun _ : ι => ν)) * J := by
  rw [integral_ow ν s (F := fun U => F U * H U) (cF.mul cH), integral_ow ν s cF, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  simp only [hF]
  rw [integral_const_mul, hH]
  simp

/-- **Successive integration.** -/
theorem peel {β : ℝ} (p : Link (QTorus N) → Plaquette (QTorus N)) (rk : Link (QTorus N) → ℕ) :
    ∀ (n : ℕ) (A : Finset (Link (QTorus N))), A.card = n → (∀ ℓ ∈ A, Free G ℓ (p ℓ)) →
      (∀ ℓ ∈ A, ∀ ℓ' ∈ A, ℓ ≠ ℓ' → InP ℓ (p ℓ') → rk ℓ < rk ℓ') →
      ∫ U, Real.exp (-β * ∑ ℓ ∈ A, plaqTerm U (p ℓ)) ∂haarConfigG G (Site := QTorus N) ≤
        singleLink G β ^ n := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA _ _
    rw [Finset.card_eq_zero.1 hA]
    simp
  | succ n ih =>
    intro A hA hf hr
    obtain ⟨ℓ, hℓ, hmax⟩ := A.exists_max_image rk (Finset.card_pos.1 (by omega))
    set B := A.erase ℓ with hB
    have hBc : B.card = n := by rw [hB, Finset.card_erase_of_mem hℓ, hA]; rfl
    have hBA : ∀ ℓ' ∈ B, ℓ' ∈ A := fun ℓ' h => Finset.mem_of_mem_erase h
    have hnot : ∀ ℓ' ∈ B, ¬ InP ℓ (p ℓ') := fun ℓ' h hin => by
      have := hr ℓ hℓ ℓ' (hBA _ h) (Finset.ne_of_mem_erase h).symm hin
      exact absurd (hmax ℓ' (hBA _ h)) (by omega)
    obtain ⟨s, hs⟩ : ∃ s : Link (QTorus N) → Fin 3, ∀ ℓ', s ℓ' = 0 ↔ ℓ' ≠ ℓ :=
      ⟨fun ℓ' => if ℓ' = ℓ then 1 else 0, fun ℓ' => by by_cases h : ℓ' = ℓ <;> simp [h]⟩
    let F : GaugeConfig G (QTorus N) → ℝ := fun U => Real.exp (-β * ∑ ℓ ∈ B, plaqTerm U (p ℓ))
    let H : GaugeConfig G (QTorus N) → ℝ := fun U => Real.exp (-β * plaqTerm U (p ℓ))
    have cF : Continuous F := Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun ℓ _ => continuous_plaqTerm (p ℓ)))
    have cH : Continuous H := Real.continuous_exp.comp
      (continuous_const.mul (continuous_plaqTerm (p ℓ)))
    have e1 : ∀ U : GaugeConfig G (QTorus N),
        Real.exp (-β * ∑ ℓ ∈ A, plaqTerm U (p ℓ)) = F U * H U := fun U => by
      simp only [F, H]
      rw [← Real.exp_add, ← mul_add, hB, Finset.sum_erase_add _ _ hℓ]
    have e2 : ∀ (V : {ℓ' // s ℓ' = 0} → G.carrier) (U U' : GaugeConfig G (QTorus N)),
        F (ow s V U) = F (ow s V U') := fun V U U' => by
      suffices hh : ∑ ℓ ∈ B, plaqTerm (ow s V U) (p ℓ) = ∑ ℓ ∈ B, plaqTerm (ow s V U') (p ℓ) by
        simp only [F, hh]
      refine Finset.sum_congr rfl fun ℓ' h => plaqTerm_congr _ fun m hm => ?_
      have : m ≠ ℓ := by rintro rfl; exact hnot ℓ' h hm
      rw [ow_plane s _ _ ((hs m).2 this), ow_plane s _ _ ((hs m).2 this)]
    have hH : ∀ V, ∫ U, H (ow s V U) ∂(Measure.pi fun _ : Link (QTorus N) => haarG G) =
        singleLink G β := fun V => integral_free (hf ℓ hℓ) β s hs V
    have key := integral_factor (haarG G) s cF cH (fun V U => e2 V U 1) hH
    simp only [e1]
    refine (le_of_eq key).trans ?_
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right (ih B hBc (fun ℓ' h => hf ℓ' (hBA _ h))
      fun a ha b hb => hr a (hBA _ ha) b (hBA _ hb)) singleLink_pos.le

theorem shift_ne (x : QTorus N) {μ : Fin 4} (hN : 2 ≤ N μ) : Lattice4D.shift x μ ≠ x := fun h => by
  have h1 := congrFun h μ
  rw [shift_qtorus] at h1
  simp only [qshift, if_true] at h1
  haveI : Fact (1 < N μ) := ⟨by omega⟩
  exact one_ne_zero (add_eq_left.1 h1)

/-- The second link of a plaquette is free. -/
theorem free_two (x : QTorus N) {a b : Fin 4} (hab : a < b) (hN : ∀ μ, 2 ≤ N μ) :
    Free G ⟨Lattice4D.shift x a, b⟩ (⟨x, a, b, hab⟩ : Plaquette (QTorus N)) := by
  intro V
  refine ⟨V ⟨x, a⟩, (V ⟨Lattice4D.shift x b, a⟩)⁻¹ * (V ⟨x, b⟩)⁻¹, fun U hU => ?_⟩
  have h1 := hU ⟨x, a⟩ fun h => hab.ne (congrArg Link.dir h)
  have h3 := hU ⟨Lattice4D.shift x b, a⟩ fun h => hab.ne (congrArg Link.dir h)
  have h4 := hU ⟨x, b⟩ fun h => shift_ne x (hN a) (congrArg Link.site h).symm
  unfold plaqTerm plaquetteHolonomy reTrG
  simp only [h1, h3, h4, mul_assoc]

/-- The third link of a plaquette is free. -/
theorem free_three (x : QTorus N) {a b : Fin 4} (hab : a < b) (hN : ∀ μ, 2 ≤ N μ) :
    Free G ⟨Lattice4D.shift x b, a⟩ (⟨x, a, b, hab⟩ : Plaquette (QTorus N)) := by
  intro V
  refine ⟨V ⟨x, b⟩, (V ⟨x, a⟩ * V ⟨Lattice4D.shift x a, b⟩)⁻¹, fun U hU => ?_⟩
  have h1 := hU ⟨x, a⟩ fun h => shift_ne x (hN b) (congrArg Link.site h).symm
  have h2 := hU ⟨Lattice4D.shift x a, b⟩ fun h => hab.ne' (congrArg Link.dir h)
  have h4 := hU ⟨x, b⟩ fun h => hab.ne' (congrArg Link.dir h)
  unfold plaqTerm plaquetteHolonomy
  simp only [h1, h2, h4]
  have e : V ⟨x, b⟩ * U ⟨Lattice4D.shift x b, a⟩ * (V ⟨x, a⟩ * V ⟨Lattice4D.shift x a, b⟩)⁻¹ =
      (V ⟨x, a⟩ * V ⟨Lattice4D.shift x a, b⟩ * (U ⟨Lattice4D.shift x b, a⟩)⁻¹ *
        (V ⟨x, b⟩)⁻¹)⁻¹ := by group
  rw [e, reTrG, re_trace_inv]

/-! ## The peeling set on a torus -/

/-- Backward shift. -/
def bk (x : QTorus N) (μ : Fin 4) : QTorus N := fun ν => x ν - if ν = μ then 1 else 0

theorem shift_bk (x : QTorus N) (μ : Fin 4) : Lattice4D.shift (bk x μ) μ = x := by
  funext ν; simp [bk, shift_qtorus, qshift]

theorem bk_val (x : QTorus N) {μ : Fin 4} (h : x μ ≠ 0) : ((bk x μ) μ).val + 1 = (x μ).val := by
  have h0 : (x μ).val ≠ 0 := fun h' => h ((ZMod.val_eq_zero _).1 h')
  have hlt := ZMod.val_lt (x μ)
  have : (bk x μ) μ = (((x μ).val - 1 : ℕ) : ZMod (N μ)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; simp [bk]
  rw [this, ZMod.val_natCast_of_lt (by omega)]; omega

theorem bk_ne (x : QTorus N) {μ ν : Fin 4} (h : ν ≠ μ) : (bk x μ) ν = x ν := by simp [bk, h]

theorem shift_other (x : QTorus N) {μ ν : Fin 4} (h : ν ≠ μ) : (Lattice4D.shift x μ) ν = x ν := by
  simp [shift_qtorus, qshift, h]

/-- The three classes of peeled links. -/
def K1 (ℓ : Link (QTorus N)) : Prop := ℓ.dir ≠ 0 ∧ ℓ.site 0 ≠ 0
def K2 (ℓ : Link (QTorus N)) : Prop := ℓ.dir = 0 ∧ ℓ.site 0 = -1 ∧ ℓ.site 1 ≠ 0
def K3 (ℓ : Link (QTorus N)) : Prop := ℓ.dir ≠ 0 ∧ ℓ.dir ≠ 1 ∧ ℓ.site 0 = 0 ∧ ℓ.site 1 ≠ 0

instance (ℓ : Link (QTorus N)) : Decidable (K1 ℓ) := by unfold K1; infer_instance
instance (ℓ : Link (QTorus N)) : Decidable (K2 ℓ) := by unfold K2; infer_instance
instance (ℓ : Link (QTorus N)) : Decidable (K3 ℓ) := by unfold K3; infer_instance

/-- The plaquette used for a link. -/
def pk (ℓ : Link (QTorus N)) : Plaquette (QTorus N) :=
  if h : K1 ℓ then ⟨bk ℓ.site 0, 0, ℓ.dir, Fin.pos_iff_ne_zero.2 h.1⟩
  else if K2 ℓ then ⟨bk ℓ.site 1, 0, 1, by decide⟩
  else if h : K3 ℓ then ⟨bk ℓ.site 1, 1, ℓ.dir, by
    have h1 := h.1; have h2 := h.2.1
    revert h1 h2; generalize ℓ.dir = μ; revert μ; decide⟩
  else ⟨ℓ.site, 0, 1, by decide⟩

/-- The order of integration. -/
def rkk (N : Fin 4 → ℕ) (ℓ : Link (QTorus N)) : ℕ :=
  if K1 ℓ then N 1 + (ℓ.site 0).val else if K2 ℓ then N 1 + N 0 + (ℓ.site 1).val
  else (ℓ.site 1).val

theorem one_lt_dir : ∀ μ : Fin 4, μ ≠ 0 → μ ≠ 1 → 1 < μ := by decide

theorem neg_one_ne {μ : Fin 4} (hN : 2 ≤ N μ) : (-1 : ZMod (N μ)) ≠ 0 := by
  haveI : Fact (1 < N μ) := ⟨by omega⟩
  exact neg_ne_zero.2 one_ne_zero

theorem peel_free (hN : ∀ μ, 2 ≤ N μ) {ℓ : Link (QTorus N)} (h : K1 ℓ ∨ K2 ℓ ∨ K3 ℓ) :
    Free G ℓ (pk ℓ) := by
  obtain ⟨x, μ⟩ := ℓ
  by_cases h1 : K1 (⟨x, μ⟩ : Link (QTorus N))
  · have := free_two (G := G) (bk x 0) (Fin.pos_iff_ne_zero.2 h1.1) hN
    rw [shift_bk] at this
    unfold pk; rw [dif_pos h1]; exact this
  by_cases h2 : K2 (⟨x, μ⟩ : Link (QTorus N))
  · have hd : μ = 0 := h2.1
    subst hd
    have := free_three (G := G) (bk x 1) (show (0 : Fin 4) < 1 by decide) hN
    rw [shift_bk] at this
    unfold pk; rw [dif_neg h1, if_pos h2]; exact this
  · have h3 : K3 (⟨x, μ⟩ : Link (QTorus N)) := by tauto
    have hd : (1 : Fin 4) < μ := one_lt_dir μ h3.1 h3.2.1
    have := free_two (G := G) (bk x 1) hd hN
    rw [shift_bk] at this
    unfold pk; rw [dif_neg h1, if_neg h2, dif_pos h3]; exact this

theorem peel_order (hN : ∀ μ, 2 ≤ N μ) {ℓ ℓ' : Link (QTorus N)} (h : K1 ℓ ∨ K2 ℓ ∨ K3 ℓ)
    (h' : K1 ℓ' ∨ K2 ℓ' ∨ K3 ℓ') (hne : ℓ ≠ ℓ') (hin : InP ℓ (pk ℓ')) : rkk N ℓ < rkk N ℓ' := by
  obtain ⟨x, μ⟩ := ℓ'
  have v0 := ZMod.val_lt (ℓ.site 0)
  have v1 := ZMod.val_lt (ℓ.site 1)
  have hm := neg_one_ne (N := N) (μ := 0) (hN 0)
  have last : ∀ z : ZMod (N 0), z.val + 1 < N 0 → z ≠ -1 := by
    intro z hz e
    have : ((z.val + 1 : ℕ) : ZMod (N 0)) = 0 := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, e]; simp
    have := congrArg ZMod.val this
    rw [ZMod.val_natCast_of_lt hz, ZMod.val_zero] at this
    omega
  by_cases h1 : K1 (⟨x, μ⟩ : Link (QTorus N))
  · obtain ⟨hd, hx⟩ := h1
    dsimp only at hd hx
    have hv := bk_val x hx
    have hxl := ZMod.val_lt (x 0)
    have hl := last ((bk x 0) 0) (by omega)
    have hk : pk (⟨x, μ⟩ : Link (QTorus N)) = ⟨bk x 0, 0, μ, Fin.pos_iff_ne_zero.2 hd⟩ := by
      unfold pk; rw [dif_pos ⟨hd, hx⟩]
    have hr : rkk N (⟨x, μ⟩ : Link (QTorus N)) = N 1 + (x 0).val := by
      unfold rkk; rw [if_pos ⟨hd, hx⟩]
    rw [hk] at hin
    rw [hr]
    rcases hin with rfl | rfl | rfl | rfl
    · exfalso; rcases h with h | h | h
      · exact h.1 rfl
      · exact hl h.2.1
      · exact h.1 rfl
    · exact absurd (by rw [shift_bk]) hne
    · exfalso; rcases h with h | h | h
      · exact h.1 rfl
      · refine hl ?_
        have := h.2.1
        dsimp only at this
        rwa [shift_other _ hd.symm] at this
      · exact h.1 rfl
    · unfold rkk
      split_ifs with a b
      · dsimp only; omega
      · exact absurd b.1 hd
      · dsimp only at v1 ⊢; omega
  by_cases h2 : K2 (⟨x, μ⟩ : Link (QTorus N))
  · obtain ⟨hd, hx, hy⟩ := h2
    dsimp only at hd hx hy
    subst hd
    have hv := bk_val x hy
    have hk : pk (⟨x, 0⟩ : Link (QTorus N)) = ⟨bk x 1, 0, 1, by decide⟩ := by
      unfold pk; rw [dif_neg h1, if_pos ⟨rfl, hx, hy⟩]
    have hr : rkk N (⟨x, 0⟩ : Link (QTorus N)) = N 1 + N 0 + (x 1).val := by
      unfold rkk; rw [if_neg h1, if_pos ⟨rfl, hx, hy⟩]
    rw [hk] at hin
    rw [hr]
    rcases hin with rfl | rfl | rfl | rfl
    · unfold rkk
      split_ifs with a b
      · dsimp only at v0 ⊢; omega
      · dsimp only; omega
      · dsimp only at v1 ⊢; omega
    · unfold rkk
      split_ifs with a b
      · dsimp only at v0 ⊢; omega
      · exact absurd (show (1 : Fin 4) = 0 from b.1) (by decide)
      · dsimp only at v1 ⊢; omega
    · exact absurd (by rw [shift_bk]) hne
    · unfold rkk
      split_ifs with a b
      · dsimp only at v0 ⊢; omega
      · exact absurd (show (1 : Fin 4) = 0 from b.1) (by decide)
      · dsimp only at v1 ⊢; omega
  · have h3 : K3 (⟨x, μ⟩ : Link (QTorus N)) := by tauto
    have h3' := h3
    obtain ⟨hd, hd1, hx, hy⟩ := h3
    dsimp only at hd hd1 hx hy
    have hv := bk_val x hy
    have hlt : (1 : Fin 4) < μ := one_lt_dir μ hd hd1
    have hk : pk (⟨x, μ⟩ : Link (QTorus N)) = ⟨bk x 1, 1, μ, hlt⟩ := by
      unfold pk; rw [dif_neg h1, if_neg h2, dif_pos h3']
    have hr : rkk N (⟨x, μ⟩ : Link (QTorus N)) = (x 1).val := by
      unfold rkk; rw [if_neg h1, if_neg h2]
    have b0 : (bk x 1) 0 = 0 := by rw [bk_ne x (by decide), hx]
    rw [hk] at hin
    rw [hr]
    rcases hin with rfl | rfl | rfl | rfl
    · exfalso; rcases h with h | h | h
      · exact h.2 b0
      · exact absurd (show (1 : Fin 4) = 0 from h.1) (by decide)
      · exact h.2.1 rfl
    · exact absurd (by rw [shift_bk]) hne
    · exfalso; rcases h with h | h | h
      · refine h.2 ?_
        dsimp only
        rw [shift_other _ hd.symm, b0]
      · exact absurd (show (1 : Fin 4) = 0 from h.1) (by decide)
      · exact h.2.1 rfl
    · unfold rkk
      split_ifs with a b
      · exact absurd b0 a.2
      · exact absurd b.1 hd
      · dsimp only; omega

variable (N) in
/-- The set of peeled links. -/
def pkSet : Finset (Link (QTorus N)) := Finset.univ.filter fun ℓ => K1 ℓ ∨ K2 ℓ ∨ K3 ℓ

/-- **Upper bound by peeling.** -/
theorem partition_le_pkSet (hN : ∀ μ, 2 ≤ N μ) {β : ℝ} (hβ : 0 ≤ β) :
    partitionG G (Site := QTorus N) β ≤ singleLink G β ^ (pkSet N).card := by
  classical
  have hmem : ∀ ℓ, ℓ ∈ pkSet N ↔ K1 ℓ ∨ K2 ℓ ∨ K3 ℓ := fun ℓ => by simp [pkSet]
  refine le_trans ?_ (peel (G := G) (β := β) pk (rkk N) _ (pkSet N) rfl
    (fun ℓ h => peel_free hN ((hmem ℓ).1 h))
    fun ℓ h ℓ' h' hne hin => peel_order hN ((hmem ℓ).1 h) ((hmem ℓ').1 h') hne hin)
  have hc : Continuous fun U : GaugeConfig G (QTorus N) =>
      Real.exp (-β * ∑ ℓ ∈ pkSet N, plaqTerm U (pk ℓ)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun ℓ _ => continuous_plaqTerm (pk ℓ)))
  refine integral_mono (integrable_boltz hβ) (intC hc) fun U => Real.exp_le_exp.2 ?_
  have hinj : Set.InjOn (pk (N := N)) (pkSet N) := by
    intro a ha b hb hab
    by_contra hne
    have own : ∀ ℓ : Link (QTorus N), (K1 ℓ ∨ K2 ℓ ∨ K3 ℓ) → InP ℓ (pk ℓ) := by
      rintro ⟨x, μ⟩ h
      by_cases h1 : K1 (⟨x, μ⟩ : Link (QTorus N))
      · unfold pk; rw [dif_pos h1]; right; left; dsimp only; rw [shift_bk]
      by_cases h2 : K2 (⟨x, μ⟩ : Link (QTorus N))
      · have hd : μ = 0 := h2.1
        unfold pk; rw [dif_neg h1, if_pos h2]; right; right; left; dsimp only; rw [shift_bk, hd]
      · have h3 : K3 (⟨x, μ⟩ : Link (QTorus N)) := by tauto
        unfold pk; rw [dif_neg h1, if_neg h2, dif_pos h3]; right; left; dsimp only; rw [shift_bk]
    have ha' := (hmem a).1 ha
    have hb' := (hmem b).1 hb
    have h1 := peel_order hN ha' hb' hne (hab ▸ own a ha')
    have h2 := peel_order hN hb' ha' (Ne.symm hne) (hab ▸ own b hb')
    omega
  have h1 : ∑ ℓ ∈ pkSet N, plaqTerm U (pk ℓ) ≤ ∑ p, plaqTerm U p := by
    rw [← Finset.sum_image (f := fun p => plaqTerm U p) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun p _ _ => plaqTerm_nonneg U p
  unfold wilsonAction
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ]

end YangMills.TrackBI
