import YangMills.TrackBI.Peel
import YangMills.TrackE.LowerZ

/-!
# Track BI, part 7: tree gauge, and two-sided bounds for `log Z` with matching powers of `β`

`D` is the set of links `(x, 0)` with `x₀ ≠ -1` and `(x, 1)` with `x₀ = 0`, `x₁ ≠ -1`: a forest.
`partition_tree`: these links may be set to `1` in the integral defining `Z`, exactly.
With `W = N₂ N₃`, `V = N₀ N₁ W` and `m(r)` the Haar measure of a ball of radius `r`:
`e^{-48 β V r² / d} m(r)^{3V + W} ≤ Z(β) ≤ J(β)^{3V - 3W}`   (`partition_lower_tree`, `partition_upper`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackE

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The links fixed by the tree gauge. -/
def Tr (ℓ : Link (QTorus N)) : Prop :=
  (ℓ.dir = 0 ∧ ℓ.site 0 ≠ -1) ∨ (ℓ.dir = 1 ∧ ℓ.site 0 = 0 ∧ ℓ.site 1 ≠ -1)

instance (ℓ : Link (QTorus N)) : Decidable (Tr ℓ) := by unfold Tr; infer_instance

/-- `0` on the tree, `1` off it. -/
def sT (ℓ : Link (QTorus N)) : Fin 3 := if Tr ℓ then 0 else 1

theorem sT_zero {ℓ : Link (QTorus N)} : sT ℓ = 0 ↔ Tr ℓ := by
  unfold sT; split_ifs with h <;> simp [h]

/-- Product of the first `n` links on the line through `x` in direction `μ`. -/
def ln (U : GaugeConfig G (QTorus N)) (μ : Fin 4) (x : QTorus N) (n : ℕ) : G.carrier :=
  ((List.range n).map fun k : ℕ => U ⟨Function.update x μ (k : ZMod (N μ)), μ⟩).prod

/-- The gauge transformation of the tree gauge. -/
def gT (U : GaugeConfig G (QTorus N)) : GaugeTransformation G (QTorus N) := fun x =>
  ln U 1 (Function.update x 0 0) (x 1).val * ln U 0 x (x 0).val

theorem ln_succ (U : GaugeConfig G (QTorus N)) (μ : Fin 4) (x : QTorus N) :
    ln U μ x ((x μ).val + 1) = ln U μ x (x μ).val * U ⟨x, μ⟩ := by
  unfold ln
  rw [List.range_succ, List.map_append, List.prod_append]
  simp

theorem val_succ {μ : Fin 4} {z : ZMod (N μ)} (hz : z ≠ -1) : (z + 1).val = z.val + 1 := by
  have hlt := ZMod.val_lt z
  have h : z.val + 1 < N μ := by
    by_contra hc
    have : z.val + 1 = N μ := by omega
    have h2 := congrArg (Nat.cast : ℕ → ZMod (N μ)) this
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, Nat.cast_one] at h2
    exact hz (eq_neg_of_add_eq_zero_left h2)
  have : z + 1 = ((z.val + 1 : ℕ) : ZMod (N μ)) := by rw [Nat.cast_add, ZMod.natCast_zmod_val]; simp
  rw [this, ZMod.val_natCast_of_lt h]

theorem gT_tree (U : GaugeConfig G (QTorus N)) {ℓ : Link (QTorus N)} (h : Tr ℓ) :
    gT U ℓ.site * U ℓ * (gT U (Lattice4D.shift ℓ.site ℓ.dir))⁻¹ = 1 := by
  obtain ⟨x, μ⟩ := ℓ
  rcases h with ⟨hd, h0⟩ | ⟨hd, h0, h1⟩
  · dsimp only at hd h0
    subst hd
    have e1 : (Lattice4D.shift x 0) 1 = x 1 := shift_other x (by decide)
    have e0 : (Lattice4D.shift x 0) 0 = x 0 + 1 := by simp [shift_qtorus, qshift]
    have eu : ∀ c, Function.update (Lattice4D.shift x 0) 0 c = Function.update x 0 c := fun c => by
      funext ν
      by_cases hν : ν = 0
      · subst hν; simp
      · simp [hν, shift_other x hν]
    have el : ∀ n, ln U 0 (Lattice4D.shift x 0) n = ln U 0 x n := fun n => by
      unfold ln; simp only [eu]
    have : gT U (Lattice4D.shift x 0) = gT U x * U ⟨x, 0⟩ := by
      unfold gT
      rw [eu, e1, e0, val_succ h0, el, ln_succ, mul_assoc]
    simp only [this]
    group
  · dsimp only at hd h0 h1
    subst hd
    have e0 : (Lattice4D.shift x 1) 0 = 0 := by rw [shift_other x (by decide), h0]
    have e1 : (Lattice4D.shift x 1) 1 = x 1 + 1 := by simp [shift_qtorus, qshift]
    have ex : Function.update x 0 0 = x := by rw [← h0]; exact Function.update_eq_self _ _
    have ex' : Function.update (Lattice4D.shift x 1) 0 0 = Lattice4D.shift x 1 := by
      have := Function.update_eq_self 0 (Lattice4D.shift x 1)
      rwa [e0] at this
    have eu : ∀ c, Function.update (Lattice4D.shift x 1) 1 c = Function.update x 1 c := fun c => by
      funext ν
      by_cases hν : ν = 1
      · subst hν; simp
      · simp [hν, shift_other x hν]
    have el : ∀ n, ln U 1 (Lattice4D.shift x 1) n = ln U 1 x n := fun n => by
      unfold ln; simp only [eu]
    have z : ∀ y : QTorus N, ln U 0 y 0 = 1 := fun y => rfl
    have : gT U (Lattice4D.shift x 1) = gT U x * U ⟨x, 1⟩ := by
      unfold gT
      rw [ex, ex', e0, e1, h0, val_succ h1, el, ln_succ, ZMod.val_zero, z, z, mul_one, mul_one]
    simp only [this]
    group

/-- **Tree gauge.** The links of the forest can be set to `1`. -/
theorem partition_tree (β : ℝ) : partitionG G (Site := QTorus N) β =
    ∫ U, boltz β (ow sT 1 U) ∂haarConfigG G (Site := QTorus N) := by
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => boltz β (ow sT 1 U) :=
    (continuous_boltz β).comp ((continuous_ow sT).comp (Continuous.prodMk_right 1))
  refine (integral_ow (haarG G) sT (continuous_boltz β)).trans ?_
  have key : ∀ V : {ℓ : Link (QTorus N) // sT ℓ = 0} → G.carrier,
      ∫ U, boltz β (ow sT V U) ∂(Measure.pi fun _ : Link (QTorus N) => haarG G) =
        ∫ U, boltz β (ow sT 1 U) ∂haarConfigG G (Site := QTorus N) := fun V => by
    set g := gT (ow sT V 1) with hg
    have e : ∀ U : GaugeConfig G (QTorus N),
        boltz β (ow sT V U) = boltz β (ow sT 1 (gaugeAction g U)) := fun U => by
      rw [← boltz_gauge β g (ow sT V U)]
      congr 1
      funext ℓ
      by_cases h : sT ℓ = 0
      · rw [ow_plane sT _ _ h]
        have := gT_tree (ow sT V 1) (sT_zero.1 h)
        rw [ow_plane sT _ _ h] at this
        unfold gaugeAction
        rw [ow_plane sT _ _ h]
        exact this
      · rw [ow_off sT _ _ h]
        unfold gaugeAction
        rw [ow_off sT _ _ h]
    simp only [e]
    exact integral_gaugeAction g (fun U => boltz β (ow sT 1 U)) hc.aestronglyMeasurable
  simp only [key]
  simp

/-! ## Counting -/

theorem card_two (A : Finset (ZMod (N 0))) (B : Finset (ZMod (N 1))) :
    (Finset.univ.filter fun x : QTorus N => x 0 ∈ A ∧ x 1 ∈ B).card =
      A.card * B.card * (N 2 * N 3) := by
  classical
  let F : (μ : Fin 4) → Finset (ZMod (N μ)) :=
    Function.update (Function.update (fun _ => Finset.univ) 0 A) 1 B
  have e : (Finset.univ.filter fun x : QTorus N => x 0 ∈ A ∧ x 1 ∈ B) = Fintype.piFinset F := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h0, h1⟩ μ
      by_cases e1 : μ = 1
      · subst e1; simpa [F] using h1
      by_cases e0 : μ = 0
      · subst e0; simpa [F] using h0
      · simp [F, e1, e0]
    · intro h
      exact ⟨by simpa [F] using h 0, by simpa [F] using h 1⟩
  rw [e, Fintype.card_piFinset, Fin.prod_univ_four]
  simp [F, ZMod.card, mul_assoc]

theorem card_site : Fintype.card (QTorus N) = N 0 * N 1 * (N 2 * N 3) := by
  rw [Fintype.card_pi, Fin.prod_univ_four]; simp only [ZMod.card]; ring

theorem card_links (P : Link (QTorus N) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ μ, (Finset.univ.filter fun x : QTorus N => P ⟨x, μ⟩).card := by
  simp only [Finset.card_filter]
  rw [← (linkEquiv (QTorus N)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem card_compl (P : QTorus N → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => ¬P x).card + (Finset.univ.filter P).card =
      N 0 * N 1 * (N 2 * N 3) := by
  rw [← card_site, add_comm, Finset.card_filter_add_card_filter_not]; rfl

theorem card_ne {n : ℕ} [NeZero n] (a : ZMod n) :
    (Finset.univ.filter fun z : ZMod n => z ≠ a).card + 1 = n := by
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have := Nat.pos_of_ne_zero (NeZero.ne n)
  omega

theorem card_pkSet : (pkSet N).card + 3 * (N 2 * N 3) = 3 * Fintype.card (QTorus N) := by
  classical
  unfold pkSet
  rw [card_links, Fin.sum_univ_four, card_site]
  have n0 := card_ne (0 : ZMod (N 0))
  have n1 := card_ne (0 : ZMod (N 1))
  have h0 : (Finset.univ.filter fun x : QTorus N => K1 ⟨x, 0⟩ ∨ K2 ⟨x, 0⟩ ∨ K3 ⟨x, 0⟩).card =
      1 * (Finset.univ.filter fun z : ZMod (N 1) => z ≠ 0).card * (N 2 * N 3) := by
    rw [← Finset.card_singleton (-1 : ZMod (N 0)), ← card_two]
    congr 1; ext x; simp [K1, K2, K3]
  have h1 : (Finset.univ.filter fun x : QTorus N => K1 ⟨x, 1⟩ ∨ K2 ⟨x, 1⟩ ∨ K3 ⟨x, 1⟩).card =
      (Finset.univ.filter fun z : ZMod (N 0) => z ≠ 0).card * N 1 * (N 2 * N 3) := by
    have := card_two (N := N) (Finset.univ.filter fun z : ZMod (N 0) => z ≠ 0) Finset.univ
    rw [Finset.card_univ, ZMod.card] at this
    rw [← this]
    congr 1; ext x; simp [K1, K2, K3]
  have h23 : ∀ μ : Fin 4, μ ≠ 0 → μ ≠ 1 →
      (Finset.univ.filter fun x : QTorus N => K1 ⟨x, μ⟩ ∨ K2 ⟨x, μ⟩ ∨ K3 ⟨x, μ⟩).card +
        N 2 * N 3 = N 0 * N 1 * (N 2 * N 3) := fun μ a b => by
    rw [← card_compl (fun x : QTorus N => x 0 ∈ ({0} : Finset (ZMod (N 0))) ∧
      x 1 ∈ ({0} : Finset (ZMod (N 1)))), card_two]
    simp only [Finset.card_singleton, one_mul]
    congr 2; ext x; simp [K1, K2, K3, a, b]; tauto
  have h2 := h23 2 (by decide) (by decide)
  have h3 := h23 3 (by decide) (by decide)
  rw [h0, h1]
  set a := (Finset.univ.filter fun z : ZMod (N 0) => z ≠ 0).card
  set b := (Finset.univ.filter fun z : ZMod (N 1) => z ≠ 0).card
  set W := N 2 * N 3
  rw [← n0, ← n1] at h2 h3 ⊢
  nlinarith

theorem card_offTree : (Finset.univ.filter fun ℓ : Link (QTorus N) => ¬Tr ℓ).card =
    3 * Fintype.card (QTorus N) + N 2 * N 3 := by
  classical
  rw [card_links, Fin.sum_univ_four, card_site]
  have n0 := card_ne (-1 : ZMod (N 0))
  have n1 := card_ne (-1 : ZMod (N 1))
  have h0 : (Finset.univ.filter fun x : QTorus N => ¬Tr ⟨x, 0⟩).card = N 1 * (N 2 * N 3) := by
    have := card_two (N := N) {-1} Finset.univ
    rw [Finset.card_univ, ZMod.card, Finset.card_singleton, one_mul] at this
    rw [← this]
    congr 1; ext x; simp [Tr]
  have h1 : (Finset.univ.filter fun x : QTorus N => ¬Tr ⟨x, 1⟩).card +
      (Finset.univ.filter fun z : ZMod (N 1) => z ≠ -1).card * (N 2 * N 3) =
        N 0 * N 1 * (N 2 * N 3) := by
    rw [← card_compl (fun x : QTorus N => x 0 ∈ ({0} : Finset (ZMod (N 0))) ∧
      x 1 ∈ Finset.univ.filter fun z : ZMod (N 1) => z ≠ -1), card_two, Finset.card_singleton,
      one_mul]
    congr 2; ext x; simp [Tr]
  have h23 : ∀ μ : Fin 4, μ ≠ 0 → μ ≠ 1 →
      (Finset.univ.filter fun x : QTorus N => ¬Tr ⟨x, μ⟩).card = N 0 * N 1 * (N 2 * N 3) :=
    fun μ a b => by
      rw [← card_site, ← Finset.card_univ]
      congr 1; ext x; simp [Tr, a, b]
  rw [h0, h23 2 (by decide) (by decide), h23 3 (by decide) (by decide)]
  set b := (Finset.univ.filter fun z : ZMod (N 1) => z ≠ -1).card
  set W := N 2 * N 3
  rw [← n1] at h1 ⊢
  nlinarith

/-- **Upper bound.** -/
theorem partition_upper (hN : ∀ μ, 2 ≤ N μ) {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (partitionG G (Site := QTorus N) β) ≤
      (3 * Fintype.card (QTorus N) - 3 * (N 2 * N 3 : ℕ)) * Real.log (singleLink G β) := by
  have h := Real.log_le_log (partition_pos hβ) (partition_le_pkSet (G := G) hN hβ)
  rw [Real.log_pow] at h
  have hc : ((pkSet N).card : ℝ) = 3 * Fintype.card (QTorus N) - 3 * (N 2 * N 3 : ℕ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (card_pkSet (N := N))
    push_cast at this ⊢
    linarith
  rwa [hc] at h

/-- **Lower bound.** -/
theorem partition_lower_tree [NeZero d] {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 ≤ β) :
    Real.exp (-(β * (6 * Fintype.card (QTorus N) * ((4 * r) ^ 2 / (2 * d))))) *
      m G r ^ (3 * Fintype.card (QTorus N) + N 2 * N 3) ≤ partitionG G (Site := QTorus N) β := by
  classical
  let B : Set (GaugeConfig G (QTorus N)) :=
    Set.univ.pi fun ℓ => if Tr ℓ then Set.univ else {u | dG u 1 ≤ r}
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun ℓ => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_ball r
  have hB : (haarConfigG G (Site := QTorus N)).real B =
      m G r ^ (3 * Fintype.card (QTorus N) + N 2 * N 3) := by
    have e : ∀ ℓ : Link (QTorus N), haarG G (if Tr ℓ then Set.univ else {u | dG u 1 ≤ r}) =
        if Tr ℓ then 1 else haarG G {u | dG u 1 ≤ r} := fun ℓ => by split_ifs <;> simp
    rw [Measure.real, haarConfigG, Measure.pi_pi]
    simp only [e]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, card_offTree,
      ENNReal.toReal_pow]
    rfl
  have hc : Continuous fun U : GaugeConfig G (QTorus N) => boltz β (ow sT 1 U) :=
    (continuous_boltz β).comp ((continuous_ow sT).comp (Continuous.prodMk_right 1))
  rw [partition_tree, ← hB, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  refine (setIntegral_mono_on (integrable_const _).integrableOn (intC hc).integrableOn hBm
    fun U hU => ?_).trans (setIntegral_le_integral (intC hc)
      (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le))
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))
  have hbox : ow sT 1 U ∈ box N (fun _ => (1 : G.carrier)) r := fun ℓ => by
    by_cases h : sT ℓ = 0
    · rw [ow_plane sT _ _ h]
      show dG 1 1 ≤ r
      rw [dG_self]; exact hr
    · rw [ow_off sT _ _ h]
      have := hU ℓ trivial
      dsimp only at this
      rw [if_neg fun h' => h (sT_zero.2 h')] at this
      exact this
  refine (Finset.sum_le_sum fun p _ => plaq_near (fun _ _ => rfl) hbox p).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, card_plaquette, nsmul_eq_mul]
  push_cast; ring

end YangMills.TrackBI
