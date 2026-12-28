import YangMills.TrackSD.Lat
import YangMills.TrackSC.Compare

/-!
# Track SD (12): alternating block updates, and plaquette comparison for `β ≤ 0.45`

`iter`: alternate the block steps for the colours C and D. Each step contracts the interior weight of
the Lipschitz constants by `0.975`; what leaks to the boundary is bounded there. So the two measures
give a function the same mean up to `80 Σ w δ`.

`plaq_compare`: the tori `2L` and `L` give a plaquette the same mean up to `13440 · 1.0004^{-(R-3)}`.
The set-up of the two measures follows `TrackSC.plaq_compare_two_fifths`, and through it
`Dob.Slab.plaq_compare` (vendor, MIT, José Cláudio da Silva Junior).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

namespace YangMills.TrackSD

open TrackD TrackSC Dob Dob.Wilson Dob.Geom Dob.Slab YangMills.TrackC

section iteration

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One block step with the links in `J` updated, for the measures `μ` and `ν`. -/
def Step (B : I → Prop) (w : I → ℝ) (μ ν : Measure (I → S2)) (J : Finset I) : Prop :=
  ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → (∀ i, 0 ≤ δ i) → LipBound dq F δ →
    (∀ i, B i → δ i = 0) →
    ∃ (F' : (I → S2) → ℝ) (δ' : I → ℝ), Continuous F' ∧ LipBound dq F' δ' ∧ (∀ i, 0 ≤ δ' i) ∧
      (∀ i, B i → δ' i = 0) ∧ (∀ i ∈ J, δ' i = 0) ∧ (∀ i ∉ J, δ i ≤ δ' i) ∧
      ∑ i ∈ Finset.univ \ J, w i * δ' i ≤ ∑ i ∈ Finset.univ \ J, w i * δ i + 0.975 * ∑ i ∈ J, w i * δ i ∧
      |∫ x, F x ∂μ - ∫ x, F' x ∂μ| ≤ ∑ i ∈ J, w i * δ i ∧
      |∫ x, F x ∂ν - ∫ x, F' x ∂ν| ≤ ∑ i ∈ J, w i * δ i

theorem sum_three {J J' : Finset I} (hd : Disjoint J J') (g : I → ℝ) :
    ∑ i ∈ Finset.univ \ J, g i = ∑ i ∈ J', g i + ∑ i ∈ Finset.univ \ (J ∪ J'), g i := by
  rw [← Finset.sum_union]
  · congr 1; ext i
    have : i ∈ J' → i ∉ J := fun h h' => Finset.disjoint_left.1 hd h' h
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  · rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_sdiff, Finset.mem_union] at h2; tauto

variable {B : I → Prop} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) {M : ℝ} (hM : 0 ≤ M)
  (hwM : ∀ i, 1 ≤ M * w i) {μ ν : Measure (I → S2)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
include hw hM hwM

theorem iter (n : ℕ) : ∀ (J J' : Finset I), Disjoint J J' → Step B w μ ν J → Step B w μ ν J' →
    (∀ i ∉ J ∪ J', 1 ≤ w i) →
    ∀ (F : (I → S2) → ℝ) (δ : I → ℝ), Continuous F → (∀ i, 0 ≤ δ i) → LipBound dq F δ →
      (∀ i, B i → δ i = 0) → (∀ i ∈ J', δ i = 0) →
      |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ (80 + 2 * M * 0.975 ^ n) * ∑ i ∈ J, w i * δ i
        + 2 * ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ i := by
  induction n with
  | zero =>
    intro J J' hd _ _ hR F δ cF hδ hF _ h0
    have int : ∀ (ρ : Measure (I → S2)) [IsProbabilityMeasure ρ], Integrable F ρ := by
      intro ρ _
      obtain ⟨K, hK⟩ := (isCompact_univ.image cF).isBounded.exists_norm_le
      exact Integrable.of_bound cF.aestronglyMeasurable K
        (Filter.Eventually.of_forall fun x => hK _ ⟨x, trivial, rfl⟩)
    have osc : ∀ x y, |F x - F y| ≤ ∑ i, 2 * δ i := fun x y =>
      (lip_tele hF x y).trans (Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_left (dq_le_two (x i) (y i)) (hδ i); linarith)
    have h1 : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ ∑ i, 2 * δ i := by
      have e : ∫ x, F x ∂μ - ∫ x, F x ∂ν = ∫ x, (F x - ∫ y, F y ∂ν) ∂μ := by
        rw [integral_sub (int μ) (integrable_const _)]; simp
      rw [e, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ∑ i, 2 * δ i)
        (Filter.Eventually.of_forall fun x => ?_)).trans (by simp)
      have e2 : F x - ∫ y, F y ∂ν = ∫ y, (F x - F y) ∂ν := by
        rw [integral_sub (integrable_const _) (int ν)]; simp
      rw [e2]
      exact (norm_integral_le_of_norm_le_const (C := ∑ i, 2 * δ i)
        (Filter.Eventually.of_forall fun y => osc x y)).trans (by simp)
    refine h1.trans ?_
    rw [← Finset.sum_sdiff (Finset.subset_univ J), sum_three hd, Finset.sum_eq_zero (s := J')
      fun i hi => by rw [h0 i hi, mul_zero], zero_add, ← Finset.mul_sum, ← Finset.mul_sum]
    have a1 : ∑ i ∈ J, δ i ≤ M * ∑ i ∈ J, w i * δ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have := mul_le_mul_of_nonneg_right (hwM i) (hδ i); linarith
    have a2 : ∑ i ∈ Finset.univ \ (J ∪ J'), δ i ≤ ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ i :=
      Finset.sum_le_sum fun i hi => by
        have := mul_le_mul_of_nonneg_right (hR i (Finset.mem_sdiff.1 hi).2) (hδ i); linarith
    have a3 : 0 ≤ ∑ i ∈ J, w i * δ i := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hδ i)
    rw [pow_zero]; linarith
  | succ n ih =>
    intro J J' hd hJ hJ' hR F δ cF hδ hF hB h0
    obtain ⟨F', δ', cF', hF', hδ', hB', z, mono, hs, e1, e2⟩ := hJ F δ cF hδ hF hB
    have h1 := ih J' J hd.symm hJ' hJ (by rwa [Finset.union_comm]) F' δ' cF' hδ' hF' hB' z
    rw [Finset.union_comm J' J] at h1
    rw [sum_three hd, sum_three hd, Finset.sum_eq_zero (s := J') (f := fun i => w i * δ i)
      fun i hi => by rw [h0 i hi, mul_zero], zero_add] at hs
    have a2 : ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ i ≤ ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ' i :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mono i fun h =>
        (Finset.mem_sdiff.1 hi).2 (Finset.mem_union_left _ h)) (hw i)
    set a := ∑ i ∈ J, w i * δ i
    set r := ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ i
    set a' := ∑ i ∈ J', w i * δ' i
    set r' := ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ' i
    have t : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ 2 * a + |∫ x, F' x ∂μ - ∫ x, F' x ∂ν| := by
      rw [abs_le] at e1 e2
      rcases abs_cases (∫ x, F x ∂μ - ∫ x, F x ∂ν) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
        rcases abs_cases (∫ x, F' x ∂μ - ∫ x, F' x ∂ν) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;>
        linarith [e1.1, e1.2, e2.1, e2.2]
    have hp : 0 ≤ 2 * M * (0.975 : ℝ) ^ n := by positivity
    have a4 : a' ≤ 0.975 * a := by linarith
    have a5 := mul_le_mul_of_nonneg_left a4 hp
    rw [pow_succ]
    linarith

/-- **The two measures agree up to `80 Σ w δ`.** -/
theorem iter_total {J J' : Finset I} (hd : Disjoint J J') (hJ : Step B w μ ν J)
    (hJ' : Step B w μ ν J') (hR : ∀ i ∉ J ∪ J', 1 ≤ w i) {F : (I → S2) → ℝ} {δ : I → ℝ}
    (cF : Continuous F) (hδ : ∀ i, 0 ≤ δ i) (hF : LipBound dq F δ) (hB : ∀ i, B i → δ i = 0) :
    |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ 80 * ∑ i, w i * δ i := by
  obtain ⟨F', δ', cF', hF', hδ', hB', z, mono, hs, e1, e2⟩ := hJ F δ cF hδ hF hB
  have h1 := fun n => iter hw hM hwM n J' J hd.symm hJ' hJ (by rwa [Finset.union_comm]) F' δ' cF'
    hδ' hF' hB' z
  rw [Finset.union_comm J' J] at h1
  rw [sum_three hd] at hs
  have tot := Finset.sum_sdiff (Finset.subset_univ J) (f := fun i => w i * δ i)
  set a := ∑ i ∈ J, w i * δ i with ha
  set a' := ∑ i ∈ J', w i * δ' i
  set r' := ∑ i ∈ Finset.univ \ (J ∪ J'), w i * δ' i with hr'
  have hr0 : 0 ≤ r' := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hδ' i)
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hδ i)
  have lim : |∫ x, F' x ∂μ - ∫ x, F' x ∂ν| ≤ 80 * a' + 2 * r' := by
    have ht : Filter.Tendsto (fun n : ℕ => (80 + 2 * M * (0.975 : ℝ) ^ n) * a' + 2 * r') Filter.atTop
        (nhds ((80 + 2 * M * 0) * a' + 2 * r')) :=
      ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).const_add
        _).mul_const _).add_const _
    have := ge_of_tendsto' ht h1
    linarith
  have t : |∫ x, F x ∂μ - ∫ x, F x ∂ν| ≤ 2 * a + |∫ x, F' x ∂μ - ∫ x, F' x ∂ν| := by
    rw [abs_le] at e1 e2
    rcases abs_cases (∫ x, F x ∂μ - ∫ x, F x ∂ν) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      rcases abs_cases (∫ x, F' x ∂μ - ∫ x, F' x ∂ν) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;>
      linarith [e1.1, e1.2, e2.1, e2.2]
  linarith

end iteration

/-- Coordinates of the box separate sites. -/
theorem sep_boxC {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (x₀ : RTorus T S) (R : ℕ) :
    Sep (boxC x₀ R) := by
  intro x y h
  have h0 := h 0
  have hk := fun k : Fin 3 => h k.succ
  change (x.1 - x₀.1 + (R : ZMod T)).val = (y.1 - x₀.1 + (R : ZMod T)).val at h0
  change ∀ k, (x.2 k - x₀.2 k + (R : ZMod (S k))).val = (y.2 k - x₀.2 k + (R : ZMod (S k))).val at hk
  refine Prod.ext ?_ (funext fun k => ?_)
  · have := ZMod.val_injective T h0
    simpa using this
  · have := ZMod.val_injective (S k) (hk k)
    simpa using this

section

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

/-- `TrackSC.g1_lip` for `β ≤ 0.45`; same proof, constant `7`. -/
theorem g1_lip7 {β : ℝ} {p₀ : Plaquette (RTorus T S)} (h0 : NW C p₀)
    (h1 : ∀ p ∈ Pl (bl C p₀), NW C p) (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20) {j : Link (RTorus T S)}
    (hF : ¬ C.Frozen j) (hB' : ¬ IsB C j) (x : Cfg) (t : S2) :
    |g1 C β p₀ (update x j t) - g1 C β p₀ x|
      ≤ (if ∃ p ∈ Pl (bl C p₀), j ∈ plaqSupp p then 7 else 0) * dq t (x j) := by
  obtain ⟨hb, hB, -⟩ := bl_spec C h0
  have hjb : j ≠ bl C p₀ := fun e => hB' (e ▸ hB)
  have hd := dq_nonneg t (x j)
  have cq := continuous_qt
  have a1 := fld_sub hβ h1 hjb hF x t
  have a2 := st_fz_sub h0 hb hjb hF x t
  set b := bl C p₀
  set a := TrackSC.fld C β b x
  set a' := TrackSC.fld C β b (update x j t)
  set e := st p₀ b (fz C x)
  set e' := st p₀ b (fz C (update x j t))
  have hmem : p₀ ∈ Pl b := mem_Pl.2 hb
  have he : ‖e‖ = 1 := norm_st_fz h0 hb x
  have hL : Lip1 fun s => 1 - ⟪e, qt s⟫_ℝ := by
    intro s s'
    have := lip1_inner he s' s
    rw [sub_sub_sub_cancel_left]
    rwa [show dq s' s = dq s s' from norm_sub_rev _ _] at this
  have b1 := vN_sens_crude hL a a'
  have hpos : 0 < vN a' fun _ => 1 := ze_pos a'
  have b2 : |pm (fun _ => 1) a' (fun s => 1 - ⟪e', qt s⟫_ℝ) - pm (fun _ => 1) a' (fun s => 1 - ⟪e, qt s⟫_ℝ)|
      ≤ ‖e' - e‖ := by
    unfold pm
    rw [← sub_div, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have e1 : vN a' (fun s => (1 - ⟪e', qt s⟫_ℝ) * 1) - vN a' (fun s => (1 - ⟪e, qt s⟫_ℝ) * 1)
        = vN a' fun s => ⟪e - e', qt s⟫_ℝ := by
      have h := vN_add (a := a') (f := fun s => ⟪e - e', qt s⟫_ℝ)
        (g := fun s => (1 - ⟪e, qt s⟫_ℝ) * 1) (by fun_prop) (by fun_prop)
      rw [sub_eq_iff_eq_add, ← h]
      congr 1; funext s; rw [inner_sub_left]; ring
    rw [e1]
    have h2 := vN_abs_le (a := a') (f := fun s => ⟪e - e', qt s⟫_ℝ) (g := fun _ => ‖e' - e‖)
      (by fun_prop) continuous_const fun s => by
        refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [norm_qt, mul_one, norm_sub_rev]
    rwa [vN_const] at h2
  have key : |g1 C β p₀ (update x j t) - g1 C β p₀ x| ≤ ‖e' - e‖ + 2 * ‖a' - a‖ := by
    refine (abs_sub_le _ (pm (fun _ => 1) a' (fun s => 1 - ⟪e, qt s⟫_ℝ)) _).trans ?_
    exact add_le_add b2 b1
  refine key.trans ?_
  by_cases h : ∃ p ∈ Pl b, j ∈ plaqSupp p
  · rw [if_pos h] at a1 ⊢
    have a3 : ‖e' - e‖ ≤ dq t (x j) := a2.trans (by split_ifs <;> simp [hd])
    nlinarith
  · rw [if_neg h] at a1 ⊢
    rw [if_neg fun h' => h ⟨p₀, hmem, h'⟩] at a2
    linarith

variable {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ)
include hsz

theorem inside_nb {i : Link (RTorus T S)} (hi : Inside2 C R i) {p : Plaquette (RTorus T S)}
    (hp : p ∈ Pl i) : NW C p ∧ ∀ l ∈ plaqSupp p, Inside C R l := by
  have h1 : Inside C R i := fun μ => by have := hi μ; omega
  refine ⟨nw_of_inside hsz h1 hp, fun l hl μ => ?_⟩
  have h3 := inside_neighbor C hsz h1 (mem_Pl.1 hp) hl μ
  have := hi μ; omega

/-- Depths of links two plaquettes apart. -/
theorem depth_le {i b l : Link (RTorus T S)} (hi : Inside2 C R i) {p p' : Plaquette (RTorus T S)}
    (h1 : i ∈ plaqSupp p) (h2 : b ∈ plaqSupp p) (h3 : b ∈ plaqSupp p') (h4 : l ∈ plaqSupp p') :
    depth C R i.site ≤ depth C R l.site + 2 := by
  have hb := (inside_nb hsz hi (mem_Pl.2 h1)).2 b h2
  have hI : Inside C R i := fun μ => by have := hi μ; omega
  obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun μ : Fin 4 => dep R (C.c μ l.site))
  have k1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
  have k2 := inside_neighbor C hsz hI h1 h2 μ
  have k4 := inside_neighbor C hsz hb h3 h4 μ
  have k3 : dep R (C.c μ i.site) ≤ dep R (C.c μ l.site) + 2 := by unfold dep; omega
  unfold depth; rw [hμ]; exact k1.trans k3

end

open Classical in
/-- Updated links of colour `f`. -/
noncomputable def JK {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (C : Coord (RTorus T S))
    (f : (Fin 4 → Bool) → Fin 4) (R : ℕ) : Finset (Link (RTorus T S)) :=
  Finset.univ.filter fun i => IsK C f i ∧ Inside2 C R i

open Classical in
/-- The weights. -/
noncomputable def wK {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (C : Coord (RTorus T S))
    (R : ℕ) (i : Link (RTorus T S)) : ℝ :=
  if IsK C patC i ∨ IsK C patD i then (1.0004 : ℝ)⁻¹ ^ (depth C R i.site - 1) else 1

theorem step_K {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {C : Coord (RTorus T S)}
    (hC : Sep C) {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20)
    {f h : (Fin 4 → Bool) → Fin 4} (hp : Pal f h)
    (hfh : ∀ i, (IsK C f i ∨ IsK C h i) → (IsK C patC i ∨ IsK C patD i))
    (μ ν : Measure (GaugeConfig UGroup.su2 (RTorus T S))) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (hμ : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus T S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂μ = ∫ x, F x ∂μ)
    (hν : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus T S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂ν = ∫ x, F x ∂ν) :
    Step (IsK C patB) (wK C R) μ ν (JK C f R) := by
  classical
  intro F δ cF hδ hF hB
  have hJ : ∀ i ∈ JK C f R, IsK C f i ∧ Inside2 C R i := fun i hi => (Finset.mem_filter.1 hi).2
  have hs0 : (0 : ℝ) < (1.0004 : ℝ)⁻¹ := by norm_num
  have hs1 : (1.0004 : ℝ)⁻¹ ≤ 1 := by norm_num
  have hw : ∀ i, 0 ≤ wK C R i := fun i => by unfold wK; split_ifs <;> positivity
  have hin : ∀ i, (i ∈ JK C f R ∨ ∃ i' ∈ JK C f R, ∃ p ∈ Pl i', i = lk C patB p) →
      Inside C R i ∧ ¬ C.Frozen i := by
    rintro i (hi | ⟨i', hi', p, hp', rfl⟩)
    · obtain ⟨h1, h2⟩ := hJ i hi
      exact ⟨fun μ => by have := h2 μ; omega, nf_of_K hp.Af h1⟩
    · obtain ⟨hn, h3⟩ := inside_nb hsz (hJ i' hi').2 hp'
      have hb := lk_spec C good_B hn
      exact ⟨h3 _ hb.1, nf_of_K ne_AB hb.2.1⟩
  have pw1 : ∀ i l, (IsK C patC i ∨ IsK C patD i) → (IsK C patC l ∨ IsK C patD l) →
      depth C R i.site ≤ depth C R l.site + 2 → wK C R l ≤ 1.001 * wK C R i := by
    intro i l h1 h2 hd
    unfold wK
    rw [if_pos h1, if_pos h2]
    calc (1.0004 : ℝ)⁻¹ ^ (depth C R l.site - 1)
        = 1.0004 ^ 2 * (1.0004 : ℝ)⁻¹ ^ (depth C R l.site - 1 + 2) := by rw [pow_add]; field_simp
      _ ≤ 1.0004 ^ 2 * (1.0004 : ℝ)⁻¹ ^ (depth C R i.site - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0.le hs1 (by omega)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨F', δ', a1, a2, a3, a4, a5, a6, a7, a8⟩ := block_step (J := JK C f R) hp hC hβ hβ1
    (fun i hi => (hJ i hi).1) (fun i hi p hp' => (inside_nb hsz (hJ i hi).2 hp').1)
    (fun i hi p hp' p' hp'' => by
      obtain ⟨hn, h3⟩ := inside_nb hsz (hJ i hi).2 hp'
      exact nw_of_inside hsz (h3 _ (lk_spec C good_B hn).1) hp'')
    hw
    (fun p p' hn hn' hJ' e => by
      have c' := lk_spec C hp.gf hn'
      have b' := lk_spec C good_B hn'
      have b := lk_spec C good_B hn
      have c := lk_spec C hp.gf hn
      have d := lk_spec C hp.gh hn
      have hbp : lk C patB p' ∈ plaqSupp p := e ▸ b.1
      exact ⟨pw1 _ _ (hfh _ (Or.inl c'.2.1)) (hfh _ (Or.inl c.2.1))
          (depth_le hsz (hJ _ hJ').2 c'.1 b'.1 hbp c.1),
        pw1 _ _ (hfh _ (Or.inl c'.2.1)) (hfh _ (Or.inr d.2.1))
          (depth_le hsz (hJ _ hJ').2 c'.1 b'.1 hbp d.1)⟩)
    (fun i hi hiJ => by
      have hI : ¬ Inside2 C R i := fun h => hiJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, h⟩)
      unfold Inside2 at hI
      push Not at hI
      obtain ⟨μ, hμ⟩ := hI
      have h0 : dep R (C.c μ i.site) ≤ 1 := by
        unfold dep
        by_cases h1 : 2 ≤ C.c μ i.site
        · have := hμ h1; omega
        · omega
      have : depth C R i.site - 1 = 0 := by
        have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
        unfold depth; omega
      unfold wK; rw [this, pow_zero]; split_ifs <;> exact le_rfl)
    cF hδ hF hB
  exact ⟨F', δ', a1, a2, a3, a4, a5, a6, a7,
    a8 μ fun i hi F cF => hμ i (hin i hi).1 (hin i hi).2 F cF,
    a8 ν fun i hi F cF => hν i (hin i hi).1 (hin i hi).2 F cF⟩

/-- The averaged plaquette has the mean of the plaquette. -/
theorem int_g1' {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {C : Coord (RTorus T S)} {R : ℕ} (hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ) {β : ℝ}
    (ρ : Measure (GaugeConfig UGroup.su2 (RTorus T S))) [IsProbabilityMeasure ρ]
    (hρ : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus T S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂ρ = ∫ U, g U ∂ρ)
    {p₀ : Plaquette (RTorus T S)} (h0 : NW C p₀) (hb : Inside C R (bl C p₀)) :
    ∫ x, g1 C β p₀ x ∂(ρ.map (C.gfix (G := UGroup.su2))) = ∫ U, plaqTerm U p₀ ∂ρ := by
  have h1 : ∀ p ∈ Pl (bl C p₀), NW C p := fun p hp => nw_of_inside hsz hb hp
  have c0 : Continuous fun U : GaugeConfig UGroup.su2 (RTorus T S) => plaqTerm (C.freeze U) p₀ :=
    (continuous_plaqTerm p₀).comp C.continuous_freeze
  have hF : ¬ C.Frozen (bl C p₀) := fun h => not_isB_of_frozen C h (bl_spec C h0).2.1
  simp only [← Kop_g0 (β := β) h0 h1]
  rw [C.fix_invariant β hF ρ (hρ _ hb) c0,
    integral_map C.continuous_gfix.measurable.aemeasurable c0.aestronglyMeasurable]
  congr 1; funext U
  rw [C.freeze_gfix, C.plaqTerm_gfix]

set_option maxHeartbeats 1000000 in
/-- **Comparison of the two tori for `β ≤ 0.45`.** -/
theorem plaq_compare {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 9 / 20)
    {R : ℕ} (hR : 3 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
      - ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β)|
      ≤ 13440 * (1.0004 : ℝ)⁻¹ ^ (R - 3) := by
  classical
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus (2 * L) S) hβ
  haveI := isProbabilityMeasure_ymMeasure (G := UGroup.su2) (Site := RTorus L S) hβ
  have hL1 : 1 < L := by omega
  have hS1 : ∀ k, 1 < S k := fun k => by have := hS k; omega
  have hs0 : (0 : ℝ) < (1.0004 : ℝ)⁻¹ := by norm_num
  have hs1 : (1.0004 : ℝ)⁻¹ ≤ 1 := by norm_num
  let C : Coord (RTorus (2 * L) S) := boxC p₀.site R
  have hsep : Sep C := sep_boxC p₀.site R
  have hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ := by
    intro μ
    induction μ using Fin.cases with
    | zero => show 2 * R + 1 ≤ 2 * L; omega
    | succ k => exact hS k
  have hc0 : ∀ μ, C.c μ p₀.site = R := fun μ =>
    boxC_center p₀.site (by omega) (fun k => by have := hS k; omega) μ
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, ∀ μ, C.c μ ℓ.site = R ∨ C.c μ ℓ.site = R + 1 := by
    intro ℓ hℓ μ
    have h1 := hc0 μ
    have h2 := hsz μ
    rcases coord_of_mem C hℓ μ with h | h | h <;> omega
  have hkk : ∀ ℓ : Link (RTorus (2 * L) S), kk p₀.site.1 R ℓ = C.c 0 ℓ.site := fun ℓ => rfl
  have hN0 : NW C p₀ := fun μ => by have := hc0 μ; have := hsz μ; omega
  have hbI : Inside C R (bl C p₀) := fun μ => by
    have := hk0 _ (bl_spec C hN0).1 μ; omega
  have hN1 : ∀ p ∈ Pl (bl C p₀), NW C p := fun p hp => nw_of_inside hsz hbI hp
  let δ : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if (∃ p ∈ Pl (bl C p₀), ℓ ∈ plaqSupp p) ∧ ¬ (C.Frozen ℓ ∨ IsB C ℓ) then 7 else 0
  let ν₀ := (ymMeasureG UGroup.su2 (Site := RTorus L S) β).map (slabMap (G := UGroup.su2) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hgm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)),
      AEMeasurable (C.gfix (G := UGroup.su2)) ρ := fun ρ => C.continuous_gfix.measurable.aemeasurable
  let μ₂ := (ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β).map (C.gfix (G := UGroup.su2))
  let ν := ν₀.map (C.gfix (G := UGroup.su2))
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hgm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hgm _)
  have hμ1 : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β)
        = ∫ U, g U ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) :=
    fun j _ g hg => ym_invariant j hg
  have hν1 : ∀ j, Inside C R j → ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ U, Kop (haarG UGroup.su2) (wilsonK β j) j g U ∂ν₀ = ∫ U, g U ∂ν₀ :=
    fun j hj g hg => slab_invariant hβ hRL hL1 hS1 _ (by rw [hkk]; exact (hj 0).1)
        (by rw [hkk]; exact (hj 0).2) hg
  have iμ : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂μ₂ = ∫ x, F x ∂μ₂ :=
    fun i hi hF F cF => C.fix_invariant β hF _ (hμ1 i hi) cF
  have iν : ∀ i, Inside C R i → ¬ C.Frozen i → ∀ F : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ,
      Continuous F → ∫ x, Kop sig (C.fixK β i) i F x ∂ν = ∫ x, F x ∂ν :=
    fun i hi hF F cF => C.fix_invariant β hF _ (hν1 i hi) cF
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : LipBound dq (g1 C β p₀) δ := by
    intro x j t
    by_cases hF : C.Frozen j ∨ IsB C j
    · rw [g1_blind hN0 hN1 hF, sub_self, abs_zero]
      exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
    · refine (g1_lip7 hN0 hN1 hβ hβ1 (fun h => hF (Or.inl h)) (fun h => hF (Or.inr h)) x t).trans
        (le_of_eq ?_)
      simp only [δ, hF, not_false_iff, and_true]
  have hw : ∀ i, 0 < wK C R i := fun i => by unfold wK; split_ifs <;> positivity
  have hdep : ∀ i : Link (RTorus (2 * L) S), depth C R i.site ≤ R := by
    intro i
    have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ 0)
    refine this.trans ?_
    unfold dep; omega
  have hd : Disjoint (JK C patC R) (JK C patD R) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.1 h1).2.1.ne C ne_CD (Finset.mem_filter.1 h2).2.1 rfl
  have key := iter_total (B := IsK C patB) (w := wK C R) (fun i => (hw i).le)
    (M := (1.0004 : ℝ) ^ R) (by positivity)
    (fun i => by
      unfold wK; split_ifs
      · rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by have := hdep i; omega)
      · rw [mul_one]; exact one_le_pow₀ (by norm_num))
    (μ := μ₂) (ν := ν) hd
    (step_K hsep hsz hβ hβ1 pal_CD (fun i h => h) μ₂ ν iμ iν)
    (step_K hsep hsz hβ hβ1 pal_DC (fun i h => h.symm) μ₂ ν iμ iν)
    (fun i hi => by
      unfold wK
      split_ifs with hc
      · have hI : ¬ Inside2 C R i := fun h => hi (by
          rcases hc with hc | hc
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, h⟩))
        unfold Inside2 at hI
        push Not at hI
        obtain ⟨μ, hμ⟩ := hI
        have h0 : dep R (C.c μ i.site) ≤ 1 := by
          unfold dep
          by_cases h1 : 2 ≤ C.c μ i.site
          · have := hμ h1; omega
          · omega
        have : depth C R i.site - 1 = 0 := by
          have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
          unfold depth; omega
        rw [this, pow_zero]
      · exact le_rfl)
    (continuous_g1 hN0 hN1) hδ0 hosc
    (fun i hi => if_neg fun h => h.2 (Or.inr hi))
  have hμg : ∫ x, g1 C β p₀ x ∂μ₂
      = ∫ U, plaqTerm U p₀ ∂(ymMeasureG UGroup.su2 (Site := RTorus (2 * L) S) β) :=
    int_g1' hsz _ hμ1 hN0 hbI
  have hνg : ∫ x, g1 C β p₀ x ∂ν
      = ∫ U, plaqTerm U (homP cov p₀) ∂(ymMeasureG UGroup.su2 (Site := RTorus L S) β) := by
    rw [show ∫ x, g1 C β p₀ x ∂ν = ∫ U, plaqTerm U p₀ ∂ν₀ from int_g1' hsz _ hν1 hN0 hbI]
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable
      (continuous_plaqTerm p₀).aestronglyMeasurable]
    congr 1; funext U
    rw [← plaqTerm_pullback cov_shift]
    apply plaqTerm_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by
      rw [hkk]; rcases hk0 ℓ hℓ 0 with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hμg, hνg] at key
  refine key.trans ?_
  have hP : ∑ i, wK C R i * δ i ≤ 168 * (1.0004 : ℝ)⁻¹ ^ (R - 3) := by
    set N := (Pl (bl C p₀)).biUnion plaqSupp with hN
    have hcard : N.card ≤ 24 := by
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ p ∈ Pl (bl C p₀), 4 := Finset.sum_le_sum fun p _ => card_plaqSupp_le p
        _ ≤ 24 := by rw [Finset.sum_const, smul_eq_mul]; have := card_Pl (bl C p₀); omega
    rw [← Finset.sum_subset (Finset.subset_univ N) (f := fun j => wK C R j * δ j)
      (fun j _ hj => by
        have : ¬ ∃ p ∈ Pl (bl C p₀), j ∈ plaqSupp p := by simpa [hN] using hj
        simp only [δ, this, false_and, if_false, mul_zero])]
    calc ∑ j ∈ N, wK C R j * δ j ≤ ∑ j ∈ N, (1.0004 : ℝ)⁻¹ ^ (R - 3) * 7 := by
          apply Finset.sum_le_sum; intro j hj
          by_cases hF : C.Frozen j ∨ IsB C j
          · simp only [δ, hF, not_true_eq_false, and_false, if_false, mul_zero]; positivity
          · obtain ⟨p, hp, hjp⟩ := Finset.mem_biUnion.1 hj
            have hδ : δ j ≤ 7 := by simp only [δ]; split_ifs <;> norm_num
            have hCD : IsK C patC j ∨ IsK C patD j := by
              rcases pal_CD.ex (C.par j.site) j.dir with e | e | e | e
              · refine absurd (Or.inl ⟨e, ?_⟩) hF
                have h1 := hk0 _ (bl_spec C hN0).1 j.dir
                have h2 := inside_neighbor C hsz hbI (mem_Pl.1 hp) hjp j.dir
                have := hsz j.dir
                omega
              · exact absurd (Or.inr e) hF
              · exact Or.inl e
              · exact Or.inr e
            have hw' : wK C R j ≤ (1.0004 : ℝ)⁻¹ ^ (R - 3) := by
              unfold wK
              rw [if_pos hCD]
              apply pow_le_pow_of_le_one hs0.le hs1
              have : R - 2 ≤ depth C R j.site := by
                unfold depth
                apply Finset.le_inf'
                intro μ _
                have h1 := hk0 _ (bl_spec C hN0).1 μ
                have h2 := inside_neighbor C hsz hbI (mem_Pl.1 hp) hjp μ
                unfold dep; omega
              omega
            exact mul_le_mul hw' hδ (hδ0 j) (by positivity)
      _ = N.card * ((1.0004 : ℝ)⁻¹ ^ (R - 3) * 7) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 24 * ((1.0004 : ℝ)⁻¹ ^ (R - 3) * 7) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = 168 * (1.0004 : ℝ)⁻¹ ^ (R - 3) := by ring
  linarith

end YangMills.TrackSD
