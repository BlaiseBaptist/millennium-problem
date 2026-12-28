import YangMills.TrackCV.Spectral
import YangMills.TrackV.Terminal

/-!
# Track CV, part 2: the seed is a gap plus an ultraviolet bound, exactly

`cubeDef G β T = 256 log Z(T⁴) - log Z((4T)⁴)` compares two hypercubes. The ultraviolet hypotheses:

* `SubUV G β` (fixed coupling): `cubeDef ≤ ε T` at arbitrarily large `T`, for every `ε > 0`.
* `ScalingUV` (SU(2), `β → ∞`): the same in physical units.

Both are **open** for SU(2). `seed_iff_gap_uv`: a seed exists iff there is a uniform gap and `SubUV`.
`t2_iff`, `t3_iff`: the same for `SU2AllCouplings` and `SU2ScalingSeed`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackCV

open YangMillsMassGap MeasureTheory YangMills.TrackA

variable {d : ℕ} {G : G5A.UGroup d}

/-- **Explicit form.** A gap `m` on the slice of side `2L` and any slab bound at a shorter time
`T₀` bound the defect at `L`. -/
theorem defect_le_of_gap {β : ℝ} (hβ : 0 ≤ β) {L T₀ : ℕ} [NeZero (2 * L)] {m U : ℝ}
    (hg : HasGap G hβ (2 * L) m) (h2 : 2 ≤ T₀) (hT : T₀ ≤ L) (hU : slab G β T₀ (2 * L) ≤ U) :
    defect G β L ≤ 2 * Real.exp (U - m * ((L : ℝ) - T₀)) := by
  have h := slab_shift hβ hg h2 hT
  have e : Real.exp (U - m * ((L : ℝ) - T₀)) = Real.exp U * Real.exp (-(m * ((L : ℝ) - T₀))) := by
    rw [← Real.exp_add]; rfl
  rw [defect_eq_slab, e]
  have := mul_le_mul_of_nonneg_right (by linarith [Real.exp_le_exp.2 hU] :
    Real.exp (slab G β T₀ (2 * L)) - 1 ≤ Real.exp U) (Real.exp_pos (-(m * ((L : ℝ) - T₀)))).le
  linarith

theorem two_exp_le : 2 * Real.exp (-4) ≤ 0.058 := by
  have h : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
    have := Real.exp_one_gt_d9
    calc (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := inv_anti₀ (by positivity) h
  rw [Real.exp_neg]
  have h3 : ((2.7 : ℝ) ^ 4)⁻¹ ≤ 0.029 := by norm_num
  linarith

/-- The seed once `m (L - T₀) ≥ U + 4`. -/
theorem seed_of_gap {β : ℝ} (hβ : 0 ≤ β) {L T₀ : ℕ} [NeZero (2 * L)] {m U : ℝ} (hL : 256 ≤ L)
    (hg : HasGap G hβ (2 * L) m) (h2 : 2 ≤ T₀) (hT : T₀ ≤ L) (hU : slab G β T₀ (2 * L) ≤ U)
    (hm : U + 4 ≤ m * ((L : ℝ) - T₀)) : SeedAt G β L :=
  ⟨hL, (defect_le_of_gap hβ hg h2 hT hU).trans <| le_trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) two_pos.le) two_exp_le⟩

/-! ## Hypercubes only -/

variable (G) in
/-- `256 log Z(T⁴) - log Z((4T)⁴)`: the free energies of two hypercubes, compared in the volume of
the larger. -/
def cubeDef (β : ℝ) (T : ℕ) : ℝ :=
  256 * R5.FwG G β T T T T - R5.FwG G β (4 * T) (4 * T) (4 * T) (4 * T)

/-- `slab(T, n) ≤ 2 T n³ (log Z(T⁴)/T⁴ - log Z(M⁴)/M⁴)` for `T ≤ n ≤ M`, `2T ≤ M`. -/
theorem slab_le_cubes {β : ℝ} (hβ : 0 ≤ β) {T n M : ℕ} (hT : 2 ≤ T) (hn : T ≤ n) (hM : n ≤ M)
    (h2 : 2 * T ≤ M) : slab G β T n ≤ 2 * T * (n : ℝ) ^ 3 *
      (R5.FwG G β T T T T / (T : ℝ) ^ 4 - R5.FwG G β M M M M / (M : ℝ) ^ 4) := by
  have H := RPrime.monoSite_of_spectral
    (R5.ordSpectralRep_wilson (G := G) hβ).toSpectralRep
  have n2 : 2 ≤ n := hT.trans hn
  have M2 : 2 ≤ M := n2.trans hM
  have a := (H.m1 T T n n n hT hT hn n2 n2).trans <|
    (H.m2 T T T n n hT hT hT hn n2).trans (H.m3 T T T T n hT hT hT hT hn)
  have b := (H.m0 (2 * T) M M M M (by omega) h2 M2 M2 M2).trans <|
    (H.m1 (2 * T) n M M M (by omega) n2 hM M2 M2).trans <|
      (H.m2 (2 * T) n n M M (by omega) n2 n2 hM M2).trans
        (H.m3 (2 * T) n n n M (by omega) n2 n2 n2 hM)
  have pT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have pn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have fT := RPrime.F_eq_fsite (R5.FwG G β) (a := T) (b := n) (c := n) (d := n) (by omega)
    (by omega) (by omega) (by omega)
  have f2 := RPrime.F_eq_fsite (R5.FwG G β) (a := 2 * T) (b := n) (c := n) (d := n) (by omega)
    (by omega) (by omega) (by omega)
  have eT : R5.FwG G β T T T T / (T : ℝ) ^ 4 = RPrime.fsite (R5.FwG G β) T T T T := by
    unfold RPrime.fsite; congr 1; ring
  have eM : R5.FwG G β M M M M / (M : ℝ) ^ 4 = RPrime.fsite (R5.FwG G β) M M M M := by
    unfold RPrime.fsite; congr 1; ring
  rw [eT, eM]
  unfold slab
  rw [fT, f2]
  have := mul_le_mul_of_nonneg_left (sub_le_sub a b)
    (by positivity : (0 : ℝ) ≤ 2 * T * (n : ℝ) ^ 3)
  push_cast
  nlinarith

/-- The slab of aspect ratio 4 is controlled by two hypercubes. -/
theorem slab_four_le {β : ℝ} (hβ : 0 ≤ β) {T : ℕ} (hT : 2 ≤ T) :
    slab G β T (4 * T) ≤ cubeDef G β T / 2 := by
  have h := slab_le_cubes (G := G) hβ hT (by omega : T ≤ 4 * T) le_rfl (by omega : 2 * T ≤ 4 * T)
  have pT : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  refine h.trans (le_of_eq ?_)
  unfold cubeDef
  push_cast
  field_simp
  ring

/-- **Converse**: a seed makes `cubeDef` small, at every large even side. -/
theorem cubeDef_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) {S : ℕ}
    (hS : 1100 * L ≤ S) : cubeDef G β (2 * S) ≤ 1 := by
  have hL := h.1
  have H := RPrime.hyp_of_ordSpectral (R5.ordSpectralRep_wilson (G := G) hβ)
  have key : ∀ S, 1100 * L ≤ S → E8.Ddef (R5.FwG G β) (2 * S) ≤ 0.005 := by
    intro S hS
    have hD : E8.seed0 (R5.FwG G β) S ≤ 0.008 :=
      (defect_decay hβ h (by omega : L ≤ S)).trans (small_defect (by omega) hS)
    refine (E8.E8_step2 H S (by omega) le_rfl hD (by rw [seed1_eq]; exact hD)
      (by rw [seed2_eq]; exact hD) (by rw [seed3_eq]; exact hD)).trans (by norm_num)
  have a := key S hS
  have b := key (2 * S) (by omega)
  unfold E8.Ddef at a b
  unfold cubeDef
  rw [show 4 * (2 * S) = 2 * (2 * (2 * S)) by ring]
  norm_num at a b ⊢
  linarith

/-! ## Fixed coupling -/

variable (G) in
/-- **The ultraviolet hypothesis at fixed coupling. Open for SU(2).** The hypercube defect is
sublinear in the side along some sequence of sides. (Proved for every group: `O(L³)`.) -/
def SubUV (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ T : ℕ, N ≤ T ∧ cubeDef G β T ≤ ε * T

variable (G) in
/-- One positive gap on all cubic slices. -/
def UniformGap {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], HasGap G hβ n m

theorem subUV_of_seed {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (h : SeedAt G β L) : SubUV G β := by
  intro ε hε N
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / ε)
  refine ⟨2 * (1100 * L + N + A), by omega, (cubeDef_of_seed hβ h (by omega)).trans ?_⟩
  rw [div_lt_iff₀ hε] at hA
  push_cast
  have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  nlinarith [mul_nonneg hε.le ‹(0 : ℝ) ≤ L›, mul_nonneg hε.le ‹(0 : ℝ) ≤ N›]

/-- A bounded hypercube defect along a sequence of sides is enough for `SubUV`. -/
theorem subUV_of_bounded {β U : ℝ} (h : ∀ N : ℕ, ∃ T : ℕ, N ≤ T ∧ cubeDef G β T ≤ U) :
    SubUV G β := by
  intro ε hε N
  obtain ⟨A, hA⟩ := exists_nat_gt (U / ε)
  obtain ⟨T, hT, hU⟩ := h (N + A)
  refine ⟨T, by omega, hU.trans ?_⟩
  rw [div_lt_iff₀ hε] at hA
  have : (A : ℝ) ≤ T := by exact_mod_cast (by omega : A ≤ T)
  nlinarith

theorem seed_of_gap_uv {β : ℝ} (hβ : 0 ≤ β) (hg : UniformGap G hβ) (hU : SubUV G β) :
    ∃ L, SeedAt G β L := by
  obtain ⟨m, hm, hg⟩ := hg
  obtain ⟨A, hA⟩ := exists_nat_gt (8 / m)
  obtain ⟨T, hT, hc⟩ := hU m hm (A + 256)
  haveI : NeZero (2 * (2 * T)) := ⟨by omega⟩
  have hs := slab_four_le (G := G) hβ (by omega : 2 ≤ T)
  rw [show 4 * T = 2 * (2 * T) by ring] at hs
  refine ⟨2 * T, seed_of_gap hβ (by omega) (hg _) (by omega : 2 ≤ T) (by omega)
    (hs.trans (by linarith : _ ≤ m * T / 2)) ?_⟩
  rw [div_lt_iff₀ hm] at hA
  have : (A : ℝ) ≤ T := by exact_mod_cast (by omega : A ≤ T)
  push_cast
  nlinarith

/-- **The seed is a uniform gap plus the ultraviolet bound, exactly.** Every gauge group, `β ≥ 0`. -/
theorem seed_iff_gap_uv {β : ℝ} (hβ : 0 ≤ β) :
    (∃ L, SeedAt G β L) ↔ UniformGap G hβ ∧ SubUV G β :=
  ⟨fun ⟨_, h⟩ => ⟨uniform_gap_of_seed hβ h, subUV_of_seed hβ h⟩, fun h => seed_of_gap_uv hβ h.1 h.2⟩

/-- Given the ultraviolet bound, seed and uniform gap are equivalent. -/
theorem seed_iff_gap {β : ℝ} (hβ : 0 ≤ β) (hU : SubUV G β) :
    (∃ L, SeedAt G β L) ↔ UniformGap G hβ :=
  (seed_iff_gap_uv hβ).trans (and_iff_left hU)

/-- **T2 is a uniform SU(2) gap at every coupling plus `SubUV` at every coupling.** -/
theorem t2_iff : SU2AllCouplings ↔
    ∀ β (hβ : 0 ≤ β), UniformGap G5A.UGroup.su2 hβ ∧ SubUV G5A.UGroup.su2 β :=
  forall₂_congr fun _ hβ => seed_iff_gap_uv hβ

/-! ## Scaling -/

/-- The conclusion of Track A's `scaling_gap_of_T3`: a gap of physical size on large slices. -/
def ScalingGap : Prop :=
  ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < β₀ ∧ ∀ (β : ℝ) (hβ : 0 ≤ β), β₀ ≤ β →
    ∀ (n : ℕ) [NeZero n], C * twoLoopLength β ≤ n →
      HasGap G5A.UGroup.su2 hβ n (c / twoLoopLength β)

/-- **The ultraviolet hypothesis in physical units. Open.** For every `ε` and every physical size
`K` there is a side between `K` and `K'` physical units, `K'` independent of `β`, at which the
hypercube defect is at most `ε` times the side in physical units. -/
def ScalingUV : Prop :=
  ∀ ε K : ℝ, 0 < ε → ∃ K' β₁ : ℝ, ∀ β, β₁ ≤ β → ∃ T : ℕ, K * twoLoopLength β ≤ T ∧
    (T : ℝ) ≤ K' * twoLoopLength β ∧ cubeDef G5A.UGroup.su2 β T ≤ ε * (T / twoLoopLength β)

/-- A bound `U` on the hypercube defect at sides of arbitrarily large physical size is enough. -/
theorem scalingUV_of_bounded {U : ℝ} (h : ∀ K : ℝ, ∃ K' β₁ : ℝ, ∀ β, β₁ ≤ β → ∃ T : ℕ,
    K * twoLoopLength β ≤ T ∧ (T : ℝ) ≤ K' * twoLoopLength β ∧
      cubeDef G5A.UGroup.su2 β T ≤ U) : ScalingUV := by
  intro ε K hε
  obtain ⟨K', β₁, h⟩ := h (max K (U / ε))
  refine ⟨K', max β₁ 1, fun β hβ => ?_⟩
  obtain ⟨T, h1, h2, h3⟩ := h β ((le_max_left _ _).trans hβ)
  have hl : 0 < twoLoopLength β := by
    have := TrackV.exp_le_twoLoop ((le_max_right _ _).trans hβ)
    linarith [Real.exp_pos β]
  refine ⟨T, (mul_le_mul_of_nonneg_right (le_max_left _ _) hl.le).trans h1, h2, h3.trans ?_⟩
  have a : U / ε ≤ T / twoLoopLength β :=
    (le_max_right K _).trans ((le_div_iff₀ hl).2 h1)
  rw [div_le_iff₀ hε] at a
  linarith

theorem one_le_twoLoop {β : ℝ} (hβ : 9 ≤ β) : 1 ≤ twoLoopLength β := by
  have h1 := TrackV.exp_le_twoLoop (by linarith : 1 ≤ β)
  have h2 := Real.add_one_le_exp β
  linarith

theorem scalingUV_of_t3 (h : SU2ScalingSeed) : ScalingUV := by
  obtain ⟨K₀, β₀, hK₀, hβ₀, H⟩ := h
  refine scalingUV_of_bounded (U := 1) fun K => ?_
  set A : ℝ := 2200 * K₀ + |K| with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * (A + 1), max β₀ 9, fun β hβ => ?_⟩
  have hl := one_le_twoLoop ((le_max_right _ _).trans hβ)
  obtain ⟨L, hL, hLK⟩ := H β ((le_max_left _ _).trans hβ)
  set S := ⌈A * twoLoopLength β⌉₊ with hS
  have s1 : A * twoLoopLength β ≤ S := Nat.le_ceil _
  have s2 : (S : ℝ) < A * twoLoopLength β + 1 := Nat.ceil_lt_add_one (by positivity)
  have k1 : K * twoLoopLength β ≤ |K| * twoLoopLength β :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
  have k2 : 0 ≤ |K| * twoLoopLength β := mul_nonneg (abs_nonneg K) (by linarith)
  have k3 : 0 ≤ K₀ * twoLoopLength β := mul_nonneg hK₀.le (by linarith)
  have hAl : A * twoLoopLength β = 2200 * (K₀ * twoLoopLength β) + |K| * twoLoopLength β := by
    rw [hA]; ring
  refine ⟨2 * S, by push_cast; linarith, by push_cast; linarith, ?_⟩
  refine cubeDef_of_seed (by linarith [(le_max_left β₀ 9).trans hβ]) hL ?_
  have : (1100 : ℝ) * L ≤ S := by linarith
  exact_mod_cast this

theorem t3_of_gap_uv (hg : ScalingGap) (hU : ScalingUV) : SU2ScalingSeed := by
  obtain ⟨c, C, β₀, hc, hC, hβ₀, hg⟩ := hg
  obtain ⟨K', β₁, hU⟩ := hU c (8 / c + C + 256) hc
  set β₂ := max β₀ (max β₁ 9) with hβ₂
  refine ⟨2 * max K' 1, β₂, by positivity, lt_of_lt_of_le hβ₀ (le_max_left _ _), fun β hβ => ?_⟩
  have b0 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have b1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_right _ _).trans hβ)
  have hl := one_le_twoLoop ((le_max_right β₁ 9).trans ((le_max_right _ _).trans hβ))
  have hβ' : 0 ≤ β := hβ₀.le.trans b0
  obtain ⟨T, h1, h2, h3⟩ := hU β b1
  set ℓ := twoLoopLength β with hℓ
  have hl0 : 0 < ℓ := by linarith
  have p1 : 0 ≤ 8 / c * ℓ := by positivity
  have p2 : 0 ≤ C * ℓ := by positivity
  have h1' : 8 / c * ℓ + C * ℓ + 256 * ℓ ≤ T := by linarith
  have hT : 256 ≤ T := by
    have : (256 : ℝ) ≤ T := by linarith
    exact_mod_cast this
  haveI : NeZero (2 * (2 * T)) := ⟨by omega⟩
  have hs := slab_four_le (G := G5A.UGroup.su2) hβ' (by omega : 2 ≤ T)
  rw [show 4 * T = 2 * (2 * T) by ring] at hs
  have hgap := hg β hβ' b0 (2 * (2 * T)) (by push_cast; linarith)
  refine ⟨2 * T, seed_of_gap hβ' (by omega) hgap (by omega : 2 ≤ T) (by omega)
    (hs.trans (by linarith : _ ≤ c * (T / ℓ) / 2)) ?_, ?_⟩
  · have a : 8 ≤ c * (T / ℓ) := by
      have : 8 / c ≤ T / ℓ := (le_div_iff₀ hl0).2 (by linarith)
      rw [div_le_iff₀ hc] at this
      linarith
    have e : c / ℓ * (((2 * T : ℕ) : ℝ) - T) = c * (T / ℓ) := by push_cast; ring
    rw [e]; linarith
  · have := mul_le_mul_of_nonneg_right (le_max_left K' 1) hl0.le
    push_cast; linarith

/-- **T3 is a gap of physical size on large slices plus `ScalingUV`, exactly.** -/
theorem t3_iff : SU2ScalingSeed ↔ ScalingGap ∧ ScalingUV :=
  ⟨fun h => ⟨scaling_gap_of_T3 h, scalingUV_of_t3 h⟩, fun h => t3_of_gap_uv h.1 h.2⟩

end YangMills.TrackCV

#print axioms YangMills.TrackCV.defect_le_of_gap
#print axioms YangMills.TrackCV.slab_le_cubes
#print axioms YangMills.TrackCV.seed_iff_gap_uv
#print axioms YangMills.TrackCV.t2_iff
#print axioms YangMills.TrackCV.t3_iff
