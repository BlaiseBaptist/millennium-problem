import MassGap.FluxCoverFlux
import MassGap.FluxReachRef

/-! # The assumptions hold for `SU(2) → SO(3)`

`ofDouble`: every double cover by `SU(2)` gives a `FluxCover`, with nothing assumed; `SO3.fluxCover` is the case of `SO(3)`. So the
structure `FluxCover` is not empty. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover
open Function Finset
open YangMills.LocalBox
open YangMills.LocalBox.SO3 (mat)
open YangMills.FluxReach (SU quat_sg sg sg_add sg_comm sg_inv exists_quat quat_inj norm_quat exists_far extend_sphere rot rot_add quat_rot
  rot_pi continuous_quat extC quat_one)
open scoped Quaternion NNReal

attribute [local instance] imageMetric

/-- The two distances on `SU(2)`. -/
theorem dist_quat (u v : SU) : dist u v = √2 * dist (FluxReach.quat u) (FluxReach.quat v) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_image, frobenius_sq, mul_pow, Real.sq_sqrt zero_le_two, dist_eq_norm, sq,
    ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  have hu : mat u 1 1 = star (mat u 0 0) ∧ mat u 1 0 = -star (mat u 0 1) := u.2
  have hv : mat v 1 1 = star (mat v 0 0) ∧ mat v 1 0 = -star (mat v 0 1) := v.2
  change (Matrix.trace (star (mat u - mat v) * (mat u - mat v))).re = _
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, Fin.sum_univ_two, hu.1, hu.2, hv.1, hv.2, FluxReach.quat]
  simp
  ring

/-- **`π₀ = π₁ = π₂ = 0` for `SU(2)`**, with Lipschitz maps. -/
theorem cubeExt_SU2 : CubeExt SU := by
  classical
  rintro k hk f ⟨K, hf⟩
  rcases isEmpty_or_nonempty (Fin k) with he | he
  · refine ⟨fun _ => 1, ⟨0, LipschitzWith.const 1⟩, ?_⟩
    rintro x ⟨-, a, -⟩; exact he.elim a
  have hk0 : 0 < k := Fin.pos_iff_nonempty.2 he
  obtain ⟨m, hm⟩ := exists_nat_ge (K : ℝ)
  have hq : ∀ x ∈ cubeBdry k, ∀ y ∈ cubeBdry k, dist (FluxReach.quat (f x)) (FluxReach.quat (f y)) ≤ K * dist x y := fun x hx y hy => by
    have h1 := hf.dist_le_mul x hx y hy
    rw [dist_quat] at h1
    have h2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
    exact (le_mul_of_one_le_left dist_nonneg h2).trans h1
  obtain ⟨n, hn⟩ : ∃ n, n = 6 * (12 * m + 14) ^ 2 + 1 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  let N := 12 * n * (m + 1)
  have hN : (0 : ℝ) < N := by have : 0 < N := by positivity
                              exact_mod_cast this
  have ha : ∀ x ∈ cubeBdry k, ∃ (a : Fin k) (e : Bool), x a = if e then 1 else 0 := by
    rintro x ⟨-, a, h | h⟩
    · exact ⟨a, false, by simp [h]⟩
    · exact ⟨a, true, by simp [h]⟩
  choose! ax en hen using ha
  let piece : (Fin k → ℝ) → (Fin k × Bool) × (Fin k → ℕ) := fun x => ((ax x, en x), fun b => if b = ax x then 0 else ⌊x b * N⌋₊)
  let S : Finset ((Fin k × Bool) × (Fin k → ℕ)) := (univ : Finset (Fin k × Bool)).biUnion fun p =>
    (Fintype.piFinset fun b => if b = p.1 then {0} else range (N + 1)).image fun v => (p, v)
  have hS : #S < n ^ 3 := by
    have c1 : ∀ p : Fin k × Bool, #((Fintype.piFinset fun b => if b = p.1 then {0} else range (N + 1)).image fun v => (p, v)) ≤ (N + 1) ^ 2 := by
      intro p
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset]
      have : ∀ b, #(if b = p.1 then {0} else range (N + 1)) = if b = p.1 then 1 else N + 1 := fun b => by split_ifs <;> simp
      rw [prod_congr rfl fun b _ => this b, prod_ite, prod_const_one, one_mul, prod_const]
      refine Nat.pow_le_pow_right (by omega) ?_
      have : (univ.filter fun b => ¬ b = p.1) = univ.erase p.1 := by ext; simp
      rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    have c2 : #S ≤ #(univ : Finset (Fin k × Bool)) * (N + 1) ^ 2 := card_biUnion_le_card_mul _ _ _ fun p _ => c1 p
    have c3 : #(univ : Finset (Fin k × Bool)) ≤ 6 := by simp; omega
    have c4 : N + 1 ≤ n * (12 * m + 14) := by simp only [N]; nlinarith
    calc #S ≤ 6 * (n * (12 * m + 14)) ^ 2 := c2.trans (Nat.mul_le_mul c3 (Nat.pow_le_pow_left c4 2))
      _ = n ^ 2 * (6 * (12 * m + 14) ^ 2) := by ring
      _ < n ^ 2 * n := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = n ^ 3 := by ring
  have hpS : ∀ x ∈ cubeBdry k, piece x ∈ S := fun x hx => by
    refine mem_biUnion.2 ⟨(ax x, en x), mem_univ _, mem_image.2 ⟨_, ?_, rfl⟩⟩
    refine Fintype.mem_piFinset.2 fun b => ?_
    dsimp only
    split_ifs with hb
    · simp
    · refine mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hx.1 b).2
  have hpd : ∀ x ∈ cubeBdry k, ∀ y ∈ cubeBdry k, piece x = piece y → dist (FluxReach.quat (f x)) (FluxReach.quat (f y)) ≤ 1 / (12 * n) := by
    intro x hx y hy hxy
    have ha : ax x = ax y := congrArg (fun p => p.1.1) hxy
    have he : en x = en y := congrArg (fun p => p.1.2) hxy
    have hv := congrArg Prod.snd hxy
    have hd : dist x y ≤ 1 / N := by
      refine (dist_pi_le_iff (by positivity)).2 fun b => ?_
      by_cases hb : b = ax x
      · have : x b = y b := by rw [hb, hen x hx, he]; rw [ha]; exact (hen y hy).symm
        rw [this, dist_self]; positivity
      · have h2 := congrFun hv b
        simp only [piece] at h2
        rw [if_neg hb, if_neg (ha ▸ hb)] at h2
        have x1 := Nat.floor_le (mul_nonneg (hx.1 b).1 hN.le); have x2 := Nat.lt_floor_add_one (x b * N)
        have y1 := Nat.floor_le (mul_nonneg (hy.1 b).1 hN.le); have y2 := Nat.lt_floor_add_one (y b * N)
        rw [h2] at x1 x2
        rw [Real.dist_eq, le_div_iff₀ hN]
        rw [← abs_of_pos hN, ← abs_mul, sub_mul, abs_le]; constructor <;> linarith
    refine (hq x hx y hy).trans ((mul_le_mul hm hd dist_nonneg (Nat.cast_nonneg _)).trans ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [mul_one_div, div_le_div_iff₀ hN (by positivity)]
    simp only [N]; push_cast; nlinarith
  obtain ⟨p, hp1, hp2⟩ := exists_far (f := fun x => FluxReach.quat (f x)) hn0 piece S hS hpS hpd
  obtain ⟨F, F1, F2, F3⟩ := extend_sphere (f := fun x => FluxReach.quat (f x)) (K := K) (LipschitzOnWith.of_dist_le_mul hq) (fun x _ => norm_quat _) hp1
    (ρ := 1 / (12 * n)) (by positivity) (fun x hx => by have := hp2 x hx; simpa using this)
  obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C F := ⟨_, F3⟩
  choose F' hF' using fun x => FluxReach.exists_quat (F1 x)
  refine ⟨F', ⟨NNReal.sqrt 2 * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, fun x hx => quat_inj ((hF' x).trans (F2 x hx))⟩
  rw [dist_quat, hF', hF', NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_ofNat, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC.dist_le_mul x y) (Real.sqrt_nonneg _)

theorem quat_neg_iff {u : SU} : (u.1.val = 1 ∨ u.1.val = -1) ↔ ∃ z, sg z = u := by
  constructor
  · rintro (h | h)
    · refine ⟨0, quat_inj ?_⟩
      have h4 : mat u = (1 : Matrix (Fin 2) (Fin 2) ℂ) := h
      rw [quat_sg, if_pos rfl]; ext <;> simp [FluxReach.quat, h4]
    · refine ⟨1, quat_inj ?_⟩
      have h4 : mat u = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := h
      rw [quat_sg, if_neg one_ne_zero]; ext <;> simp [FluxReach.quat, h4]
  · rintro ⟨z, rfl⟩
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this z with rfl | rfl
    · left; simp [sg]
    · right
      have h := quat_sg 1
      rw [if_neg one_ne_zero] at h
      have h2 : mat (sg 1) 1 1 = star (mat (sg 1) 0 0) ∧ mat (sg 1) 1 0 = -star (mat (sg 1) 0 1) := (sg 1).2
      have a0 := congrArg QuaternionAlgebra.re h
      have a1 := congrArg QuaternionAlgebra.imI h
      have a2 := congrArg QuaternionAlgebra.imJ h
      have a3 := congrArg QuaternionAlgebra.imK h
      simp [FluxReach.quat] at a0 a1 a2 a3
      change mat (sg 1) = -1
      ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h2, a0, a1, a2, a3]

theorem continuous_rot : Continuous rot := by
  have h : Topology.IsInducing FluxReach.quat := by
    haveI : CompactSpace SU := YangMills.compactSpace_image Sanity.SU2
    exact (continuous_quat.isClosedEmbedding quat_inj).isInducing
  rw [h.continuous_iff]
  have e : FluxReach.quat ∘ rot = fun θ => Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0, 0]) := by
    funext θ; rw [comp_apply, quat_rot]; ext <;> simp
  rw [e]
  refine Quaternion.linearIsometryEquivTuple.symm.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i <;> simp <;> fun_prop

/-- **Every double cover by `SU(2)` satisfies the assumptions.** -/
def ofDouble {g : GaugeGroup} (κ : DoubleCover g) : YangMills.FluxCover g where
  H := Sanity.SU2
  π := κ.π
  continuous := κ.continuous
  surj := κ.surj
  Z := ZMod 2
  ι := sg
  ι_add := sg_add
  ι_inj := fun z w h => by
    have h1 := congrArg (fun u => (FluxReach.quat u).re) h
    simp only [quat_sg] at h1
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases this z with rfl | rfl <;> rcases this w with rfl | rfl <;> first | rfl | norm_num at h1
  central := sg_comm
  kernel := fun u => (κ.kernel u).trans quat_neg_iff
  rank := 1
  torus := fun t => rot (t 0)
  torus_add := fun s t => rot_add _ _
  torus_continuous := continuous_rot.comp (continuous_apply 0)
  torus_mem := fun z => ⟨fun _ => if z = 0 then 0 else Real.pi, rot_pi z⟩
  ext := cubeExt_SU2

/-- **The assumptions hold for `SO(3)`.** -/
def SO3.fluxCover : YangMills.FluxCover LocalBox.SO3.group := ofDouble LocalBox.SO3.cover

end YangMills.FluxCover

#print axioms YangMills.FluxCover.SO3.fluxCover
