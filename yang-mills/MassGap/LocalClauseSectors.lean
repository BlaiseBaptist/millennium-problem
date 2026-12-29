import MassGap.UltraClustering
import MassGap.ClusterConvex

/-! # Moments settle if every sector of a symmetry has one light state

**The mass gap is not proved.** This file is about one positive operator `T` with a basis of eigenvectors.

`P q` are the projections on the sectors of a symmetry that commutes with `T` and with the observable `B`, for example the electric fluxes of the centre on a periodic torus. The whole trace may have
many light states. `sector_settle`: if **each** sector has one light state, the pair moments at the distances `S ≤ S'` differ by `2 ρ^(S - D)` times the moment at distance `D`, up to small errors.
It is the bound of `Defect.settle` with sectors in place of blocks of slices. Different sectors may have different means; no two sectors are compared. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open Filter Clustering
open scoped InnerProductSpace ComplexConjugate

variable {ι E Q : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype Q] [DecidableEq Q]

/-! ## Sums over the sectors -/

theorem sum_sectors (e : ι → Q) {f : ι → ℂ} {F : ℂ} (h : HasSum f F) :
    (∀ q, HasSum (fun i => if e i = q then f i else 0) (∑' i, if e i = q then f i else 0)) ∧ ∑ q, (∑' i, if e i = q then f i else 0) = F := by
  have a : ∀ q, HasSum (fun i => if e i = q then f i else 0) (∑' i, if e i = q then f i else 0) := fun q =>
    ((h.summable.indicator {i | e i = q}).congr fun i => by simp [Set.indicator]).hasSum
  refine ⟨a, (hasSum_sum fun q _ => a q).unique ?_⟩
  simpa using h

theorem sum_norm_sectors (e : ι → Q) {f : ι → ℂ} {F : ℂ} (h : HasSum f F) (nn : ∀ i, ((‖f i‖ : ℝ) : ℂ) = f i) : ∑ q, ‖∑' i, if e i = q then f i else 0‖ = ‖F‖ := by
  obtain ⟨a, s⟩ := sum_sectors e h
  have r : ∀ q, ((‖∑' i, if e i = q then f i else 0‖ : ℝ) : ℂ) = ∑' i, if e i = q then f i else 0 := fun q => by
    have t : ∑' i, (if e i = q then f i else 0) = ((∑' i, if e i = q then ‖f i‖ else 0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr fun i => by split_ifs <;> [exact (nn i).symm; simp]
    rw [t, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun i => by split_ifs <;> positivity)]
  have : ((∑ q, ‖∑' i, if e i = q then f i else 0‖ : ℝ) : ℂ) = F := by rw [← s]; push_cast; exact Finset.sum_congr rfl fun q _ => r q
  rw [← this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun q _ => norm_nonneg _)]

/-! ## Words in one sector -/

theorem ext_basis (b : HilbertBasis ι ℂ E) {X Y : E →L[ℂ] E} (h : ∀ i, X (b i) = Y (b i)) : X = Y :=
  ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span) (by rintro _ ⟨i, rfl⟩; exact h i)

section Words
variable {T B P : E →L[ℂ] E} (cT : Commute P T) (cB : Commute P B) (cB' : Commute P B.adjoint) (idem : P * P = P)
include cT idem

theorem pow_sector {k : ℕ} (hk : 1 ≤ k) : (T * P) ^ k = T ^ k * P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [cT.symm.mul_pow, IsIdempotentElem.pow_succ_eq k idem]

include cB cB'

theorem word_two {u S : ℕ} (hu : 1 ≤ u) (hS : 1 ≤ S) : (T * P) ^ u * B.adjoint * (T * P) ^ S * B = T ^ u * B.adjoint * T ^ S * B * P := by
  rw [pow_sector cT idem hu, pow_sector cT idem hS]
  calc T ^ u * P * B.adjoint * (T ^ S * P) * B = T ^ u * (P * (B.adjoint * T ^ S)) * (P * B) := by simp only [mul_assoc]
    _ = T ^ u * (B.adjoint * T ^ S * P) * (B * P) := by rw [(cB'.mul_right (cT.pow_right S)).eq, cB.eq]
    _ = T ^ u * (B.adjoint * T ^ S) * (P * B) * P := by simp only [mul_assoc]
    _ = T ^ u * (B.adjoint * T ^ S) * B * (P * P) := by rw [cB.eq]; simp only [mul_assoc]
    _ = _ := by rw [idem]; simp only [mul_assoc]

theorem word_one {k : ℕ} (hk : 1 ≤ k) : (T * P) ^ k * B = T ^ k * B * P := by
  rw [pow_sector cT idem hk, mul_assoc, cB.eq, mul_assoc]

/-- The pair word inside a sector. -/
theorem pair_sector {S : ℕ} (hS : 1 ≤ S) : B.adjoint * (T * P) ^ S * B = B.adjoint * T ^ S * B * P := by
  rw [pow_sector cT idem hS, mul_assoc, mul_assoc, cB.eq]; simp only [mul_assoc]

theorem word_four (sa : P.adjoint = P) {u S v : ℕ} (hu : 1 ≤ u) (hS : 1 ≤ S) (hv : 1 ≤ v) :
    (T * P) ^ u * (B.adjoint * (T * P) ^ S * B).adjoint * (T * P) ^ v * (B.adjoint * (T * P) ^ S * B) =
      T ^ u * (B.adjoint * T ^ S * B).adjoint * T ^ v * (B.adjoint * T ^ S * B) * P := by
  rw [pair_sector cT cB cB' idem hS]
  obtain ⟨X, hX⟩ : ∃ X, X = B.adjoint * T ^ S * B := ⟨_, rfl⟩
  have cX : Commute P X := by rw [hX]; exact (cB'.mul_right (cT.pow_right S)).mul_right cB
  have cX' : Commute P X.adjoint := by
    have := congrArg ContinuousLinearMap.adjoint cX.eq
    have h : X.adjoint * P.adjoint = P.adjoint * X.adjoint := by
      have a : ∀ Y Z : E →L[ℂ] E, (Y * Z).adjoint = Z.adjoint * Y.adjoint := fun Y Z => ContinuousLinearMap.adjoint_comp Y Z
      rw [← a, ← a]; exact this
    rw [sa] at h; exact h.symm
  rw [← hX, show (X * P).adjoint = P * X.adjoint from (ContinuousLinearMap.adjoint_comp X P).trans (by rw [sa]; rfl), pow_sector cT idem hu, pow_sector cT idem hv]
  calc T ^ u * P * (P * X.adjoint) * (T ^ v * P) * (X * P) = T ^ u * ((P * P) * (X.adjoint * T ^ v)) * (P * X) * P := by simp only [mul_assoc]
    _ = T ^ u * (X.adjoint * T ^ v * P) * (X * P) * P := by rw [idem, (cX'.mul_right (cT.pow_right v)).eq, cX.eq]
    _ = T ^ u * (X.adjoint * T ^ v) * (P * X) * (P * P) := by simp only [mul_assoc]
    _ = T ^ u * (X.adjoint * T ^ v) * X * (P * P) := by rw [idem, cX.eq]; simp only [mul_assoc, idem]
    _ = _ := by rw [idem]; simp only [mul_assoc]

end Words

/-! ## The theorem -/

set_option maxHeartbeats 1000000 in
/-- **The pair moments settle if every sector has one light state.** `L` is the period, `J` the width of `B`, `S ≤ S'` are the distances. -/
theorem sector_settle {b : HilbertBasis ι ℂ E} {T B : E →L[ℂ] E} {μ : ι → ℝ} (hb : ∀ i, T (b i) = (μ i : ℂ) • b i) (m0 : ∀ i, 0 ≤ μ i)
    (sym : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (posT : ∀ x, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (P : Q → E →L[ℂ] E) (e : ι → Q) (hP : ∀ q i, P q (b i) = if e i = q then b i else 0) (sa : ∀ q, (P q).adjoint = P q) (comm : ∀ q, Commute (P q) B)
    {L J S S' D u v u' v' : ℕ} (hD : 1 ≤ D) (hDS : D ≤ S) (hSS : S ≤ S') (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : 1 ≤ u') (hv' : 1 ≤ v')
    (hL : L = u + v + 2 * S + 4 * J) (hL' : L = u' + v' + 2 * S' + 4 * J) (sm : Summable fun i => μ i ^ (L - 2 * J))
    {ρ θ Z : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (hθ : ρ ^ L ≤ θ) (θ1 : θ ≤ 1) (Zp : 0 < Z) (hZ : HasSum (fun i => μ i ^ L) Z)
    (light : ∀ i, ∃ j, e j = e i ∧ 0 < μ j ∧ (∑' k, if e k = e i then μ k ^ L else 0) ≤ (1 + ρ ^ L) * μ j ^ L) {PS PS' PD m M M' : ℂ}
    (hS : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - S) * B.adjoint * T ^ S * B) (b i)⟫_ℂ) (Z * PS))
    (hS' : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - S') * B.adjoint * T ^ S' * B) (b i)⟫_ℂ) (Z * PS'))
    (hPD : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - D) * B.adjoint * T ^ D * B) (b i)⟫_ℂ) (Z * PD))
    (hm : HasSum (fun i => ⟪b i, (T ^ (L - J) * B) (b i)⟫_ℂ) (Z * m))
    (hM : HasSum (fun i => ⟪b i, (T ^ u * (B.adjoint * T ^ S * B).adjoint * T ^ v * (B.adjoint * T ^ S * B)) (b i)⟫_ℂ) (Z * M))
    (hM' : HasSum (fun i => ⟪b i, (T ^ u' * (B.adjoint * T ^ S' * B).adjoint * T ^ v' * (B.adjoint * T ^ S' * B)) (b i)⟫_ℂ) (Z * M')) :
    ‖PS - PS'‖ ≤ (2 * ρ ^ (S - D) + 8 * √θ) * ‖PD‖ + √θ * (Fintype.card Q * (√‖M‖ + √‖M'‖)) := by
  classical
  have L0 : L ≠ 0 := by omega
  have cT : ∀ q, Commute (P q) T := fun q => ext_basis b fun i => by
    show P q (T (b i)) = T (P q (b i))
    rw [hb, map_smul, hP]; split_ifs <;> simp [hb]
  have idem : ∀ q, P q * P q = P q := fun q => ext_basis b fun i => by
    show P q (P q (b i)) = P q (b i)
    rw [hP]; split_ifs with h <;> simp [hP, h]
  have cB' : ∀ q, Commute (P q) B.adjoint := fun q => by
    have h := congrArg ContinuousLinearMap.adjoint (comm q).eq
    have a : ∀ Y Z : E →L[ℂ] E, (Y * Z).adjoint = Z.adjoint * Y.adjoint := fun Y Z => ContinuousLinearMap.adjoint_comp Y Z
    rw [a, a, sa] at h; exact h.symm
  have ent : ∀ q (X : E →L[ℂ] E) i, ⟪b i, (X * P q) (b i)⟫_ℂ = if e i = q then ⟪b i, X (b i)⟫_ℂ else 0 := fun q X i => by
    show ⟪b i, X (P q (b i))⟫_ℂ = _
    rw [hP]; split_ifs <;> simp
  -- the entries of the words with a reflection are nonnegative
  have nn : ∀ (A : E →L[ℂ] E) (r s : ℕ) i, ((‖⟪b i, (T ^ r * A.adjoint * T ^ s * A) (b i)⟫_ℂ‖ : ℝ) : ℂ) = ⟪b i, (T ^ r * A.adjoint * T ^ s * A) (b i)⟫_ℂ := fun A r s i => by
    rw [LocalBox.entry_eq sym A (hb i) r s, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (pow_nonneg (m0 i) _) (LocalBox.inner_pow_nonneg sym posT _ _))]
  let part : (ι → ℂ) → Q → ℂ := fun f q => ∑' i, if e i = q then f i else 0
  let fw : ℕ → ι → ℂ := fun s i => ⟪b i, (T ^ (L - 2 * J - s) * B.adjoint * T ^ s * B) (b i)⟫_ℂ
  let gw : ℕ → ℕ → ℕ → ι → ℂ := fun u s v i => ⟪b i, (T ^ u * (B.adjoint * T ^ s * B).adjoint * T ^ v * (B.adjoint * T ^ s * B)) (b i)⟫_ℂ
  have tS := sum_sectors e hS
  have tS' := sum_sectors e hS'
  have tD := sum_sectors e hPD
  have tm := sum_sectors e hm
  have tM := sum_sectors e hM
  have tM' := sum_sectors e hM'
  have nD : ∑ q, ‖part (fw D) q‖ = Z * ‖PD‖ := by
    rw [show ∑ q, ‖part (fw D) q‖ = _ from sum_norm_sectors e hPD fun i => nn B _ _ i, norm_mul, Complex.norm_real, Real.norm_of_nonneg Zp.le]
  have nM : ∀ {u s v : ℕ} {M : ℂ}, HasSum (gw u s v) (Z * M) → ∀ q, ‖part (gw u s v) q‖ ≤ Z * ‖M‖ := fun {u s v M} h q => by
    have := sum_norm_sectors e h fun i => nn (B.adjoint * T ^ s * B) _ _ i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Zp.le] at this
    rw [← this]; exact Finset.single_le_sum (f := fun q => ‖part (gw u s v) q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ q)
  -- one sector
  have one : ∀ q, ‖part (fw S) q - part (fw S') q‖ ≤ (2 * ρ ^ (S - D) + 8 * √θ) * ‖part (fw D) q‖ + √θ * (Z * (√‖M‖ + √‖M'‖)) := fun q => by
    by_cases hq : ∃ i, e i = q
    swap
    · have z : ∀ f, part f q = 0 := fun f => by
        show ∑' i, (if e i = q then f i else 0) = 0
        have : (fun i => if e i = q then f i else 0) = fun _ => 0 := funext fun i => if_neg fun h => hq ⟨i, h⟩
        rw [this, tsum_zero]
      rw [z, z, z, sub_zero, norm_zero, mul_zero, zero_add]; positivity
    obtain ⟨i₁, rfl⟩ := hq
    obtain ⟨j, hj, jp, lt⟩ := light i₁
    obtain ⟨q, hq⟩ : ∃ q, q = e i₁ := ⟨_, rfl⟩
    rw [← hq] at hj lt ⊢
    obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑' k, if e k = q then μ k ^ L else 0 := ⟨_, rfl⟩
    have sY : HasSum (fun k => if e k = q then μ k ^ L else 0) Y := by
      rw [hY]; exact ((hZ.summable.indicator {i | e i = q}).congr fun i => by simp [Set.indicator]).hasSum
    rw [← hY] at lt
    have nnY : ∀ k, 0 ≤ if e k = q then μ k ^ L else 0 := fun k => by split_ifs <;> [exact pow_nonneg (m0 k) L; exact le_rfl]
    have Yj : μ j ^ L ≤ Y := by have := le_hasSum sY j fun k _ => nnY k; rwa [if_pos hj] at this
    have jL : 0 < μ j ^ L := pow_pos jp L
    have Y0 : 0 < Y := jL.trans_le Yj
    have YZ : Y ≤ Z := hasSum_le (fun k => by split_ifs <;> [exact le_rfl; exact pow_nonneg (m0 k) L]) sY hZ
    let w : ι → ℝ := fun i => if e i = q then μ i / μ j else 0
    have wL : ∀ {k : ℕ}, k ≠ 0 → ∀ i, w i ^ k = (if e i = q then μ i ^ k else 0) / μ j ^ k := fun hk i => by
      show (if e i = q then μ i / μ j else 0) ^ _ = _
      split_ifs <;> [rw [div_pow]; rw [zero_pow hk, zero_div]]
    have gp : Gapped b ((((μ j)⁻¹ : ℝ) : ℂ) • (T * P q)) w j 1 ρ := by
      refine ⟨fun i => ?_, fun i => ?_, ?_, one_pos, fun i hi => ?_, ρ0, ρ1⟩
      · show (((μ j)⁻¹ : ℝ) : ℂ) • T (P q (b i)) = ((if e i = q then μ i / μ j else 0 : ℝ) : ℂ) • b i
        rw [hP]
        split_ifs
        · rw [hb, smul_smul]; congr 1; push_cast; ring
        · simp
      · show 0 ≤ if e i = q then μ i / μ j else 0
        split_ifs <;> [exact div_nonneg (m0 i) jp.le; exact le_rfl]
      · show (if e j = q then μ j / μ j else 0) = 1
        rw [if_pos hj, div_self jp.ne']
      · show (if e i = q then μ i / μ j else 0) ≤ ρ * 1
        rw [mul_one]
        split_ifs with h
        · have h1 := (sum_le_hasSum {j, i} (fun k _ => nnY k) sY).trans lt
          rw [Finset.sum_pair (Ne.symm hi), if_pos hj, if_pos h] at h1
          rw [div_le_iff₀ jp]
          refine le_of_pow_le_pow_left₀ L0 (by positivity) ?_
          rw [mul_pow]; linarith
        · exact ρ0
    have sw : Summable fun i => w i ^ (L - 2 * J) := by
      have := ((sm.indicator {i | e i = q}).congr (g := fun i => if e i = q then μ i ^ (L - 2 * J) else 0) fun i => by simp [Set.indicator]).div_const (μ j ^ (L - 2 * J))
      exact this.congr fun i => (wL (by omega) i).symm
    have zw : HasSum (fun i => w i ^ L) (Y / μ j ^ L) := by
      have := sY.div_const (μ j ^ L)
      rwa [show (fun i => w i ^ L) = fun i => (if e i = q then μ i ^ L else 0) / μ j ^ L from funext (wL L0)]
    have tw : Y / μ j ^ L ≤ 1 + θ := by
      rw [div_le_iff₀ jL]; exact lt.trans (mul_le_mul_of_nonneg_right (by linarith) jL.le)
    have nz : (Y : ℂ) ≠ 0 := by exact_mod_cast Y0.ne'
    have two : ∀ {s : ℕ} {X : ℂ}, HasSum (fw s) (Z * X) → 1 ≤ s → s ≤ S' →
        HasSum (fun i => ⟪b i, ((T * P q) ^ (L - 2 * J - s) * B.adjoint * (T * P q) ^ s * B) (b i)⟫_ℂ) ((Y : ℂ) * (part (fw s) q / Y)) := fun {s X} h s1 s2 => by
      rw [word_two (cT q) (comm q) (cB' q) (idem q) (by omega) s1, mul_div_cancel₀ _ nz]
      simp_rw [ent]
      exact (sum_sectors e h).1 q
    have four : ∀ {u s v : ℕ} {X : ℂ}, HasSum (gw u s v) (Z * X) → 1 ≤ u → 1 ≤ s → 1 ≤ v →
        HasSum (fun i => ⟪b i, ((T * P q) ^ u * (B.adjoint * (T * P q) ^ s * B).adjoint * (T * P q) ^ v * (B.adjoint * (T * P q) ^ s * B)) (b i)⟫_ℂ)
          ((Y : ℂ) * (part (gw u s v) q / Y)) := fun {u s v X} h h1 h2 h3 => by
      rw [word_four (cT q) (comm q) (cB' q) (idem q) (sa q) h1 h2 h3, mul_div_cancel₀ _ nz]
      simp_rw [ent]
      exact (sum_sectors e h).1 q
    have mean : HasSum (fun i => ⟪b i, ((T * P q) ^ (L - J) * B) (b i)⟫_ℂ) ((Y : ℂ) * (part (fun i => ⟪b i, (T ^ (L - J) * B) (b i)⟫_ℂ) q / Y)) := by
      rw [word_one (cT q) (comm q) (cB' q) (idem q) (by omega), mul_div_cancel₀ _ nz]
      simp_rw [ent]
      exact tm.1 q
    have k1 := Ultra.paired_scaled gp B hDS hL sw zw tw θ1 (two hS (hD.trans hDS) hSS) (two hPD hD (hDS.trans hSS)) mean (four hM hu (hD.trans hDS) hv)
    have k2 := Ultra.paired_scaled gp B (hDS.trans hSS) hL' sw zw tw θ1 (two hS' (hD.trans (hDS.trans hSS)) le_rfl) (two hPD hD (hDS.trans hSS)) mean
      (four hM' hu' (hD.trans (hDS.trans hSS)) hv')
    have dv : ∀ x : ℂ, Y * ‖x / Y‖ = ‖x‖ := fun x => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Y0.le, mul_div_cancel₀ _ Y0.ne']
    have rt : ∀ {x X : ℂ}, ‖x‖ ≤ Z * ‖X‖ → Y * √‖x / Y‖ ≤ Z * √‖X‖ := fun {x X} h => by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _), pow_two, mul_assoc, dv, pow_two, mul_assoc]
      exact mul_le_mul YZ h (norm_nonneg _) Zp.le
    have r1 := mul_le_mul_of_nonneg_left (rt (nM hM q)) (Real.sqrt_nonneg θ)
    have r2 := mul_le_mul_of_nonneg_left (rt (nM hM' q)) (Real.sqrt_nonneg θ)
    have k1 := mul_le_mul_of_nonneg_left k1 Y0.le
    have k2 := mul_le_mul_of_nonneg_left k2 Y0.le
    obtain ⟨mq, hmq⟩ : ∃ mq, mq = star (part (fun i => ⟪b i, (T ^ (L - J) * B) (b i)⟫_ℂ) q / (Y : ℂ)) * (part (fun i => ⟪b i, (T ^ (L - J) * B) (b i)⟫_ℂ) q / Y) := ⟨_, rfl⟩
    rw [← hmq] at k1 k2
    have tri : ‖part (fw S) q - part (fw S') q‖ ≤ Y * ‖part (fw S) q / Y - mq‖ + Y * ‖part (fw S') q / Y - mq‖ := by
      rw [← dv (part (fw S) q - part (fw S') q), sub_div, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ Y0.le
      have := norm_sub_le_norm_sub_add_norm_sub (part (fw S) q / (Y : ℂ)) mq (part (fw S') q / Y)
      rwa [norm_sub_rev mq] at this
    have hr : ρ ^ (S' - D) * ‖part (fw D) q‖ ≤ ρ ^ (S - D) * ‖part (fw D) q‖ := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ρ0 ρ1 (by omega)) (norm_nonneg _)
    have e1 : ∀ (c : ℝ) (x : ℂ), Y * (c * ‖part (fw D) q / Y‖ + (4 * √θ * ‖part (fw D) q / Y‖ + √θ * √‖x / Y‖)) = c * ‖part (fw D) q‖ + 4 * √θ * ‖part (fw D) q‖ + √θ * (Y * √‖x / Y‖) := fun c x => by
      rw [← dv (part (fw D) q)]; ring
    rw [e1] at k1 k2
    linarith
  -- all sectors
  have sS : ∑ q, (part (fw S) q - part (fw S') q) = Z * (PS - PS') := by rw [Finset.sum_sub_distrib, mul_sub]; exact congrArg₂ _ tS.2 tS'.2
  have fin := (norm_sum_le Finset.univ fun q => part (fw S) q - part (fw S') q).trans (Finset.sum_le_sum fun q _ => one q)
  rw [sS, norm_mul, Complex.norm_real, Real.norm_of_nonneg Zp.le, Finset.sum_add_distrib, ← Finset.mul_sum, nD, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at fin
  refine le_of_mul_le_mul_left (fin.trans (le_of_eq ?_)) Zp
  ring

end YangMills.LocalClause

#print axioms YangMills.LocalClause.sector_settle
