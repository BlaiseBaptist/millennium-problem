import MassGap.TransferTorus
import MassGap.TransferSpectral

/-! # Clustering of Wilson moments on a torus with a transfer gap

* `exists_gapped`: `LatticeGap` gives an eigenbasis of the actual transfer operator with the same
  gap and the same thermal bound, because the partition functions determine the top eigenvalue.
* `hasSum_trace_pair`: the moment of a window observable and its reflection is
  `Tr(T^{l-S-2J} A† T^S A)`.
* `moment_clustering`: the resulting inequality between Wilson moments on one torus. Its error is
  a small factor times moments on **the same** torus. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open MeasureTheory Filter YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge Slab
open Clustering
open scoped InnerProductSpace ComplexConjugate

/-! ## Partition functions determine the top eigenvalue -/

theorem top_le_top {ι κ : Type*} {a : ι → ℝ} {b : κ → ℝ} {i₀ : ι} {j₀ : κ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ j, 0 ≤ b j) (htop : ∀ j, b j ≤ b j₀) (hpos : 0 < b j₀) {Z : ℕ → ℝ}
    (hZ : ∀ n, 2 ≤ n → HasSum (fun i => a i ^ n) (Z n))
    (hZ' : ∀ n, 2 ≤ n → HasSum (fun j => b j ^ n) (Z n)) : a i₀ ≤ b j₀ := by
  by_contra h
  rw [not_le] at h
  have ha0 : 0 < a i₀ := hpos.trans h
  have key : ∀ k : ℕ, a i₀ ^ (k + 2) ≤ b j₀ ^ k * Z 2 := fun k => by
    have h1 := le_hasSum (hZ (k + 2) (by omega)) i₀ fun i _ => pow_nonneg (ha i) _
    refine h1.trans (hasSum_le (fun j => ?_) (hZ' (k + 2) (by omega))
      ((hZ' 2 le_rfl).mul_left (b j₀ ^ k)))
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hb j) (htop j) k) (pow_nonneg (hb j) 2)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Z 2 / a i₀ ^ 2) ((one_lt_div hpos).2 h)
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have := key k
  rw [pow_add] at this
  linarith

variable {g : GaugeGroup} {l : ℕ+} (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsHaarMeasure]

/-- The partition functions at every length are traces of powers of the transfer operator. -/
theorem hasSum_trace_pow {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} (b : HilbertBasis ι ℂ (Slice g l))
    (n : ℕ+) (hn : 2 ≤ (n : ℕ)) :
    HasSum (fun i => ⟪b i, (Tr g l hβ ^ (n : ℕ)) (b i)⟫_ℂ)
      ((partitionFunction g haar β (slab n l) : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ : ∃ m, (n : ℕ) = m + 2 := ⟨n - 2, by omega⟩
  have e : partitionFunction g haar β (slab n l) =
      YangMillsMassGap.R5.ZqG (toUGroup g) β (Fin.cons (m + 2) (Sl l) : Fin 4 → ℕ) := by
    rw [partitionFunction_eq_ZqG, ← YangMillsMassGap.R5.Zq_perm β _ (Equiv.swap 0 3)]
    congr 1
    funext i
    fin_cases i
    · exact hm
    all_goals rfl
  rw [e, ← partition_rtorus_eq_Zq, partition_eq_trace hβ, hm]
  exact hasSum_trace_transferOp_pow hβ b m

/-- A lattice gap, read on the transfer operator itself. -/
theorem exists_gapped {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hG : LatticeGap g haar β l r) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (Slice g l)) (w : ι → ℝ) (i₀ : ι) (μ : ℝ), 0 < μ ∧
      Gapped b (((μ⁻¹ : ℝ) : ℂ) • Tr g l hβ) w i₀ 1 r ∧
      (∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => w i ^ (n : ℕ))
        (partitionFunction g haar β (slab n l) / μ ^ (n : ℕ))) ∧
      ∀ n : ℕ+, 2 ≤ (n : ℕ) → 3 * (l : ℕ) ≤ 4 * (n : ℕ) →
        partitionFunction g haar β (slab n l) / μ ^ (n : ℕ) ≤ 1 + r ^ (n : ℕ) := by
  obtain ⟨S, -, hS⟩ := hG
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (transferOp_isCompactOperator hβ) (transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := transferOp_spectral_gap (G := toUGroup g) (S := Sl l) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ (transferOp_isSymmetric hβ)
    b μ hb he0 he
  have hj0 : 0 < μ j := hj ▸ hlam
  have hjmax : ∀ i, μ i ≤ μ j := fun i => hj ▸ hle i
  have hs : ∀ n : ℕ+, 2 ≤ (n : ℕ) →
      HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n l)) := fun n hn => by
    have h1 := hasSum_trace_pow haar hβ b n hn
    refine Complex.hasSum_ofReal.1 (h1.cast' (fun i => ?_) rfl)
    rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right,
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have htop : S.eig S.top = μ j := by
    let Z : ℕ → ℝ := fun n => if h : 0 < n then partitionFunction g haar β (slab ⟨n, h⟩ l) else 0
    have hZ1 : ∀ n, 2 ≤ n → HasSum (fun i => μ i ^ n) (Z n) := fun n hn => by
      have h : 0 < n := by omega
      simp only [Z, dif_pos h]
      exact hs ⟨n, h⟩ hn
    have hZ2 : ∀ n, 2 ≤ n → HasSum (fun i => S.eig i ^ n) (Z n) := fun n hn => by
      have h : 0 < n := by omega
      simp only [Z, dif_pos h]
      exact S.trace ⟨n, h⟩ hn
    exact le_antisymm (top_le_top S.nonneg h0 hjmax hj0 hZ2 hZ1)
      (top_le_top h0 S.nonneg S.le_top S.top_pos hZ1 hZ2)
  have hw : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => (μ i / μ j) ^ (n : ℕ))
      (partitionFunction g haar β (slab n l) / μ j ^ (n : ℕ)) := fun n hn => by
    simp_rw [div_pow]
    exact (hs n hn).div_const _
  have hbd : ∀ n : ℕ+, 2 ≤ (n : ℕ) → 3 * (l : ℕ) ≤ 4 * (n : ℕ) →
      partitionFunction g haar β (slab n l) / μ j ^ (n : ℕ) ≤ 1 + r ^ (n : ℕ) := fun n _ h3 => by
    rw [div_le_iff₀ (by positivity), ← htop]
    exact hS n h3
  refine ⟨ι, b, fun i => μ i / μ j, j, μ j, hj0, ⟨fun i => ?_, fun i => div_nonneg (h0 i) hj0.le,
    div_self hj0.ne', one_pos, fun i hi => ?_, hr0, hr1⟩, hw, hbd⟩
  · show (((μ j)⁻¹ : ℝ) : ℂ) • (Tr g l hβ (b i)) = _
    rw [hb i, smul_smul]
    congr 1
    push_cast; ring
  · classical
    have hn2 : 2 ≤ ((2 * l : ℕ+) : ℕ) := by
      have := l.pos; rw [PNat.mul_coe]; show 2 ≤ 2 * (l : ℕ); omega
    have hn3 : 3 * (l : ℕ) ≤ 4 * ((2 * l : ℕ+) : ℕ) := by
      rw [PNat.mul_coe]; show 3 * (l : ℕ) ≤ 4 * (2 * (l : ℕ)); omega
    have h1 := (sum_le_hasSum {j, i} (fun k _ => pow_nonneg (div_nonneg (h0 k) hj0.le) _)
      (hw _ hn2)).trans (hbd _ hn2 hn3)
    rw [Finset.sum_pair (Ne.symm hi), div_self hj0.ne', one_pow] at h1
    rw [mul_one]
    exact le_of_pow_le_pow_left₀ (by omega : ((2 * l : ℕ+) : ℕ) ≠ 0) hr0 (by linarith)

/-! ## The pair observable -/

section Pair
variable {m : ℕ} (F : SlabObs (toUGroup g) (Sl l) m → ℂ)

/-- `F♯ ⊠ 1 ⊠ F`, with `s + 1` empty layers between the two factors. -/
def pairObs (s : ℕ) : SlabObs (toUGroup g) (Sl l) (m + ((s + (m + 1)) + 1)) → ℂ :=
  prodObsC ((starRingEnd ℂ ∘ F) ∘ thetaObs) (prodObsC (fun _ : SlabObs _ _ s => 1) F)

variable {F} {C : ℝ} (hF : Measurable F) (hC : ∀ x, ‖F x‖ ≤ C)

include hF in
theorem measurable_pairObs (s : ℕ) : Measurable (pairObs F s) :=
  measurable_prodObsC ((Complex.continuous_conj.measurable.comp hF).comp (measurable_thetaObs m))
    (measurable_prodObsC measurable_const hF)

include hC in
theorem norm_pairObs_le (s : ℕ) : ∀ x, ‖pairObs F s x‖ ≤ C * (1 * C) :=
  norm_prodObsC_le (norm_reflect_le hC) (norm_prodObsC_le (fun _ => by simp) hC)

theorem slabOpC_pairObs {β : ℝ} (hβ : 0 ≤ β) (s : ℕ) :
    slabOpC hβ (measurable_pairObs hF s) (norm_pairObs_le hC s) =
      (slabOpC hβ hF hC).adjoint * Tr g l hβ ^ (s + 1) * slabOpC hβ hF hC := by
  rw [← slabOpC_reflect hβ hF hC, ← slabOpC_one hβ s, mul_assoc]
  have h1 := slabOpC_comp hβ (measurable_const : Measurable fun _ : SlabObs (toUGroup g) (Sl l) s =>
    (1 : ℂ)) hF (C := 1) (fun _ => by simp) hC
  have h2 := slabOpC_comp hβ ((Complex.continuous_conj.measurable.comp hF).comp
    (measurable_thetaObs m)) (measurable_prodObsC (measurable_const : Measurable
      fun _ : SlabObs (toUGroup g) (Sl l) s => (1 : ℂ)) hF) (norm_reflect_le hC)
      (norm_prodObsC_le (C := 1) (fun _ => by simp) hC)
  rw [← h1] at h2
  exact h2.symm

theorem pairObs_read (s : ℕ) (a : ZMod l.val) (V : Configuration g l) :
    pairObs F s (read _ a V) =
      conj (F (read m (-a - ((m + 1 : ℕ) : ZMod l.val)) (timeMirrorLinks V))) *
        F (read m (a + ((m + 1 : ℕ) : ZMod l.val) + ((s + 1 : ℕ) : ZMod l.val)) V) := by
  rw [read_mirror, show -(-a - ((m + 1 : ℕ) : ZMod l.val)) - ((m + 1 : ℕ) : ZMod l.val) = a by ring]
  show conj (F (thetaObs (splitL (read _ a V)))) * (1 * F (splitR (splitR (read _ a V)))) = _
  rw [one_mul, splitL_read, splitR_read, splitR_read]

/-- **The reflected pair of a window observable is `Tr(T^{l-S-2J} A† T^S A)`.** -/
theorem hasSum_trace_pair {β : ℝ} (hβ : 0 ≤ β) {S u : ℕ} (hS : 1 ≤ S) (hu : 1 ≤ u)
    (hl : l.val = u + (S + 2 * (m + 1))) {a a' : ZMod l.val} (ha : a + a' = (S : ℕ))
    {ι : Type*} (b : HilbertBasis ι ℂ (Slice g l)) :
    HasSum (fun i => ⟪b i, (Tr g l hβ ^ u * (slabOpC hβ hF hC).adjoint * Tr g l hβ ^ S *
        slabOpC hβ hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * ∫ V, conj (F (read m a (timeMirrorLinks V))) * F (read m a' V)
        ∂wilsonLaw g l β haar) := by
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, u = r + 1 := ⟨u - 1, by omega⟩
  have h := hasSum_trace_read haar hβ (r := r) (m := m + ((s + (m + 1)) + 1)) (by omega)
    (measurable_pairObs hF s) (norm_pairObs_le hC s) (-a - ((m + 1 : ℕ) : ZMod l.val)) b
  rw [slabOpC_pairObs hF hC hβ] at h
  have e : ∀ V : Configuration g l, pairObs F s (read _ (-a - ((m + 1 : ℕ) : ZMod l.val)) V) =
      conj (F (read m a (timeMirrorLinks V))) * F (read m a' V) := fun V => by
    rw [pairObs_read, show -(-a - ((m + 1 : ℕ) : ZMod l.val)) - ((m + 1 : ℕ) : ZMod l.val) = a
      by ring, show -a - ((m + 1 : ℕ) : ZMod l.val) + ((m + 1 : ℕ) : ZMod l.val) +
        ((s + 1 : ℕ) : ZMod l.val) = a' by rw [← ha]; ring]
  simp_rw [e] at h
  exact h

end Pair

/-! ## The inequality -/

/-- `conj W(Θ V) · W(V shifted by S)`. -/
def refl2 (W : Configuration g l → ℂ) (S : ZMod l.val) (V : Configuration g l) : ℂ :=
  conj (W (timeMirrorLinks V)) * W (translate (timeStep l S) V)

theorem translate_translate (a b : Site l) (V : Configuration g l) :
    translate a (translate b V) = translate (a + b) V := by
  funext e; simp [translate, add_assoc]

theorem smul_word {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T A : E →L[ℂ] E) (c d : ℝ) (u S : ℕ) :
    ((c : ℂ) • T) ^ u * ((d : ℂ) • A).adjoint * ((c : ℂ) • T) ^ S * ((d : ℂ) • A) =
      ((c ^ (u + S) * d ^ 2 : ℝ) : ℂ) • (T ^ u * A.adjoint * T ^ S * A) := by
  have h : ((d : ℂ) • A).adjoint = (d : ℂ) • A.adjoint := by
    rw [map_smulₛₗ]; simp
  rw [h, smul_pow, smul_pow]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  push_cast; ring

theorem inner_smul_word {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T A : E →L[ℂ] E) (c : ℝ) {u S J L : ℕ} (h : u + S + 2 * J = L) (x : E) :
    ⟪x, (((c : ℂ) • T) ^ u * (((c ^ J : ℝ) : ℂ) • A).adjoint * ((c : ℂ) • T) ^ S *
      (((c ^ J : ℝ) : ℂ) • A)) x⟫_ℂ =
      ((c ^ L : ℝ) : ℂ) * ⟪x, (T ^ u * A.adjoint * T ^ S * A) x⟫_ℂ := by
  rw [smul_word, smul_apply, inner_smul_right]
  congr 3
  rw [← pow_mul, ← pow_add]; congr 1; omega

theorem inner_smul_word₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T A : E →L[ℂ] E) (c : ℝ) {u J L : ℕ} (h : u + J = L) (x : E) :
    ⟪x, (((c : ℂ) • T) ^ u * (((c ^ J : ℝ) : ℂ) • A)) x⟫_ℂ =
      ((c ^ L : ℝ) : ℂ) * ⟪x, (T ^ u * A) x⟫_ℂ := by
  rw [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul, smul_apply, inner_smul_right]
  congr 1
  rw [← h]; push_cast; ring

/-- `paired_sub_single_le` before normalization: `L` is the period, `J` the width of `A`. -/
theorem paired_scaled {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {b : HilbertBasis ι ℂ E} {T : E →L[ℂ] E} {w : ι → ℝ} {i₀ : ι} {ρ μ : ℝ}
    (hK : Gapped b (((μ⁻¹ : ℝ) : ℂ) • T) w i₀ 1 ρ) (A : E →L[ℂ] E) {L J S D u v : ℕ}
    (hDS : D ≤ S) (hL : L = u + v + 2 * S + 4 * J)
    (hs : Summable fun i => w i ^ (L - 2 * J)) {Z θ : ℝ}
    (hZ : HasSum (fun i => w i ^ L) (Z / μ ^ L)) (hθ : Z / μ ^ L ≤ 1 + θ)
    (hθJ : ∑' i, w i ^ (L - J) ≤ 1 + θ) (hθ1 : θ ≤ 1) {PS PD e M : ℂ}
    (hS : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - S) * A.adjoint * T ^ S * A) (b i)⟫_ℂ) (Z * PS))
    (hD : HasSum (fun i => ⟪b i, (T ^ (L - 2 * J - D) * A.adjoint * T ^ D * A) (b i)⟫_ℂ) (Z * PD))
    (he : HasSum (fun i => ⟪b i, (T ^ (L - J) * A) (b i)⟫_ℂ) (Z * e))
    (hM : HasSum (fun i => ⟪b i, (T ^ u * (A.adjoint * T ^ S * A).adjoint * T ^ v *
      (A.adjoint * T ^ S * A)) (b i)⟫_ℂ) (Z * M)) :
    ‖PS - star e * e‖ ≤ ρ ^ (S - D) * ‖PD‖ + (4 * √θ * ‖PD‖ + √θ * √‖M‖) := by
  have hc : ∀ x : ℂ, ((μ⁻¹ ^ L : ℝ) : ℂ) * ((Z : ℂ) * x) = ((Z / μ ^ L : ℝ) : ℂ) * x := fun x => by
    push_cast; rw [inv_pow]; ring
  have e1 : (((μ⁻¹ ^ J : ℝ) : ℂ) • A).adjoint * (((μ⁻¹ : ℝ) : ℂ) • T) ^ S *
      (((μ⁻¹ ^ J : ℝ) : ℂ) • A) =
        ((μ⁻¹ ^ (S + 2 * J) : ℝ) : ℂ) • (A.adjoint * T ^ S * A) := by
    have := smul_word T A μ⁻¹ (μ⁻¹ ^ J) 0 S
    simp only [pow_zero, one_mul, zero_add] at this
    rw [this]
    congr 2
    rw [← pow_mul, ← pow_add]; congr 1; omega
  refine paired_sub_single_le hK (((μ⁻¹ ^ J : ℝ) : ℂ) • A) (n := L - 2 * J) (J := J) (u := u)
    (v := v) (Z := Z / μ ^ L) hDS (by omega) (by omega) hs
    (by rwa [show L - 2 * J + 2 * J = L by omega]) hθ
    (by rwa [show L - 2 * J + J = L - J by omega]) hθ1 ?_ ?_ ?_ ?_
  · exact (hS.mul_left _).cast' (fun i => inner_smul_word T A _ (by omega) _) (hc _).symm
  · exact (hD.mul_left _).cast' (fun i => inner_smul_word T A _ (by omega) _) (hc _).symm
  · rw [show L - 2 * J + J = L - J by omega]
    exact (he.mul_left _).cast' (fun i => inner_smul_word₁ T A _ (by omega) _) (hc _).symm
  · refine (hM.mul_left _).cast' (fun i => ?_) (hc _).symm
    rw [← inner_adjoint_word hK, e1]
    exact inner_smul_word T _ _ (by omega) _

section Window
variable {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
  (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ}
  (hW : ∀ V, W V = F (read m 0 V)) {ι : Type*} (b : HilbertBasis ι ℂ (Slice g l))

include hW in
theorem window_translate (c : ZMod l.val) (V : Configuration g l) :
    W (translate (timeStep l c) V) = F (read m c V) := by
  rw [hW, read_translate, zero_add]

include hW in
theorem trace_one (hl : m + 2 ≤ l.val) :
    HasSum (fun i => ⟪b i, (Tr g l hβ ^ (l.val - (m + 1)) * slabOpC hβ hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * ∫ V, W V ∂wilsonLaw g l β haar) := by
  obtain ⟨r, hr⟩ : ∃ r, l.val = r + (m + 2) := ⟨l.val - (m + 2), by omega⟩
  have h := hasSum_trace_read haar hβ hr hF hC 0 b
  simp_rw [← hW] at h
  rw [show l.val - (m + 1) = r + 1 by omega]
  exact h

include hW in
theorem trace_refl2 {S u : ℕ} (hS : 1 ≤ S) (hu : 1 ≤ u) (hl : l.val = u + (S + 2 * (m + 1))) :
    HasSum (fun i => ⟪b i, (Tr g l hβ ^ u * (slabOpC hβ hF hC).adjoint * Tr g l hβ ^ S *
        slabOpC hβ hF hC) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * ∫ V, refl2 W (S : ℕ) V ∂wilsonLaw g l β haar) := by
  have h := hasSum_trace_pair haar hF hC hβ hS hu hl (a := 0) (a' := (S : ℕ)) (zero_add _) b
  have e : ∀ V, conj (F (read m 0 (timeMirrorLinks V))) * F (read m (S : ℕ) V) =
      refl2 W (S : ℕ) V := fun V => by rw [refl2, hW, window_translate hW]
  simp_rw [e] at h
  exact h

include hW in
theorem pairObs_eq_refl2 (s : ℕ) (c : ZMod l.val) (V : Configuration g l) :
    pairObs F s (read _ (c - ((m + 1 : ℕ) : ZMod l.val)) V) =
      refl2 W ((s + 1 : ℕ) : ZMod l.val) (translate (timeStep l c) V) := by
  rw [show c - ((m + 1 : ℕ) : ZMod l.val) = -((m + 1 : ℕ) : ZMod l.val) + c by ring,
    ← read_translate, pairObs_read, refl2, hW, window_translate hW, neg_neg, sub_self,
    neg_add_cancel, zero_add]

include hW in
theorem trace_four {s u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hl : l.val = u + v + 2 * (s + 1) + 4 * (m + 1)) {a a' : ZMod l.val}
    (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val)) :
    HasSum (fun i => ⟪b i, (Tr g l hβ ^ u *
        ((slabOpC hβ hF hC).adjoint * Tr g l hβ ^ (s + 1) * slabOpC hβ hF hC).adjoint *
        Tr g l hβ ^ v *
        ((slabOpC hβ hF hC).adjoint * Tr g l hβ ^ (s + 1) * slabOpC hβ hF hC)) (b i)⟫_ℂ)
      ((Zl g l haar β : ℂ) * ∫ V,
        conj (refl2 W ((s + 1 : ℕ) : ZMod l.val) (translate (timeStep l a) (timeMirrorLinks V))) *
          refl2 W ((s + 1 : ℕ) : ZMod l.val) (translate (timeStep l a') V)
            ∂wilsonLaw g l β haar) := by
  have h := hasSum_trace_pair haar (measurable_pairObs hF s) (norm_pairObs_le hC s) hβ hv hu
    (by omega) (a := a - ((m + 1 : ℕ) : ZMod l.val)) (a' := a' - ((m + 1 : ℕ) : ZMod l.val))
    (by rw [show a - ((m + 1 : ℕ) : ZMod l.val) + (a' - ((m + 1 : ℕ) : ZMod l.val)) =
          a + a' - 2 * ((m + 1 : ℕ) : ZMod l.val) by ring, ha]
        push_cast; ring) b
  rw [slabOpC_pairObs hF hC hβ] at h
  simp_rw [pairObs_eq_refl2 hW] at h
  exact h

end Window

/-- **Clustering of Wilson moments.** `W` reads the window `0, …, m + 1` of a torus of side `l`
whose transfer ratio is `ρ`; `S ≥ D` are time distances. The last moment is the reflected pair at
distance `S`, paired again with its own reflection on the same torus. -/
theorem moment_clustering {β ρ θ : ℝ} (hβ : 0 ≤ β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hG : LatticeGap g haar β l ρ) {m : ℕ} {F : SlabObs (toUGroup g) (Sl l) m → ℂ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ x, ‖F x‖ ≤ C) {W : Configuration g l → ℂ}
    (hW : ∀ V, W V = F (read m 0 V)) {S D u v : ℕ} (hD : 1 ≤ D) (hDS : D ≤ S) (hu : 1 ≤ u)
    (hv : 1 ≤ v) (hl : l.val = u + v + 2 * S + 4 * (m + 1)) {a a' : ZMod l.val}
    (ha : a + a' = ((v + 2 * (m + 1) : ℕ) : ZMod l.val))
    (hθ : ρ ^ (l.val - (m + 1)) ≤ θ) (hθ1 : θ ≤ 1) :
    ‖∫ V, refl2 W (S : ℕ) V ∂wilsonLaw g l β haar -
        star (∫ V, W V ∂wilsonLaw g l β haar) * ∫ V, W V ∂wilsonLaw g l β haar‖ ≤
      ρ ^ (S - D) * ‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ +
        (4 * √θ * ‖∫ V, refl2 W (D : ℕ) V ∂wilsonLaw g l β haar‖ +
          √θ * √‖∫ V, conj (refl2 W (S : ℕ) (translate (timeStep l a) (timeMirrorLinks V))) *
            refl2 W (S : ℕ) (translate (timeStep l a') V) ∂wilsonLaw g l β haar‖) := by
  obtain ⟨ι, b, w, i₀, μ, hμ, hK, hsum, hbd⟩ := exists_gapped haar hβ hρ0 hρ1 hG
  obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
  have hZl := hsum l (by omega)
  have hZb := hbd l (by omega) (by omega)
  rw [slab_self l] at hZl hZb
  have pn : ∀ {q : ℕ}, 0 < q → ∃ n : ℕ+, (n : ℕ) = q := fun h => ⟨⟨_, h⟩, rfl⟩
  obtain ⟨n1, hn1⟩ := pn (show 0 < l.val - 2 * (m + 1) by omega)
  obtain ⟨n2, hn2⟩ := pn (show 0 < l.val - (m + 1) by omega)
  have s1 := (hsum n1 (by omega)).summable
  have s2 := (hsum n2 (by omega)).tsum_eq
  have b2 := hbd n2 (by omega) (by omega)
  rw [← s2] at b2
  rw [hn1] at s1
  rw [hn2] at b2
  have r1 : ρ ^ l.val ≤ θ := (pow_le_pow_of_le_one hρ0 hρ1 (Nat.sub_le _ _)).trans hθ
  have p1 := trace_refl2 haar hβ hF hC hW b (S := s + 1) (u := l.val - 2 * (m + 1) - (s + 1))
    (by omega) (by omega) (by omega)
  have p2 := trace_refl2 haar hβ hF hC hW b (S := D) (u := l.val - 2 * (m + 1) - D)
    hD (by omega) (by omega)
  have p3 := trace_one haar hβ hF hC hW b (by omega)
  have p4 := trace_four haar hβ hF hC hW b hu hv hl ha
  exact paired_scaled hK (slabOpC hβ hF hC) (L := l.val) hDS hl s1 hZl
    (hZb.trans (by linarith)) (b2.trans (by linarith)) hθ1 p1 p2 p3 p4

end YangMills.Transfer

#print axioms YangMills.Transfer.moment_clustering
