import MassGap.LocalClauseTorus

/-! # One torus: light states in every sector, and the moments settle

**The mass gap is not proved.** `Z` is a finite abelian group in the centre of the gauge group.

* `light_of_box`: if the sum over all twists by `Z` is close to one state on one box, then every electric sector of the large torus has one state that carries almost all of its trace;
* `smear_settle_twist`: then the reflected moments of the smeared words settle. All slices are kept, so nothing is lost and no rare event is used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalClause
open MeasureTheory Finset Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.Defect YangMills.BridgeOp YangMills.LocalBox YangMills.Ultra Clustering
open YangMills.CoverSeed (wgt zeroClass)
open YangMills.CoverSeed.Neutral (coarse thr)
open YangMills.CoverSeed.LocalClause (sector electric_light_of_box)
open scoped InnerProductSpace ComplexConjugate

variable {g : GaugeGroup} {A : Type} [AddCommGroup A] (Z : Centre A g.image)

section Light
variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ}

/-- **The twisted partition functions are traces of the transfer operator of the construction**, times the shifts. -/
theorem trace_box (hβ : 0 ≤ β) {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {ι : Type} (b : HilbertBasis ι ℂ (SliceHilbertG (toUGroup g) S)) {μ : ι → ℝ} {χ : ι → AddChar (Fin 3 → A) ℂ}
    (hb : ∀ i, block (G := toUGroup g) (S := S) hβ MeasurableSet.univ (b i) = (μ i : ℂ) • b i) (hχ : ∀ i k, shiftC (Z.map (imageEquiv g)) k (b i) = χ i k • b i)
    {L : Axis → ℕ+} (hL : Sd L 0 = S) (h2 : 2 ≤ (L 0).val) {φ : Directions → A} (hφ : magOf φ = 0) :
    HasSum (fun i => χ i (elOf φ) * ((μ i ^ (L 0).val : ℝ) : ℂ)) ((twPart Z haar β φ L : ℝ) : ℂ) := by
  subst hL
  rw [twPart_cut, hφ]
  refine hasSum_twisted (Z.map (imageEquiv g)) hβ 0 b (m := 1) (fun i => ?_) hχ (one_mul _) h2 (elOf φ)
  rw [pow_one, ← block_univ (Z.map (imageEquiv g)) hβ]; exact hb i

/-- The flux with a given electric part. -/
def inE (k : Fin 3 → A) : Directions → A := fun p => if h : p.val.2 ≠ 0 ∧ p.val.1 = 0 then k (p.val.2.pred h.1) else 0

theorem elOf_inE (k : Fin 3 → A) : elOf (inE k) = k := funext fun m => by
  show inE k ⟨(0, m.succ), _⟩ = k m
  unfold inE
  rw [dif_pos ⟨Fin.succ_ne_zero m, rfl⟩]; rfl

variable [Fintype A]

theorem inE_mem (k : Fin 3 → A) : inE k ∈ thr (⊤ : AddSubgroup A) 0 :=
  ⟨fun _ hp => dif_neg fun h => hp (Or.inl h.2), fun _ => AddSubgroup.mem_top _⟩

theorem mag_thr {k : Directions → A} (hk : k ∈ thr (⊤ : AddSubgroup A) 0) : magOf k = 0 := funext fun _ =>
  hk.1 _ fun h => h.elim (Fin.succ_ne_zero _) (Fin.succ_ne_zero _)

include haar in
/-- The powers of the eigenvalues are summable. -/
theorem summable_block (hβ : 0 ≤ β) {l : ℕ+} {ι : Type} (b : HilbertBasis ι ℂ (Slice g l)) {μ : ι → ℝ} {χ : ι → AddChar (Fin 3 → A) ℂ}
    (hb : ∀ i, block (G := toUGroup g) hβ MeasurableSet.univ (b i) = (μ i : ℂ) • b i) (hχ : ∀ i k, shiftC (Z.map (imageEquiv g)) k (b i) = χ i k • b i) {t : ℕ} (ht : 2 ≤ t) :
    Summable fun i => μ i ^ t := by
  obtain ⟨t', rfl⟩ : ∃ t' : ℕ+, t'.val = t := ⟨⟨t, by omega⟩, rfl⟩
  have h := trace_box Z haar hβ b hb hχ (L := update (fun _ => l) 0 t') (funext fun k => by simp only [Sd, update_of_ne (Fin.succAbove_ne 0 k)]) (by rw [update_self]; exact ht)
    (φ := 0) rfl
  simp only [map_zero, AddChar.map_zero_eq_one, one_mul, update_self] at h
  exact (Complex.hasSum_ofReal.1 h).summable

open Classical in
/-- **A light state in each electric sector of the large torus**, from one good box for the sum over all twists. -/
theorem light_of_box (hβ : 0 ≤ β) {L n : ℕ} (hL : 256 ≤ L) (seed : Syl.A4 (zeroClass (coarse (⊤ : AddSubgroup A) (twZ Z haar β))) L (2 * L) (2 * L) (2 * L) ≤ 0.05)
    (hn : 2 * L ≤ n) (large : 2 * Real.exp (-((n : ℝ) / (100 * L))) ≤ 1 / 20) {l : ℕ+} (hl : l.val = 4 * n) {ι : Type} (b : HilbertBasis ι ℂ (Slice g l)) {μ : ι → ℝ}
    {χ : ι → AddChar (Fin 3 → A) ℂ} (m0 : ∀ i, 0 ≤ μ i) (hb : ∀ i, block (G := toUGroup g) hβ MeasurableSet.univ (b i) = (μ i : ℂ) • b i)
    (hχ : ∀ i k, shiftC (Z.map (imageEquiv g)) k (b i) = χ i k • b i) (i : ι) :
    ∃ j, χ j = χ i ∧ 0 < μ j ∧ (∑' k, if χ k = χ i then μ k ^ l.val else 0) ≤ (1 + 8 * Real.exp (-((n : ℝ) / (100 * L)))) * μ j ^ l.val := by
  have p2 : ∀ (t : ℕ) i, (μ i ^ 2) ^ t = μ i ^ (2 * t) := fun t i => (pow_mul _ _ _).symm
  let χ' : ι → AddChar (Directions → A) ℂ := fun i => (χ i).compAddMonoidHom elOf
  obtain ⟨j, hj, -, jp, H⟩ := electric_light_of_box (Z := twZ Z haar β) (lo := 2) (twisted Z haar hβ (by omega)) le_rfl (covariant Z haar) hL (by omega) seed hn large
    (μ := fun i => μ i ^ 2) (χ := χ') (fun i => sq_nonneg _) (fun t ht => by simp_rw [p2]; exact summable_block Z haar hβ b hb hχ (by omega)) (fun t ht k hk => by
      have t1 : 1 ≤ t := by omega
      rw [wgt_twZ]
      have s0 := side_update (fun _ : Axis => 2 * n) 0 t1
      have h := trace_box Z haar hβ b hb hχ (L := sidesOf (update (fun _ => 2 * n) 0 t)) (funext fun k => by
          rw [sd_update]
          show ((Nat.toPNat' (2 * (2 * n)) : ℕ+) : ℕ) = l.val
          rw [Nat.toPNat'_coe, if_pos (by omega), hl]; ring) (by rw [s0]; omega) (mag_thr hk)
      rw [s0] at h
      simp_rw [p2]
      exact h) (χ' i)
  have mem : ∀ k, k ∈ sector χ' (χ' i) ↔ χ k = χ i := fun k => by
    constructor
    · intro h
      refine DFunLike.ext _ _ fun x => ?_
      have := h (inE x) (inE_mem x)
      simp only [χ', AddChar.compAddMonoidHom_apply, elOf_inE] at this
      exact this
    · intro h x _
      simp only [χ', AddChar.compAddMonoidHom_apply, h]
  refine ⟨j, (mem j).1 hj, lt_of_le_of_ne (m0 j) fun h => by rw [← h] at jp; simp at jp, ?_⟩
  have e : (∑' k, if χ k = χ i then μ k ^ l.val else 0) = ∑' k : sector χ' (χ' i), (μ k ^ 2) ^ (2 * n) := by
    rw [tsum_subtype (sector χ' (χ' i)) fun k => (μ k ^ 2) ^ (2 * n)]
    refine tsum_congr fun k => ?_
    by_cases h : χ k = χ i
    · rw [if_pos h, Set.indicator_of_mem ((mem k).2 h), p2, hl]; congr 1; ring
    · rw [if_neg h, Set.indicator_of_notMem fun h' => h ((mem k).1 h')]
  rw [e]
  refine H.trans (le_of_eq ?_)
  rw [p2, hl]; congr 2; ring

end Light

/-! ## The moments settle -/

section Settle
variable {C : WilsonFamily g} {N p : ℕ} [Fintype A]

attribute [local irreducible] block cutOp

theorem part_univ {l : ℕ+} (haar : Measure g.image) (β : ℝ) (f : Configuration g l → ℂ) : part haar β Set.univ f = ∫ V, f V ∂wilsonLaw g l β haar := by
  unfold part
  rw [show allIn (g := g) (l := l) Set.univ = Set.univ from Set.eq_univ_of_forall fun V t => Set.mem_univ _, Measure.restrict_univ]

open Classical in
set_option maxHeartbeats 2000000 in
/-- **The moments settle on one torus**, if every electric sector has a light state. -/
theorem smear_settle_twist (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p) {r : ℝ} (hr : 0 < r)
    (light : haveI := C.probability
      ∀ {ι : Type} (b : HilbertBasis ι ℂ (Slice g (side C N p))) {μ : ι → ℝ} {χ : ι → AddChar (Fin 3 → A) ℂ}, (∀ i, 0 ≤ μ i) →
      (∀ i, block (G := toUGroup g) hβ MeasurableSet.univ (b i) = (μ i : ℂ) • b i) → (∀ i k, shiftC (Z.map (imageEquiv g)) k (b i) = χ i k • b i) →
      ∀ i, ∃ j, χ j = χ i ∧ 0 < μ j ∧ (∑' k, if χ k = χ i then μ k ^ (side C N p).val else 0) ≤ (1 + Real.exp (-(r * C.mesh N)) ^ (side C N p).val) * μ j ^ (side C N p).val)
    {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (inv : ∀ i x k U, C.insertion N p (v i) x (turn Z k U) = C.insertion N p (v i) x U)
    (lv : ∀ i, LawsAt C star' N p (v i)) (lq : ∀ i, LawsAt C star' N p (pairTokens star' v i))
    {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {s s' c R₁ R₂ R₃ R₂' R₃' : ℕ} (hs : 1 ≤ s) (hss : s ≤ s')
    (hg : PosTime (lateTest (pairTest f hf s) c)) (hg' : PosTime (lateTest (pairTest f hf s') c))
    (h1 : Inside f R₁) (h2 : Inside (pairTest f hf s) R₂) (h3 : Inside (lateTest (pairTest f hf s) c) R₃)
    (h2' : Inside (pairTest f hf s') R₂') (h3' : Inside (lateTest (pairTest f hf s') c) R₃') (hc : R₁ + 1 ≤ c)
    (p1 : 2 * (R₁ + s') ≤ (C.period p : ℕ)) (p2 : 2 * (R₂ + c) ≤ (C.period p : ℕ)) (p3 : 2 * (R₃ + 1) ≤ (C.period p : ℕ))
    (p2' : 2 * (R₂' + c) ≤ (C.period p : ℕ)) (p3' : 2 * (R₃' + 1) ≤ (C.period p : ℕ))
    (p4 : 2 * c + 2 * s' + 2 * R₁ + 5 ≤ (C.period p : ℕ))
    {k : ℕ} (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {ε : ℝ} (hε : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i))
    (k1 : k ≤ ε * (C.denominator N : ℕ)) (k2 : k ≤ (C.denominator N : ℕ)) :
    ‖C.smear N p (pairTokens star' v) (pairTest f hf s) - C.smear N p (pairTokens star' v) (pairTest f hf s')‖ ≤
      (2 * Real.exp (-(r * ((s : ℝ) - 1))) + 8 * √(Real.exp (-(r * (C.period p : ℕ))))) * ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ +
        √(Real.exp (-(r * (C.period p : ℕ)))) * (Fintype.card (AddChar (Fin 3 → A) ℂ) *
          (√‖C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s) c) hg 1)‖ +
            √‖C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s') c) hg' 1)‖)) := by
  haveI := C.probability; haveI := C.invariantHaar
  have hD := (C.denominator N).pos
  obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = (R₁ + 1) * (C.denominator N : ℕ) :=
    ⟨(R₁ + 1) * (C.denominator N : ℕ) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hD)⟩
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, 2 * c + 1 = v₀ + 2 * (R₁ + 1) := ⟨2 * c + 1 - 2 * (R₁ + 1), by omega⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, (C.period p : ℕ) = u₀ + (2 * c + 1) + 2 * s + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s + 2 * (R₁ + 1)), by omega⟩
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, (C.period p : ℕ) = u₁ + (2 * c + 1) + 2 * s' + 2 * (R₁ + 1) :=
    ⟨(C.period p : ℕ) - ((2 * c + 1) + 2 * s' + 2 * (R₁ + 1)), by omega⟩
  have hside : (side C N p).val = C.period p * C.denominator N := PNat.mul_coe _ _
  have hle : (R₁ + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.mul_le_mul_right _ (by omega)
  have cw := continuous_word (N := N) (p := p) reg v f
  obtain ⟨F, K, hF, hK, hW, hI⟩ := window_turn Z m' cw
    (word_local hk (ε := ε) (R := R₁) (fun z hz i => ⟨hε z hz i, (abs_lt.1 (h1 z hz i)).2⟩) k1 k2 hle hm') fun k U => word_turn Z inv f k U
  have hmesh := mesh_pos (C := C) (N := N)
  have ρ1 : Real.exp (-(r * C.mesh N)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hr hmesh).le)
  have two : ∀ {u : ℕ}, 2 * 1 ≤ u → 2 ≤ u * (C.denominator N : ℕ) := fun h => (by omega : 2 ≤ _).trans (Nat.le_mul_of_pos_right _ hD)
  have mul1 := mesh_mul (C := C) (N := N) 1
  push_cast at mul1
  rw [one_mul] at mul1
  have aa : ((c * C.denominator N : ℕ) : ZMod (side C N p).val) + (((c + 1) * C.denominator N : ℕ) : ZMod (side C N p).val) =
      ((v₀ * C.denominator N + 2 * (m' + 1) : ℕ) : ZMod (side C N p).val) := by
    rw [hm', ← Nat.cast_add]
    congr 1
    calc c * (C.denominator N : ℕ) + (c + 1) * C.denominator N = (2 * c + 1) * C.denominator N := by ring
      _ = _ := by rw [hv₀]; ring
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = Real.exp (-(r * (C.period p : ℕ))) := by
    rw [← Real.exp_nat_mul, hside, Nat.cast_mul]
    congr 1
    linear_combination (-(r * ((C.period p : ℕ) : ℝ))) * mul1
  have e1 : (side C N p).val = u₀ * C.denominator N + v₀ * C.denominator N + 2 * (s * C.denominator N) + 4 * (m' + 1) := by rw [hm', hside, hu₀, hv₀]; ring
  have e2 : (side C N p).val = u₁ * C.denominator N + v₀ * C.denominator N + 2 * (s' * C.denominator N) + 4 * (m' + 1) := by rw [hm', hside, hu₁, hv₀]; ring
  have q1 : 2 ≤ u₀ * (C.denominator N : ℕ) := two (by omega)
  have q2 : 2 ≤ u₁ * (C.denominator N : ℕ) := two (by omega)
  have q3 : 1 ≤ v₀ * (C.denominator N : ℕ) := Nat.mul_pos (by omega) hD
  have q4 : 1 * (C.denominator N : ℕ) ≤ s * C.denominator N := Nat.mul_le_mul_right _ hs
  have q5 : s * (C.denominator N : ℕ) ≤ s' * C.denominator N := Nat.mul_le_mul_right _ hss
  have q6 : 1 ≤ 1 * (C.denominator N : ℕ) := by omega
  -- the joint eigenbasis
  obtain ⟨T, hT⟩ : ∃ T, T = block (G := toUGroup g) (S := Sl (side C N p)) hβ MeasurableSet.univ := ⟨_, rfl⟩
  have Tp : T.IsPositive := hT ▸ block_isPositive hβ _
  obtain ⟨ι, b, μ, χ, m0, hb, hχ⟩ := exists_joint_basis (rep_shiftC (S := Sl (side C N p)) (Z.map (imageEquiv g))) T (hT ▸ block_isCompact hβ _) Tp
    fun k => by rw [hT, block_univ (Z.map (imageEquiv g)) hβ]; exact shiftC_comm _ hβ 0 k
  have hb' := hb
  rw [hT] at hb'
  have pu : ∀ f : Configuration g (side C N p) → ℂ, part C.haar (C.beta N p) Set.univ f = ∫ V, f V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := part_univ _ _
  have Zp : 0 < Zl g (side C N p) C.haar (C.beta N p) := partitionFunction_pos C.haar hβ _
  have hZ : HasSum (fun i => μ i ^ (side C N p).val) (Zl g (side C N p) C.haar (C.beta N p)) := by
    have h := hasSum_block_pow C.haar hβ MeasurableSet.univ (by omega) b hb'
    have : mass C.haar (C.beta N p) (Set.univ : Set (SConfigG (toUGroup g) (Sl (side C N p)))) = 1 := by
      haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
      unfold Defect.mass
      rw [show allIn (g := g) (l := side C N p) Set.univ = Set.univ from Set.eq_univ_of_forall fun V t => Set.mem_univ _, probReal_univ]
    rwa [this, mul_one] at h
  have r2 : ∀ {S u : ℕ}, 1 ≤ S → 2 ≤ u → (side C N p).val = u + (S + 2 * (m' + 1)) → _ := fun {S u} a1 a2 a3 =>
    trace_refl2_cut C.haar hβ MeasurableSet.univ hF hK hW b hb' (S := S) (u := u) a1 a2 a3
  have t1 := r2 (S := s * C.denominator N) (u := (side C N p).val - 2 * (m' + 1) - s * C.denominator N) (by omega) (by omega) (by omega)
  have t2 := r2 (S := s' * C.denominator N) (u := (side C N p).val - 2 * (m' + 1) - s' * C.denominator N) (by omega) (by omega) (by omega)
  have t3 := r2 (S := 1 * C.denominator N) (u := (side C N p).val - 2 * (m' + 1) - 1 * C.denominator N) (by omega) (by omega) (by omega)
  have t4 := trace_one_cut C.haar hβ MeasurableSet.univ hF hK hW b hb' (by omega)
  have t5 := trace_four_cut C.haar hβ MeasurableSet.univ hF hK hW b hb' (by omega) q1 q3 e1 aa
  have t6 := trace_four_cut C.haar hβ MeasurableSet.univ hF hK hW b hb' (by omega) q2 q3 e2 aa
  rw [pu, ← hT] at t1 t2 t3 t4 t5 t6
  have h := sector_settle (b := b) (T := T) (B := cutOp hβ MeasurableSet.univ hF hK) hb m0 (fun x y => Tp.isSymmetric x y) (fun x => Tp.re_inner_nonneg_right x)
    (proj (shiftC (S := Sl (side C N p)) (Z.map (imageEquiv g)))) χ (fun ψ i => proj_eigen (hχ i) ψ) (proj_adjoint (rep_shiftC _))
    (fun ψ => proj_comm (fun k => cutOp_comm (Z.map (imageEquiv g)) hβ k hF hK hI) ψ) q6 q4 q5 (by omega) q3 (by omega) q3 e1 e2
    (summable_block Z C.haar hβ b hb' hχ (by omega)) (Real.exp_pos (-(r * C.mesh N))).le ρ1 rl.le
    (Real.exp_le_one_iff.2 (by have : 0 ≤ r * (C.period p : ℕ) := by positivity
                               linarith)) Zp hZ (light b m0 hb' hχ) t1 t2 t3 t4 t5 t6
  have hrate : Real.exp (-(r * C.mesh N)) ^ (s * (C.denominator N : ℕ) - 1 * C.denominator N) = Real.exp (-(r * ((s : ℝ) - 1))) := by
    rw [← Real.exp_nat_mul, ← Nat.sub_mul, Nat.cast_mul, Nat.cast_sub hs]
    congr 1
    push_cast
    linear_combination (-(r * ((s : ℝ) - 1))) * mul1
  have pair : ∀ s' : ℕ, 2 * (R₁ + s') ≤ (C.period p : ℕ) →
      C.smear N p (pairTokens star' v) (pairTest f hf s') =
        ∫ V, refl2 (word C N p v f) ((s' * C.denominator N : ℕ) : ZMod (side C N p).val) V
          ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := fun s' hs' => by
    rw [smear_eq_word reg hβ]
    congr 1
    funext U
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) h1 s' (by exact_mod_cast hs') U
  have four : C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s) c) hg 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => YangMills.Transfer.word_four lv lq hf h1 h2 h3 (by omega) p2 p3 U))
  have four' : C.smear N p (pairTokens star' (pairTokens star' v)) (pairTest (lateTest (pairTest f hf s') c) hg' 1) = _ :=
    (smear_eq_word reg hβ _ _).trans (congrArg (fun q : Configuration g (side C N p) → ℂ =>
      ∫ U, q U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
      (funext fun U => YangMills.Transfer.word_four lv lq hf h1 h2' h3' p1 p2' p3' U))
  rw [pair s (by omega), pair s' p1, pair 1 (by omega), four, four', ← hrate]
  exact h

end Settle
end YangMills.LocalClause

#print axioms YangMills.LocalClause.light_of_box
#print axioms YangMills.LocalClause.smear_settle_twist
