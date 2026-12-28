import MassGap.UltraSlice
import MassGap.BoxRoute

/-! # The gap clause and one number at half the period give the mass gap

**The mass gap is not proved.** `HalfDefect C ε` is **open**: at large periods and small spacings the defect
`2 log Z(P/2 × P³) - log Z(P⁴)` is at most `ε P`. It speaks about partition functions only: no word, no given boundary links.
Together with `GapCondition` for one sector it gives `PhysicalGap`, hence `LocalDecay`, if `6 ε < boxRate R δ`. So it replaces
`SlabGrowth` and `SmoothInBoxes`.

* `latticeGap_of_decay`: one torus;
* `sliceDecay_of_relaxing`: block relaxation gives decay of slice observables;
* `physicalGap_of_halfDefect`, `localDecay_of_halfDefect`: the implication, with rate `(boxRate R δ - 6 ε) / 6`;
* `halfDefect_of_cubes`: hypercubic tori of the periods `P/2` and `P` are enough;
* `su2_massGapStrong_of_graded_defect`: SU(2) from the published theorem and two **open** clauses. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter Finset BoxBridge
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox
open scoped InnerProductSpace ComplexConjugate Topology

variable {g : GaugeGroup}

/-! ## One torus -/

/-- **A lattice gap from decay of slice observables and the defect at half the side.** -/
theorem latticeGap_of_decay (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    {l h : ℕ+} (hh : 3 ≤ (h : ℕ)) (hl : (l : ℕ) = 2 * h) {η D ρ r : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 16)
    (dec : SliceDecay (g := g) (l := l) haar β η h) (hD : defectAt g haar β h ≤ D) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r)
    (small : 4 * η * Real.exp D ≤ ρ ^ (h : ℕ))
    (tail : ∀ t : ℕ, 3 * (l : ℕ) ≤ 4 * t → ρ ^ (t - h) * Real.exp D ≤ r ^ t) : LatticeGap g haar β l r := by
  classical
  obtain ⟨ι, b, μ, h0, hle, hb⟩ := YangMillsMassGap.EigenBasis.exists_pos_eigen_hilbertBasis
    (Tr g l hβ) (YangMillsMassGap.R5.transferOp_isCompactOperator hβ) (YangMillsMassGap.R5.transferOp_isPositive hβ)
  obtain ⟨hlam, e, he1, he, -, -⟩ := YangMillsMassGap.R5.transferOp_spectral_gap (G := toUGroup g) (S := Sl l) hβ
  have he0 : e ≠ 0 := by
    intro h; rw [h, norm_zero] at he1; exact zero_ne_one he1
  obtain ⟨j, hj⟩ := YangMillsMassGap.EigenBasis.exists_index_of_eigen _ (YangMillsMassGap.R5.transferOp_isSymmetric hβ)
    b μ hb he0 he
  have hj0 : 0 < μ j := hj ▸ hlam
  have top : ∀ i, μ i ≤ μ j := fun i => hj ▸ hle i
  have hs : ∀ n : ℕ+, 2 ≤ (n : ℕ) → HasSum (fun i => μ i ^ (n : ℕ)) (partitionFunction g haar β (slab n l)) := fun n hn => by
    refine Complex.hasSum_ofReal.1 ((hasSum_trace_pow haar hβ b n hn).congr_fun fun i => ?_)
    rw [YangMillsMassGap.EigenBasis.pow_apply_eigen _ (hb i), inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have sh := hs h (by omega)
  have sl := hs l (by omega)
  have el : (2 * h : ℕ+) = l := PNat.coe_injective (by rw [PNat.mul_coe, hl]; rfl)
  set Zh := partitionFunction g haar β (slab h l) with hZh
  have Zh0 : 0 < Zh := YangMills.partitionFunction_pos haar hβ _
  have Zl0 : 0 < partitionFunction g haar β (slab l l) := YangMills.partitionFunction_pos haar hβ _
  have dbl : partitionFunction g haar β (slab l l) ≤ μ j ^ (h : ℕ) * Zh := by
    refine hasSum_le (fun i => ?_) sl (sh.mul_left (μ j ^ (h : ℕ)))
    rw [hl, two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (top i) _) (pow_nonneg (h0 i) _)
  -- the partition function at half the period
  have half : Zh ≤ Real.exp D * μ j ^ (h : ℕ) := by
    unfold defectAt at hD
    rw [el] at hD
    have h1 : Real.log (Zh ^ 2) ≤ D + Real.log (partitionFunction g haar β (slab l l)) := by
      rw [Real.log_pow]; push_cast; linarith
    have h2 : Zh ^ 2 ≤ Real.exp D * partitionFunction g haar β (slab l l) := by
      rw [← Real.exp_log Zl0, ← Real.exp_add]
      exact (Real.log_le_iff_le_exp (by positivity)).1 h1
    have h3 : Zh * Zh ≤ Real.exp D * μ j ^ (h : ℕ) * Zh := by
      calc Zh * Zh = Zh ^ 2 := by ring
        _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_left dbl (Real.exp_pos D).le)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 Zh0
  have gap : ∀ i, i ≠ j → μ i ≤ ρ * μ j := fun i hi => by
    have sl' := sl
    rw [slab_self l] at sl'
    have h1 := eigen_le haar hβ b h0 hb hh hl hη hη' dec sh sl' hi top
    refine le_of_pow_le_pow_left₀ h.ne_zero (mul_nonneg hρ hj0.le) ?_
    rw [mul_pow]
    calc μ i ^ (h : ℕ) ≤ 4 * η * (Real.exp D * μ j ^ (h : ℕ)) := h1.trans (mul_le_mul_of_nonneg_left half (by positivity))
      _ = 4 * η * Real.exp D * μ j ^ (h : ℕ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right small (pow_nonneg hj0.le _)
  refine ⟨⟨ι, μ, j, h0, top, hj0, hs⟩, fun i hi => (gap i hi).trans (mul_le_mul_of_nonneg_right hρr hj0.le), fun t ht => ?_⟩
  show partitionFunction g haar β (slab t l) ≤ (1 + r ^ (t : ℕ)) * μ j ^ (t : ℕ)
  have hht : (h : ℕ) ≤ t := by omega
  have key : ∀ i, μ i ^ (t : ℕ) ≤ (if i = j then μ j ^ (t : ℕ) else 0) + (ρ * μ j) ^ ((t : ℕ) - h) * μ i ^ (h : ℕ) := fun i => by
    have p0 : 0 ≤ (ρ * μ j) ^ ((t : ℕ) - h) * μ i ^ (h : ℕ) :=
      mul_nonneg (pow_nonneg (mul_nonneg hρ hj0.le) _) (pow_nonneg (h0 i) _)
    split_ifs with hi
    · subst hi; linarith
    · rw [zero_add]
      calc μ i ^ (t : ℕ) = μ i ^ ((t : ℕ) - h) * μ i ^ (h : ℕ) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (gap i hi) _) (pow_nonneg (h0 i) _)
  have h1 := hasSum_le key (hs t (by omega)) ((hasSum_ite_eq j (μ j ^ (t : ℕ))).add (sh.mul_left ((ρ * μ j) ^ ((t : ℕ) - h))))
  refine h1.trans ?_
  have h2 : (ρ * μ j) ^ ((t : ℕ) - h) * Zh ≤ r ^ (t : ℕ) * μ j ^ (t : ℕ) := by
    calc _ ≤ (ρ * μ j) ^ ((t : ℕ) - h) * (Real.exp D * μ j ^ (h : ℕ)) :=
          mul_le_mul_of_nonneg_left half (pow_nonneg (mul_nonneg hρ hj0.le) _)
      _ = ρ ^ ((t : ℕ) - h) * Real.exp D * (μ j ^ ((t : ℕ) - h) * μ j ^ (h : ℕ)) := by rw [mul_pow]; ring
      _ = ρ ^ ((t : ℕ) - h) * Real.exp D * μ j ^ (t : ℕ) := by rw [← pow_add]; congr 2; omega
      _ ≤ _ := mul_le_mul_of_nonneg_right (tail t ht) (pow_nonneg hj0.le _)
  linarith

/-! ## Decay of slice observables from block relaxation -/

section Slice
variable {C : WilsonFamily g} {N p : ℕ}

/-- A slice observable reads the links based at time `0`. -/
theorem sliceObs_congr {l : ℕ+} {f : YangMillsMassGap.R5.SConfigG (toUGroup g) (Sl l) → ℂ} {U V : Configuration g l}
    (h : ∀ e : Site l × Axis, e.1 timeAxis = 0 → U e = V e) : sliceObs f U = sliceObs f V := by
  show f _ = f _
  congr 1; funext e
  show imageEquiv g (U (at' l (0 + ((0 : Fin 2) : ℕ)) e.1, _)) = imageEquiv g (V (at' l (0 + ((0 : Fin 2) : ℕ)) e.1, _))
  rw [h]
  show (0 : ZMod l.val) + ((0 : Fin 2) : ℕ) = 0
  simp

/-- Time reflection does not change a slice observable. -/
theorem sliceObs_mirror {l : ℕ+} (f : YangMillsMassGap.R5.SConfigG (toUGroup g) (Sl l) → ℂ) (U : Configuration g l) :
    sliceObs f (timeMirrorLinks U) = sliceObs f U := by
  show f _ = f _
  congr 1; funext e
  show imageEquiv g (timeMirrorLinks U (at' l (0 + ((0 : Fin 2) : ℕ)) e.1, e.2.castSucc)) =
    imageEquiv g (U (at' l (0 + ((0 : Fin 2) : ℕ)) e.1, _))
  unfold timeMirrorLinks
  rw [if_neg (Fin.castSucc_lt_last _).ne]
  dsimp only
  rw [timeMirror_at']
  simp

/-- **Relaxation of blocks gives decay of slice observables** at half the period. -/
theorem sliceDecay_of_relaxing {R : ℕ} {δ : ℝ} (hδ : 0 < δ) (hR : 2 * R + 4 ≤ (C.period p : ℕ))
    (rel : (wholeSector C N p).Relaxing R δ) {s : ℕ} (hs : (C.period p : ℕ) = 2 * s) :
    haveI := C.probability
    SliceDecay (g := g) (l := side C N p) C.haar (C.beta N p)
      (2 * ((Real.exp δ + (C.period p : ℕ) ^ 4) * Real.exp (-(boxRate R δ * s)))) (s * C.denominator N) := by
  haveI := C.probability
  haveI := C.invariantHaar
  intro f hf hc
  obtain ⟨c, hc⟩ := hc
  set W : Configuration g (side C N p) → ℂ := sliceObs f with hWdef
  have mW : Measurable W := measurable_sliceObs hf
  have hW : W ∈ bounded _ g.image := ⟨mW, c, fun U => hc _⟩
  let S := wholeSector C N p
  let w := S.weight
  have eW : early C N p W = W := funext fun U => sliceObs_mirror f U
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  have cell0 : ∀ e : Site (side C N p) × Axis, e.1 timeAxis = 0 → linkCell (C.period p) (C.denominator N) e timeAxis = 0 :=
    fun e he => by
      show (((e.1 timeAxis).val / (C.denominator N : ℕ) : ℕ) : ZMod (C.period p).val) = 0
      rw [he, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  have hA : A ∈ reads (linkCell (C.period p) (C.denominator N)) w (timeSlab _ 0 0) := fun U V h => by
    show early C N p W U = early C N p W V
    rw [eW]
    refine sliceObs_congr fun e he => h e (mem_timeSlab.2 ?_)
    rw [cell0 e he]; simp [cdist]
  have hB : B ∈ reads (linkCell (C.period p) (C.denominator N)) w (timeSlab _ s 0) := fun U V h => by
    show W _ = W _
    refine sliceObs_congr fun e he => h (e.1 + _, e.2) (mem_timeSlab.2 ?_)
    show cdist (cellOf _ _ _ timeAxis) _ ≤ 0
    rw [cell_translate, Pi.add_apply, timeCell, Pi.single_eq_same, show cellOf (C.period p) (C.denominator N) e.1 timeAxis = 0 from
      cell0 e he]
    simp [cdist]
  have key := slab_mixing (w := w) (fun i => S.splits i hR) hδ (rel hR) (t := s) (a := 0) (d := s) (by omega) (by omega)
    subset_rfl subset_rfl hA hB
  have m1 : w.mean A = ∫ V, W V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar :=
    (mean_whole C N p _).trans (integral_early C N p mW)
  have m2 : w.mean B = ∫ V, W V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar :=
    (mean_whole C N p _).trans (integral_late C N p s W)
  have m3 : (w.mean fun U => conj (A U) * B U) = mirrorMoment C.haar (C.beta N p) W (s * C.denominator N) := mean_whole C N p _
  have n1 : ‖A‖ ^ 2 = ∫ V, ‖W V‖ ^ 2 ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
    have h := Obs.norm_sq w A
    rw [show (w.mean fun U => ((‖A U‖ ^ 2 : ℝ) : ℂ)) = _ from mean_whole C N p _, integral_complex_ofReal] at h
    have h' := Complex.ofReal_injective h
    rw [h']
    show ∫ V, ‖early C N p W V‖ ^ 2 ∂_ = _
    rw [eW]
  have n2 : ‖B‖ ^ 2 = ∫ V, ‖W V‖ ^ 2 ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
    have h := Obs.norm_sq w B
    rw [show (w.mean fun U => ((‖B U‖ ^ 2 : ℝ) : ℂ)) = _ from mean_whole C N p _] at h
    have h2 := integral_late C N p s (fun V => ((‖W V‖ ^ 2 : ℝ) : ℂ))
    rw [show (∫ U, ((‖B U‖ ^ 2 : ℝ) : ℂ) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) = _ from h2,
      integral_complex_ofReal] at h
    exact Complex.ofReal_injective h
  rw [m1, m2, m3] at key
  refine key.trans (le_of_eq ?_)
  have n3 : ‖A‖ = ‖B‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (n1.trans n2.symm)
  rw [← n1, ← n3]; ring

end Slice

/-! ## The clause and the implication -/

/-- **OPEN. The defect at half the period grows slower than `ε P`**, at all large periods and all small spacings. A statement
about partition functions of two tori at one coupling. For fixed period it is ultraviolet. -/
def HalfDefect (C : WilsonFamily g) (ε : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ h : ℕ+, 2 * (h : ℕ) = (side C N p : ℕ) →
    defectAt g C.haar (C.beta N p) h ≤ ε * (C.period p : ℕ)

/-- **Hypercubic tori are enough**: `16 log Z((P/2)⁴) - log Z(P⁴) ≤ ε P`. -/
theorem halfDefect_of_cubes {C : WilsonFamily g} (reg : WilsonRegularity C) {ε : ℝ}
    (h : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ h : ℕ+, 2 * (h : ℕ) = (side C N p : ℕ) →
      16 * cubeLogZ g C.haar (C.beta N p) h - cubeLogZ g C.haar (C.beta N p) (side C N p) ≤ ε * (C.period p : ℕ)) :
    HalfDefect C ε := by
  haveI := C.probability; haveI := C.invariantHaar
  refine h.mono fun p hp => ?_
  filter_upwards [hp, reg.eventually_beta_pos, C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 4] with N hN hβ hd h hh
  have hd' : 4 ≤ (C.denominator N : ℕ) := hd
  have h2 : 4 ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact hd'.trans (Nat.le_mul_of_pos_left _ (C.period p).pos)
  refine (defectAt_le_cube g C.haar (hβ p).le (n := h) (m := side C N p) (by omega) hh.le).trans
    (le_trans (le_of_eq ?_) (hN h hh))
  have e : ((side C N p : ℕ) : ℝ) = 2 * (h : ℕ) := by exact_mod_cast hh.symm
  have h0 : (0 : ℝ) < (h : ℕ) := by exact_mod_cast h.pos
  rw [e]
  field_simp
  ring

/-- **The gap clause and the defect clause give a physical gap**, for one sector. Both are **open**. -/
theorem physicalGap_of_halfDefect {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ)) {R : ℕ}
    {δ ε : ℝ} (hδ : 0 < δ) (gap : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (wholeSector C N p).Relaxing R δ) (hε : 0 ≤ ε)
    (hε' : 6 * ε < boxRate R δ) (defect : HalfDefect C ε) : PhysicalGap C ((boxRate R δ - 6 * ε) / 6) := by
  haveI := C.probability; haveI := C.invariantHaar
  set L := boxRate R δ with hL
  set θ := L - 6 * ε with hθ
  have θ0 : 0 < θ := by rw [hθ]; linarith
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [gap, defect, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4),
    hper.eventually (eventually_small (m := θ / 4) (c := 32) (a := Real.exp δ) (by linarith))] with p gap defect hR small
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := hR
  refine (gap.and_eventually (defect.and (reg.eventually_beta_pos.and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 3)))).mono ?_
  rintro N ⟨rel, def', hβ, hd⟩
  have hd : 3 ≤ (C.denominator N : ℕ) := hd
  obtain ⟨s, hs⟩ := even p
  have s0 : 0 < s := by omega
  set P : ℝ := ((C.period p : ℕ) : ℝ) with hP
  have P0 : 0 < P := by rw [hP]; exact_mod_cast (C.period p).pos
  have sP : (s : ℝ) = P / 2 := by rw [hP, hs]; push_cast; ring
  set n : ℕ+ := C.denominator N with hn
  have n0 : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have mesh : C.mesh N = ((n : ℕ) : ℝ)⁻¹ := rfl
  let h : ℕ+ := ⟨s, s0⟩ * n
  have hh : (h : ℕ) = s * n := PNat.mul_coe _ _
  have hl : (side C N p : ℕ) = 2 * h := by rw [hh, PNat.mul_coe, hs, mul_assoc]
  set E : ℝ := (Real.exp δ + P ^ 4) * Real.exp (-(L * s)) with hE
  have E0 : 0 ≤ E := by positivity
  have split : Real.exp (-(L * s)) = Real.exp (-(θ / 4 * P)) * Real.exp (-((4 * ε + θ / 2) / 2 * P)) * Real.exp (-(ε * P)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [sP, show L = θ + 6 * ε by rw [hθ]; ring]; ring
  have small' : 32 * ((Real.exp δ + P ^ 4) * Real.exp (-(θ / 4 * P))) ≤ 1 := by rw [← mul_assoc]; exact small
  have b1 : Real.exp (-((4 * ε + θ / 2) / 2 * P)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ (4 * ε + θ / 2) / 2 * P := by positivity
    linarith)
  have b2 : Real.exp (-(ε * P)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ ε * P := by positivity
                                                                 linarith)
  have hE1 : 32 * E * Real.exp (ε * P) ≤ Real.exp (-((4 * ε + θ / 2) / 2 * P)) := by
    have : Real.exp (-(ε * P)) * Real.exp (ε * P) = 1 := by rw [← Real.exp_add]; simp
    calc _ = 32 * ((Real.exp δ + P ^ 4) * Real.exp (-(θ / 4 * P))) * Real.exp (-((4 * ε + θ / 2) / 2 * P)) *
          (Real.exp (-(ε * P)) * Real.exp (ε * P)) := by rw [hE, split]; ring
      _ ≤ 1 * Real.exp (-((4 * ε + θ / 2) / 2 * P)) * 1 := by rw [this]; gcongr
      _ = _ := by ring
  have hE2 : 32 * E ≤ 1 := by
    calc 32 * E = 32 * ((Real.exp δ + P ^ 4) * Real.exp (-(θ / 4 * P))) *
          (Real.exp (-((4 * ε + θ / 2) / 2 * P)) * Real.exp (-(ε * P))) := by rw [hE, split]; ring
      _ ≤ 1 * (1 * 1) := by gcongr
      _ = 1 := by ring
  have dec := sliceDecay_of_relaxing hδ hR rel hs
  rw [← hh] at dec
  refine latticeGap_of_decay C.haar (hβ p).le (h := h) (D := ε * P) (ρ := Real.exp (-((4 * ε + θ / 2) * C.mesh N)))
    (by rw [hh]; nlinarith) hl (by positivity) (by linarith) dec (def' h hl.symm) (Real.exp_pos _).le
    (Real.exp_le_exp.2 ?_) ?_ fun t ht => ?_
  · have : 0 < C.mesh N := by rw [mesh]; positivity
    nlinarith
  · rw [← Real.exp_nat_mul]
    have e1 : ((h : ℕ) : ℝ) * -((4 * ε + θ / 2) * C.mesh N) = -((4 * ε + θ / 2) / 2 * P) := by
      rw [hh, mesh]; push_cast; rw [sP]; field_simp
    rw [e1]
    have := mul_nonneg E0 (Real.exp_pos (ε * P)).le
    linarith
  · have ht' : (h : ℕ) ≤ t := by omega
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub ht', hh]
    refine Real.exp_le_exp.2 ?_
    -- physical length of `t`
    set τ : ℝ := (t : ℝ) * C.mesh N with hτ
    have τ1 : 3 / 4 * P ≤ τ := by
      have h1 : (3 : ℝ) * (P * n) ≤ 4 * t := by
        have : 3 * (C.period p * n : ℕ) ≤ 4 * t := by rw [← PNat.mul_coe]; exact ht
        rw [hP]; exact_mod_cast this
      rw [hτ, mesh, ← div_eq_mul_inv, le_div_iff₀ n0]; linarith
    have e2 : ((t : ℝ) - ((s * n : ℕ) : ℝ)) * -((4 * ε + θ / 2) * C.mesh N) = -((4 * ε + θ / 2) * (τ - P / 2)) := by
      rw [hτ, mesh]; push_cast; rw [sP]; field_simp
    have e3 : (t : ℝ) * -(θ / 6 * C.mesh N) = -(θ / 6 * τ) := by rw [hτ]; ring
    rw [e2, e3]
    have : 0 ≤ (4 * ε + θ / 3) * (τ - 3 / 4 * P) := mul_nonneg (by positivity) (by linarith)
    nlinarith

theorem even_period {C : WilsonFamily g} (real : Upstream.Realizes C) (p : ℕ) : 2 ∣ (C.period p : ℕ) := by
  obtain ⟨B, tr, -⟩ := real
  exact dvd_trans (by norm_num) (tr.periodFour p)

/-- **`LocalDecay` from the gap clause and the defect clause**, for one sector of a published family. -/
theorem localDecay_of_halfDefect {C : WilsonFamily g} (real : Upstream.Realizes C) (gap : GapCondition C (whole C))
    (defect : ∀ ε : ℝ, 0 < ε → HalfDefect C ε) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, hδ, gap⟩ := gap
  have hL := boxRate_pos R hδ
  have hm : 0 < (boxRate R δ - 6 * (boxRate R δ / 12)) / 6 := by linarith
  exact ⟨_, hm, localDecay_of_physicalGap real hm (physicalGap_of_halfDefect real.construction.1 (even_period real) hδ
    (gap.mono fun p hp => hp.mono fun N hN => hN ()) (by positivity) (by linarith) (defect _ (by positivity)))⟩

/-- **SU(2)**, from the published existence theorem and two **open** clauses: the graded box criterion, and the defect at half
the period. -/
theorem su2_massGapStrong_of_graded_defect (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      GradedCondition C (whole C) ∧ ∀ ε : ℝ, 0 < ε → HalfDefect C ε) : YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_halfDefect hC.upstream (gapCondition_of_graded (boxesPositive_whole C) (openBox B C hC).1) (openBox B C hC).2

end YangMills.Ultra

#print axioms YangMills.Ultra.physicalGap_of_halfDefect
#print axioms YangMills.Ultra.halfDefect_of_cubes
#print axioms YangMills.Ultra.localDecay_of_halfDefect
#print axioms YangMills.Ultra.su2_massGapStrong_of_graded_defect
