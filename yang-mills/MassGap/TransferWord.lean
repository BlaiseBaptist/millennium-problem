import MassGap.TransferMoment
import MassGap.LatticeGapWilson

/-! # Smeared words of insertions as observables

`word C N p v f` is the smeared word before integration, so that `smear` is its Wilson expectation
(`smear_eq_word`). For test functions supported away from the seam of the torus,

* `word_shift`: shifting the test by a whole number `c` translates the word by `c * denominator`;
* `word_pair`: the word of `pairTokens`, `pairTest` is `refl2` of the word.

The seam matters: `place` uses representatives in `(-l/2, l/2]`, so shifts and reflections of
sites agree with those of points only where the test vanishes near the seam (`Inside`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open MeasureTheory Filter Function BoxBridge
open scoped ComplexConjugate

variable {g : GaugeGroup}

/-! ## Representatives -/

/-- Shifting a residue shifts its representative, unless both ends are near the seam. -/
theorem valMinAbs_add_cases {l : ℕ} [NeZero l] (z : ZMod l) (d : ℕ) :
    (z + (d : ℕ)).valMinAbs = z.valMinAbs + d ∨
      ((l : ℤ) < 2 * (z.valMinAbs + d) ∧ 2 * ((z + (d : ℕ)).valMinAbs - d) ≤ -(l : ℤ)) := by
  obtain ⟨h1, h2⟩ := z.valMinAbs_mem_Ioc
  obtain ⟨h3, h4⟩ := (z + (d : ℕ)).valMinAbs_mem_Ioc
  by_cases h : (l : ℤ) < 2 * (z.valMinAbs + d)
  · refine Or.inr ⟨h, ?_⟩
    have hd : (l : ℤ) ∣ z.valMinAbs + d - (z + (d : ℕ)).valMinAbs := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [ZMod.coe_valMinAbs]
      ring
    have hp : 0 < z.valMinAbs + d - (z + (d : ℕ)).valMinAbs := by linarith
    have := Int.le_of_dvd hp hd
    linarith
  · refine Or.inl ((ZMod.valMinAbs_spec _ _).2 ⟨?_, by linarith, by linarith⟩)
    push_cast [ZMod.coe_valMinAbs]; ring

theorem valMinAbs_neg_cases {l : ℕ} [NeZero l] (z : ZMod l) :
    (-z).valMinAbs = -z.valMinAbs ∨ (2 * z.valMinAbs = l ∧ -z = z) := by
  by_cases h : 2 * z.val = l
  · right
    exact ⟨by rw [mul_comm]; exact z.valMinAbs_mul_two_eq_iff.2 h,
      z.neg_eq_self_iff.2 (Or.inr h)⟩
  · exact Or.inl (ZMod.valMinAbs_neg_of_ne_half h)

/-! ## Words -/

section Words
variable (C : WilsonFamily g) (N p : ℕ)

/-- The side of the torus. -/
abbrev side : ℕ+ := C.period p * C.denominator N

/-- The points of a tuple of sites. -/
def pts {n : ℕ} (x : Fin n → Site (side C N p)) : Points n :=
  WithLp.toLp 2 fun i => C.place N p (x i)

/-- A smeared word, before integration. -/
def word {n : ℕ} (v : Fin n → C.Token) (f : Points n → ℂ)
    (U : Configuration g (side C N p)) : ℂ :=
  (C.mesh N : ℂ) ^ (4 * n) * ∑ x : Fin n → Site (side C N p),
    f (pts C N p x) * ∏ i, C.insertion N p (v i) (x i) U

variable {C N p}

theorem continuous_word (reg : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token)
    (f : Points n → ℂ) : Continuous (word C N p v f) := by
  unfold word
  exact continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => reg.continuous N p (v i) (x i)))

theorem compactSpace_configuration (l : ℕ+) : CompactSpace (Configuration g l) := by
  haveI := compactSpace_image g
  infer_instance

theorem isFiniteMeasure_wilsonLaw {β : ℝ} (hβ : 0 ≤ β) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] : IsFiniteMeasure (wilsonLaw g l β haar) := by
  refine isFiniteMeasure_withDensity_ofReal ?_
  refine (Integrable.of_bound ((measurable_exp_energy β).div_const _).aestronglyMeasurable
    (1 / |∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V) ∂Measure.pi fun _ => haar|)
    (Eventually.of_forall fun V => ?_)).2
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [exp_energy_eq]
  exact YangMillsMassGap.G5B.boltz_le_one hβ _

theorem secondCountable_image (g : GaugeGroup) : SecondCountableTopology g.image :=
  haveI : SecondCountableTopology (UnitaryRepresentation g.n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

theorem integrable_of_continuous {β : ℝ} (hβ : 0 ≤ β) (l : ℕ+) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {f : Configuration g l → ℂ}
    (hf : Continuous f) : Integrable f (wilsonLaw g l β haar) := by
  haveI := isFiniteMeasure_wilsonLaw hβ l haar
  haveI := compactSpace_configuration (g := g) l
  haveI := secondCountable_image g
  haveI : BorelSpace (Configuration g l) := Pi.borelSpace
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `smear` is the expectation of the word. -/
theorem smear_eq_word (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p) {n : ℕ}
    (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) :
    C.smear N p v t = ∫ U, word C N p v t U ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
  haveI := C.probability; haveI := C.invariantHaar
  unfold WilsonFamily.smear word
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul]; rfl
  · intro x _
    exact (integrable_of_continuous hβ _ _ (continuous_finsetProd _ fun i _ =>
      reg.continuous N p (v i) (x i))).const_mul _

/-! ## Tests away from the seam -/

/-- The time coordinates of the support of `f` are less than `R` in absolute value. -/
def Inside {n : ℕ} (f : Points n → ℂ) (R : ℝ) : Prop := ∀ z, f z ≠ 0 → ∀ i, |time (z i)| < R

theorem time_place (x : Site (side C N p)) :
    time (C.place N p x) = C.mesh N * ((x timeAxis).valMinAbs : ℝ) := rfl

theorem mesh_mul (c : ℕ) : C.mesh N * ((c * C.denominator N : ℕ) : ℝ) = c := by
  have : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
  unfold WilsonFamily.mesh
  push_cast
  field_simp

theorem mesh_pos : 0 < C.mesh N := inv_pos.2 (by exact_mod_cast (C.denominator N).pos)

theorem mesh_side : C.mesh N * ((side C N p : ℕ) : ℝ) = (C.period p : ℕ) := by
  rw [PNat.mul_coe]; exact mesh_mul _

/-- Shifting sites is shifting points, on tests away from the seam. -/
theorem apply_shift {n : ℕ} {f : Points n → ℂ} {R : ℝ} (hf : Inside f R) (c : ℕ)
    (hp : 2 * (R + c) ≤ (C.period p : ℕ)) (x : Fin n → Site (side C N p)) :
    f (shiftBlock c (pts C N p fun i => x i +
      timeStep _ ((c * C.denominator N : ℕ) : ZMod (side C N p).val))) = f (pts C N p x) := by
  set d := c * C.denominator N with hd
  by_cases h : ∀ i, (x i timeAxis + (d : ℕ)).valMinAbs = (x i timeAxis).valMinAbs + d
  · congr 1
    ext i a
    by_cases ha : a = timeAxis
    · subst ha
      have h1 := h i
      simp only [shiftBlock, pts, WilsonFamily.place, timeStep, PiLp.sub_apply, Pi.add_apply,
        Pi.single_eq_same, h1, PiLp.single_apply, if_true]
      push_cast
      have := mesh_mul (C := C) (N := N) c
      push_cast at this
      rw [hd]; push_cast
      linear_combination this
    · simp [shiftBlock, pts, WilsonFamily.place, timeStep, ha]
      exact Or.inl (add_zero _)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨h1, h2⟩ := (valMinAbs_add_cases (x i timeAxis) d).resolve_left hi
    have h1' : ((side C N p : ℕ) : ℝ) < 2 * (((x i timeAxis).valMinAbs : ℝ) + d) := by
      exact_mod_cast h1
    have h2' : 2 * (((x i timeAxis + (d : ℕ)).valMinAbs : ℝ) - d) ≤ -((side C N p : ℕ) : ℝ) := by
      exact_mod_cast h2
    have m1 := mul_lt_mul_of_pos_left h1' (mesh_pos (C := C) (N := N))
    have m2 := mul_le_mul_of_nonneg_left h2' (mesh_pos (C := C) (N := N)).le
    have md : C.mesh N * (d : ℝ) = c := mesh_mul c
    rw [mesh_side] at m1
    rw [mul_neg, mesh_side] at m2
    have z1 : f (pts C N p x) = 0 := by
      by_contra hne
      have h3 := (abs_lt.1 (hf _ hne i)).2
      have h4 : time (pts C N p x i) = C.mesh N * ((x i timeAxis).valMinAbs : ℝ) := rfl
      rw [h4] at h3
      nlinarith
    have z2 : f (shiftBlock c (pts C N p fun i => x i +
        timeStep _ ((d : ℕ) : ZMod (side C N p).val))) = 0 := by
      by_contra hne
      have h3 := (abs_lt.1 (hf _ hne i)).1
      have h4 : time (shiftBlock c (pts C N p fun i => x i +
          timeStep _ ((d : ℕ) : ZMod (side C N p).val)) i) =
            C.mesh N * ((x i timeAxis + (d : ℕ)).valMinAbs : ℝ) - c := by
        simp [time, shiftBlock, pts, WilsonFamily.place, timeStep]
      rw [h4] at h3
      have : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      nlinarith
    rw [z1, z2]

/-- Reflecting sites is reflecting points, on tests away from the seam. -/
theorem apply_mirror {n : ℕ} {f : Points n → ℂ} {R : ℝ} (hf : Inside f R)
    (hp : 2 * R ≤ (C.period p : ℕ)) (x : Fin n → Site (side C N p)) :
    f (WithLp.toLp 2 fun i => mirror (C.place N p (timeMirror (x i)))) = f (pts C N p x) := by
  by_cases h : ∀ i, (-(x i timeAxis)).valMinAbs = -(x i timeAxis).valMinAbs
  · congr 1
    ext i a
    by_cases ha : a = timeAxis
    · subst ha
      have h1 : ((-(x i timeAxis)).valMinAbs : ℝ) = -((x i timeAxis).valMinAbs : ℝ) := by
        rw [h i]; push_cast; rfl
      simp only [mirror, pts, WilsonFamily.place, timeMirror, if_true, PiLp.toLp_apply]
      rw [h1]; ring
    · simp [mirror, pts, WilsonFamily.place, timeMirror, ha]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    obtain ⟨h1, h2⟩ := (valMinAbs_neg_cases (x i timeAxis)).resolve_left hi
    have h1' : 2 * ((x i timeAxis).valMinAbs : ℝ) = ((side C N p : ℕ) : ℝ) := by exact_mod_cast h1
    have m1 : C.mesh N * (2 * ((x i timeAxis).valMinAbs : ℝ)) = (C.period p : ℕ) := by
      rw [h1', mesh_side]
    have z1 : f (pts C N p x) = 0 := by
      by_contra hne
      have h3 := (abs_lt.1 (hf _ hne i)).2
      have h4 : time (pts C N p x i) = C.mesh N * ((x i timeAxis).valMinAbs : ℝ) := rfl
      rw [h4] at h3
      linarith
    have z2 : f (WithLp.toLp 2 fun i => mirror (C.place N p (timeMirror (x i)))) = 0 := by
      by_contra hne
      have h3 := (abs_lt.1 (hf _ hne i)).1
      have h4 : time (mirror (C.place N p (timeMirror (x i)))) =
          -(C.mesh N * ((x i timeAxis).valMinAbs : ℝ)) := by
        rw [time_mirror, time_place]
        simp only [timeMirror, if_true, h2]
      have h5 : -R < time (mirror (C.place N p (timeMirror (x i)))) := h3
      rw [h4] at h5
      linarith
    rw [z1, z2]

/-! ## Shifts and reflections of words -/

/-- **Shifted words.** -/
theorem word_shift {n : ℕ} {v : Fin n → C.Token}
    (tok : ∀ i, ∀ (x b : Site (side C N p)) U, C.insertion N p (v i) (x + b) U =
      C.insertion N p (v i) x fun e => U (e.1 + b, e.2))
    {f : Points n → ℂ} {R : ℝ} (hf : Inside f R) (c : ℕ)
    (hp : 2 * (R + c) ≤ (C.period p : ℕ)) (U : Configuration g (side C N p)) :
    word C N p v (fun x => f (shiftBlock c x)) U =
      word C N p v f (translate (timeStep _ ((c * C.denominator N : ℕ) : ZMod (side C N p).val)) U) := by
  unfold word
  congr 1
  set b := timeStep (side C N p) ((c * C.denominator N : ℕ) : ZMod (side C N p).val)
  refine (Fintype.sum_equiv (Equiv.addRight fun _ : Fin n => b) _ _ fun x => ?_).symm
  have h := apply_shift hf c hp x
  show f (pts C N p x) * _ = f (shiftBlock c (pts C N p fun i => x i + b)) *
    ∏ i, C.insertion N p (v i) (x i + b) U
  rw [h]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (tok i (x i) b U).symm

/-- The sites of a pair word, from the sites of its two halves. -/
def pairSites {l : ℕ+} (n : ℕ) (b : Site l) :
    (Fin n → Site l) × (Fin n → Site l) ≃ (Fin (n + n) → Site l) :=
  (Equiv.prodCongr
    ((Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans (Equiv.piCongrRight fun _ =>
      ⟨timeMirror, timeMirror, fun x => by ext i; by_cases h : i = timeAxis <;> simp [timeMirror, h],
        fun x => by ext i; by_cases h : i = timeAxis <;> simp [timeMirror, h]⟩))
    (Equiv.addRight fun _ => b)).trans (Fin.appendEquiv n n)

theorem pairSites_apply {l : ℕ+} (n : ℕ) (b : Site l) (y z : Fin n → Site l) :
    pairSites n b (y, z) = Fin.append (fun i => timeMirror (y (Fin.rev i))) (fun i => z i + b) := rfl

/-- **Pair words.** -/
theorem word_pair {star' : C.Token → C.Token} {n : ℕ} {v : Fin n → C.Token}
    (tok : ∀ i, ∀ (x b : Site (side C N p)) U, C.insertion N p (v i) (x + b) U =
      C.insertion N p (v i) x fun e => U (e.1 + b, e.2))
    (ref : ∀ i, ∀ (x : Site (side C N p)) U, C.insertion N p (star' (v i)) (timeMirror x) U =
      star (C.insertion N p (v i) x (timeMirrorLinks U)))
    {f : Points n → ℂ} {R : ℝ} (hf : Inside f R) (s : ℕ)
    (hp : 2 * (R + s) ≤ (C.period p : ℕ)) (U : Configuration g (side C N p)) :
    word C N p (pairTokens star' v) (pairFun f s) U =
      refl2 (word C N p v f) ((s * C.denominator N : ℕ) : ZMod (side C N p).val) U := by
  have hp' : 2 * R ≤ (C.period p : ℕ) := by
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  set b := timeStep (side C N p) ((s * C.denominator N : ℕ) : ZMod (side C N p).val) with hb
  unfold refl2 word
  rw [map_mul, map_sum, map_pow, Complex.conj_ofReal]
  have e : ∀ y z : Fin n → Site (side C N p),
      pairFun f s (pts C N p (pairSites n b (y, z))) *
          ∏ i, C.insertion N p (pairTokens star' v i) (pairSites n b (y, z) i) U =
        conj (f (pts C N p y) * ∏ i, C.insertion N p (v i) (y i) (timeMirrorLinks U)) *
          (f (pts C N p z) * ∏ i, C.insertion N p (v i) (z i) (translate b U)) := fun y z => by
    have e1 : reflectBlock (leftBlock (pts C N p (pairSites n b (y, z)))) =
        WithLp.toLp 2 fun i => mirror (C.place N p (timeMirror (y i))) := by
      ext i : 2
      simp [reflectBlock, leftBlock, pts, pairSites_apply]
    have e2 : rightBlock (pts C N p (pairSites n b (y, z))) = pts C N p fun i => z i + b := by
      refine congrArg (WithLp.toLp 2) (funext fun i => ?_)
      show C.place N p (Fin.append _ _ (Fin.natAdd n i)) = _
      rw [Fin.append_right]
      rfl
    rw [pairFun, e1, e2, apply_mirror hf hp' y, hb, apply_shift hf s hp z, Fin.prod_univ_add]
    simp only [pairTokens, pairSites_apply, Fin.append_left, Fin.append_right, map_mul, map_prod]
    have e3 : ∏ i : Fin n, C.insertion N p (star' (v (Fin.rev i))) (timeMirror (y (Fin.rev i))) U =
        ∏ i, conj (C.insertion N p (v i) (y i) (timeMirrorLinks U)) := by
      rw [← Equiv.prod_comp Fin.revPerm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fin.revPerm_apply, Fin.rev_rev]
      exact ref i (y i) U
    have e4 : ∏ i : Fin n, C.insertion N p (v i) (z i + b) U =
        ∏ i, C.insertion N p (v i) (z i) (translate b U) :=
      Finset.prod_congr rfl fun i _ => tok i (z i) b U
    rw [← hb, e3, e4]
    simp only [Complex.star_def]
    ring
  rw [← Equiv.sum_comp (pairSites n b), Fintype.sum_prod_type]
  simp_rw [e]
  rw [← Finset.sum_mul_sum]
  ring

end Words

end YangMills.Transfer
