import YangMills.TrackCB.Certificate

/-!
# Track SX: the doubling chain

Upper bounds for the partition function of `2 × 4³` from smaller boxes, by the spectral
representation in each direction in turn. No certificate is supplied: the enclosures are hypotheses.
Fixed coupling, fixed lattice spacing. Nothing here is about the continuum.

* `log_double`: `log f(2t) ≤ 2 log f(t)`.
* `sq_sum_le_of_levels`: one doubling when lower bounds for some excited levels are known.
* `defect_two_le`: `defect β 2 ≤ 16 log Z(2⁴) - log Z(4⁴)`, every group. Without the centre sectors
  this is only useful at very small coupling; the sector version is used on paper (`docs/tracks/SX.md`).
* `uniform_gap_of_enclosure`: bounds for the two partition functions of the side-2 box give the gap.
-/

set_option autoImplicit false

open YangMillsMassGap

namespace YangMills.TrackSX

theorem log_double {f : ℕ → ℝ} (h : Syl.Spec f) {t : ℕ} (ht : 2 ≤ t) :
    Real.log (f (2 * t)) ≤ 2 * Real.log (f t) := by
  have h1 := h.log_le ht (by omega : t ≤ 2 * t)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  have e : ((2 * t : ℕ) : ℝ) / t = 2 := by push_cast; field_simp
  rwa [e] at h1

/-- One doubling with known levels. `a i` are the eigenvalues of `T^t`, `j0` the top one. If `b0 ≤ a j0`
and `b i ≤ a i`, `b i ≤ b0` for `i` in a finite set `F` of other levels, then all the slack may be
put on the top level. -/
theorem sq_sum_le_of_levels {ι : Type} {a : ι → ℝ} {S S2 : ℝ} (h0 : ∀ i, 0 ≤ a i)
    (hS : HasSum a S) (hS2 : HasSum (fun i => a i ^ 2) S2) {j0 : ι} {F : Finset ι} (hj : j0 ∉ F)
    {b : ι → ℝ} {b0 : ℝ} (hb0 : b0 ≤ a j0) (hb : ∀ i ∈ F, b i ≤ a i) (hbb : ∀ i ∈ F, b i ≤ b0)
    (hb00 : 0 ≤ b0) :
    S2 ≤ (S - ∑ i ∈ F, b i) ^ 2 + ∑ i ∈ F, b i ^ 2 := by
  classical
  let β : ι → ℝ := fun i => if i ∈ insert j0 F then (if i = j0 then b0 else b i) else 0
  have hβF : ∀ i ∈ F, (if i = j0 then b0 else b i) = b i := fun i hi =>
    if_neg (fun e : i = j0 => hj (by rw [← e]; exact hi))
  have s1 : HasSum β (b0 + ∑ i ∈ F, b i) := by
    have : HasSum β (∑ i ∈ insert j0 F, β i) := hasSum_sum_of_ne_finset_zero
      (fun i hi => if_neg hi)
    convert this using 1
    rw [Finset.sum_congr rfl (fun i hi => (if_pos hi : β i = _)), Finset.sum_insert hj, if_pos rfl,
      Finset.sum_congr rfl hβF]
  have s2 : HasSum (fun i => β i ^ 2) (b0 ^ 2 + ∑ i ∈ F, b i ^ 2) := by
    have : HasSum (fun i => β i ^ 2) (∑ i ∈ insert j0 F, β i ^ 2) := hasSum_sum_of_ne_finset_zero
      (fun i hi => by simp only [β, if_neg hi]; norm_num)
    convert this using 1
    rw [Finset.sum_congr rfl (fun i hi => (by simp only [β, if_pos hi] :
      β i ^ 2 = (if i = j0 then b0 else b i) ^ 2)), Finset.sum_insert hj, if_pos rfl]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hβF i hi]
  have hβa : ∀ i, β i ≤ a i := by
    intro i
    by_cases hi : i ∈ insert j0 F
    · simp only [β, if_pos hi]
      by_cases e : i = j0
      · rw [if_pos e, e]; exact hb0
      · rw [if_neg e]; exact hb i ((Finset.mem_insert.1 hi).resolve_left e)
    · simp only [β, if_neg hi]; exact h0 i
  have hβb : ∀ i, β i ≤ b0 := by
    intro i
    by_cases hi : i ∈ insert j0 F
    · simp only [β, if_pos hi]
      by_cases e : i = j0
      · rw [if_pos e]
      · rw [if_neg e]; exact hbb i ((Finset.mem_insert.1 hi).resolve_left e)
    · simp only [β, if_neg hi]; exact hb00
  have sc := hS.sub s1
  set r : ℝ := S - (b0 + ∑ i ∈ F, b i) with hr
  have hcr : ∀ i, a i - β i ≤ r := fun i =>
    le_hasSum sc i (fun j _ => sub_nonneg.2 (hβa j))
  have hle : ∀ i, a i ^ 2 ≤ β i ^ 2 + (a i - β i) * (2 * b0 + r) := by
    intro i
    have hc := sub_nonneg.2 (hβa i)
    nlinarith [mul_nonneg hc (sub_nonneg.2 (hβb i)), mul_nonneg hc (sub_nonneg.2 (hcr i))]
  have := hasSum_le hle hS2 (s2.add (sc.mul_right (2 * b0 + r)))
  refine this.trans (le_of_eq ?_)
  have e : S - ∑ i ∈ F, b i = b0 + r := by rw [hr]; ring
  rw [e]; ring

section Wilson

variable {d : ℕ} (G : G5A.UGroup d)

/-- Three doublings, one axis at a time. -/
theorem logZ_2444_le {β : ℝ} (hβ : 0 ≤ β) :
    Real.log (R5.ZqG G β ![2, 4, 4, 4]) ≤ 8 * Real.log (R5.ZqG G β ![2, 2, 2, 2]) := by
  have H := TrackA.symSpec G hβ
  have h2 : (2 : ℕ) ≤ 2 := le_rfl
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  have a := log_double (H.spec 2 2 2 h2 h2 h2) h2
  have b := log_double (H.spec 4 2 2 h4 h2 h2) h2
  have c := log_double (H.spec 4 4 2 h4 h4 h2) h2
  simp only [show 2 * 2 = 4 from rfl] at a b c
  have e1 := H.s01 4 2 2 2
  have e2 : R5.ZqG G β ![4, 4, 2, 2] = R5.ZqG G β ![2, 4, 4, 2] := by
    rw [H.s12 4 4 2 2, H.s01 4 2 4 2]
  have e3 : R5.ZqG G β ![4, 4, 4, 2] = R5.ZqG G β ![2, 4, 4, 4] := by
    rw [H.s23 4 4 4 2, H.s12 4 4 2 4, H.s01 4 2 4 4]
  rw [e1] at a; rw [e2] at b; rw [e3] at c
  linarith

/-- The box test of side 2 from the smallest torus. -/
theorem defect_two_le {β : ℝ} (hβ : 0 ≤ β) :
    defect G β 2 ≤ 16 * Real.log (R5.ZqG G β ![2, 2, 2, 2]) - Real.log (R5.ZqG G β ![4, 4, 4, 4]) := by
  have h := logZ_2444_le G hβ
  rw [TrackA.defect_eq]
  simp only [Syl.A4, Syl.Af, show 2 * 2 = 4 from rfl]
  linarith

end Wilson

/-- What a certified computation has to deliver: `hi` above `log Z(2 × 4³)`, `lo` below `log Z(4⁴)`. -/
theorem uniform_gap_of_enclosure {β : ℝ} (hβ : 0 ≤ β) {lo hi : ℝ}
    (hhi : Real.log (R5.ZqG G5A.UGroup.su2 β ![2, 4, 4, 4]) ≤ hi)
    (hlo : lo ≤ Real.log (R5.ZqG G5A.UGroup.su2 β ![4, 4, 4, 4])) (h : 2 * hi - lo ≤ 0.0105) :
    ∃ m : ℝ, 0 < m ∧ ∀ (n : ℕ) [NeZero n], TrackBJ.TransferGap β n m := by
  refine TrackCB.uniform_gap_of_box hβ (L := 2) (Or.inl ⟨le_rfl, ?_⟩)
  rw [TrackA.defect_eq]
  simp only [Syl.A4, Syl.Af, show 2 * 2 = 4 from rfl]
  linarith

end YangMills.TrackSX

#print axioms YangMills.TrackSX.sq_sum_le_of_levels
#print axioms YangMills.TrackSX.defect_two_le
#print axioms YangMills.TrackSX.uniform_gap_of_enclosure
