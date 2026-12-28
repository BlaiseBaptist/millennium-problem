import Mathlib

/-!
# Track OD: disorder of colour directions does not bound the drop

SU(2) is the group of unit quaternions. A cell with class angle `θ` and colour direction `n` (a unit
imaginary quaternion) is `cell θ n = cos θ + sin θ n`. Its half trace is the real part.

* `re_glue`: the half trace of a glued pair sees the directions only through their cosine.
* `mean_glue_blind`: if the cosine has mean zero, the mean half trace is `cos θ₁ cos θ₂`. Its second
  moment, the alignment, does not enter: aligned with random sign and independent give the same drop.
* `same_alignment_opposite`: two pairs with the same class angles and the same squared cosine `1/3`, the
  value for independent directions. One glued cell is stiffer than each factor, the other is softer.
* `no_uniform_drop`: the limit argument that refutes `drop ≥ c * disorder` with a uniform `c`.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory
open scoped Quaternion

noncomputable section

namespace YangMills.TrackOD

/-- A cell: class angle `θ`, colour direction `n`. -/
def cell (θ : ℝ) (n : ℍ[ℝ]) : ℍ[ℝ] := (Real.cos θ : ℍ[ℝ]) + (Real.sin θ : ℍ[ℝ]) * n

/-- Cosine between two directions. -/
def dir (n m : ℍ[ℝ]) : ℝ := n.imI * m.imI + n.imJ * m.imJ + n.imK * m.imK

theorem re_cell (θ : ℝ) {n : ℍ[ℝ]} (hn : n.re = 0) : (cell θ n).re = Real.cos θ := by
  simp [cell, hn]

theorem re_glue (θ₁ θ₂ : ℝ) {n m : ℍ[ℝ]} (hn : n.re = 0) (hm : m.re = 0) :
    (cell θ₁ n * cell θ₂ m).re =
      Real.cos θ₁ * Real.cos θ₂ - Real.sin θ₁ * Real.sin θ₂ * dir n m := by
  simp [cell, dir, hn, hm]
  ring

/-- The mean half trace of a glued pair is blind to the alignment. -/
theorem mean_glue_blind {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (θ₁ θ₂ : ℝ) (n m : Ω → ℍ[ℝ]) (hn : ∀ ω, (n ω).re = 0) (hm : ∀ ω, (m ω).re = 0)
    (hi : Integrable (fun ω => dir (n ω) (m ω)) μ) (h0 : ∫ ω, dir (n ω) (m ω) ∂μ = 0) :
    ∫ ω, (cell θ₁ (n ω) * cell θ₂ (m ω)).re ∂μ = Real.cos θ₁ * Real.cos θ₂ := by
  simp_rw [fun ω => re_glue θ₁ θ₂ (hn ω) (hm ω)]
  rw [integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul (Real.sin θ₁ * Real.sin θ₂), h0]
  simp

/-- Same class angles, same squared cosine `1/3`: one pair is stiffer than its factors, one softer. -/
theorem same_alignment_opposite {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    ∃ n m m' : ℍ[ℝ], n.re = 0 ∧ m.re = 0 ∧ m'.re = 0 ∧ dir n n = 1 ∧ dir m m = 1 ∧ dir m' m' = 1 ∧
      dir n m ^ 2 = 1 / 3 ∧ dir n m' ^ 2 = 1 / 3 ∧
      (cell θ n).re < (cell θ n * cell θ m).re ∧ (cell θ n * cell θ m').re < (cell θ n).re := by
  have h3 : Real.sqrt (1 / 3) ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h4 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt (1 / 3)
  set r := Real.sqrt (2 / 3)
  have hs : 1 / 2 < s := by
    have : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq θ
  have hc1 : Real.cos θ < 1 := by nlinarith
  have a : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]).re = 0 := rfl
  have b : (⟨0, -s, r, 0⟩ : ℍ[ℝ]).re = 0 := rfl
  have b' : (⟨0, s, r, 0⟩ : ℍ[ℝ]).re = 0 := rfl
  have d : dir ⟨0, 1, 0, 0⟩ ⟨0, -s, r, 0⟩ = -s := by simp [dir]
  have d' : dir ⟨0, 1, 0, 0⟩ ⟨0, s, r, 0⟩ = s := by simp [dir]
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, -s, r, 0⟩, ⟨0, s, r, 0⟩, a, b, b', by simp [dir],
    by simp only [dir]; nlinarith, by simp only [dir]; nlinarith, by rw [d, neg_sq, h3],
    by rw [d', h3], ?_, ?_⟩
  · rw [re_glue θ θ a b, re_cell θ a, d]
    have h2 : Real.sin θ * Real.sin θ = (1 - Real.cos θ) * (1 + Real.cos θ) := by nlinarith
    rw [h2]
    nlinarith [mul_pos (sub_pos.2 hc1) (by linarith : (0 : ℝ) < 1 + Real.cos θ),
      mul_pos (sub_pos.2 hc1) (sub_pos.2 hc1),
      mul_pos (mul_pos (sub_pos.2 hc1) (by linarith : (0 : ℝ) < 1 + Real.cos θ)) (sub_pos.2 hs)]
  · rw [re_glue θ θ a b', re_cell θ a, d']
    nlinarith [mul_pos (mul_pos hs0 hs0) (by linarith : 0 < s), mul_pos hc0 (sub_pos.2 hc1)]

/-- If at each `L` the drop has a weak-coupling limit `δ L`, the disorder stays at least `a > 0`, and
`δ L` gets below every positive number, then no `c > 0` works for all large `β` and all large `L`. -/
theorem no_uniform_drop {drop dis : ℝ → ℕ → ℝ} {δ : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hdrop : ∀ L, Tendsto (fun β => drop β L) atTop (𝓝 (δ L)))
    (hdis : ∀ L, ∀ᶠ β in atTop, a ≤ dis β L)
    (hδ : ∀ ε > 0, ∀ L₀, ∃ L ≥ L₀, δ L < ε) :
    ¬ ∃ c > 0, ∃ L₀, ∀ L ≥ L₀, ∀ᶠ β in atTop, c * dis β L ≤ drop β L := by
  rintro ⟨c, hc, L₀, h⟩
  obtain ⟨L, hL, hlt⟩ := hδ (c * a) (mul_pos hc ha) L₀
  obtain ⟨β, h1, h2, h3⟩ :=
    ((h L hL).and ((hdis L).and ((hdrop L).eventually (gt_mem_nhds hlt)))).exists
  nlinarith [mul_le_mul_of_nonneg_left h2 hc.le]

end YangMills.TrackOD

#print axioms YangMills.TrackOD.mean_glue_blind
#print axioms YangMills.TrackOD.same_alignment_opposite
#print axioms YangMills.TrackOD.no_uniform_drop
