import YangMills.TrackW.Interp

/-!
# Track W: the free slab is the same in the `2L` and the `L` torus

`slabIn p₀ R`: the plaquettes of `RTorus (2L) S` all of whose links lie in the time slab of radius
`R` around `p₀`. With outer coupling `0` the layered measure only sees the slab, and the slab embeds
in `RTorus L S` through the covering map `cov` (`2R < L`).

* `haar_slab`: Haar integrals of slab-local functions agree through `slabMap`.
* `ex_slab`: `ex (slabIn p₀ R) b 0 f = ex (image of slabIn) b 0 (f ∘ slabMap)` for slab-local `f`.
* `ex_slab_plaq`: the case `f = plaq p₀`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open MeasureTheory Set Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob Dob.Wilson Dob.Geom Dob.Seed Dob.Slab

namespace YangMills.TrackW

variable {d : ℕ} {G : UGroup d}
variable {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- `g` only depends on the links of the slab. -/
def SlabLocal (t₀ : ZMod (2 * L)) (R : ℕ) (g : GaugeConfig G (RTorus (2 * L) S) → ℝ) : Prop :=
  ∀ U U' : GaugeConfig G (RTorus (2 * L) S),
    (∀ ℓ : Link (RTorus (2 * L) S), kk t₀ R ℓ ≤ 2 * R → U ℓ = U' ℓ) → g U = g U'

/-- **Haar measure on the slab.** -/
theorem haar_slab {t₀ : ZMod (2 * L)} {R : ℕ} (hRL : 2 * R < L)
    {g : GaugeConfig G (RTorus (2 * L) S) → ℝ} (hg : Continuous g) (hloc : SlabLocal t₀ R g) :
    ∫ U, g (slabMap t₀ R U) ∂(haarConfigG G (Site := RTorus L S))
      = ∫ V, g V ∂(haarConfigG G (Site := RTorus (2 * L) S)) := by
  classical
  set μ := haarConfigG G (Site := RTorus (2 * L) S)
  set ν := (haarConfigG G (Site := RTorus L S)).map (slabMap (G := G) (S := S) t₀ R)
  haveI : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  have hνg : ∫ V, g V ∂ν = ∫ U, g (slabMap t₀ R U) ∂(haarConfigG G (Site := RTorus L S)) :=
    integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable
  rw [← hνg]
  let J : Finset (Link (RTorus (2 * L) S)) := Finset.univ.filter fun ℓ => kk t₀ R ℓ ≤ 2 * R
  by_cases hJ : J.Nonempty
  swap
  · have hconst : ∀ U, g U = g (fun _ => 1) := fun U => hloc _ _ fun ℓ hℓ =>
      (hJ ⟨ℓ, by simp [J, hℓ]⟩).elim
    simp only [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  obtain ⟨M, hM⟩ : ∃ M, ∀ U, |g U| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact ⟨M, fun U => hM U (mem_univ U)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => 1)
  let k : Link (RTorus (2 * L) S) → GaugeConfig G (RTorus (2 * L) S) → G.carrier → ℝ :=
    fun _ _ _ => 1
  have hK : KerDataTV (haarG G) k J (fun _ _ => 0) :=
    ⟨fun _ _ => continuous_const, fun _ _ _ _ => zero_le_one, fun _ _ _ => by simp [k],
      fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp [k], fun _ _ => le_rfl⟩
  have hKop : ∀ (i : Link (RTorus (2 * L) S)) (g' : GaugeConfig G (RTorus (2 * L) S) → ℝ) x,
      Kop (haarG G) (k i) i g' x = ∫ s, g' (update x i s) ∂(haarG G) := by
    intro i g' x; simp [Kop, k]
  have hμ : ∀ i ∈ J, ∀ g' : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g' →
      ∫ x, Kop (haarG G) (k i) i g' x ∂μ = ∫ x, g' x ∂μ := by
    intro i _ g' hg'
    simp only [hKop]
    exact integral_resample (haarG G) i hg'
  have hν : ∀ i ∈ J, ∀ g' : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g' →
      ∫ x, Kop (haarG G) (k i) i g' x ∂ν = ∫ x, g' x ∂ν := by
    intro i hi g' hg'
    have hi2 : kk t₀ R i ≤ 2 * R := by simpa [J] using hi
    have hKc : Continuous (Kop (haarG G) (k i) i g') :=
      continuous_Kop' _ (hK.cont i hi) i hg'
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
      integral_map (continuous_slabMap _ _).measurable.aemeasurable hg'.aestronglyMeasurable]
    simp only [hKop, slabMap_update hRL _ hi2]
    exact integral_resample (haarG G) (homL cov i)
      (f := fun U => g' (slabMap t₀ R U)) (hg'.comp (continuous_slabMap _ _))
  let δ : Link (RTorus (2 * L) S) → ℝ := fun j => if j ∈ J then 2 * M else 0
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> positivity
  have hosc : OscBound g δ := by
    intro x j t
    simp only [δ]
    split_ifs with hj
    · have h1 := abs_le.mp (hM (update x j t)); have h2 := abs_le.mp (hM x)
      rw [abs_le]; constructor <;> linarith
    · have : g (update x j t) = g x := hloc _ _ fun ℓ hℓ => by
        have hne : ℓ ≠ j := fun h => hj (by simp [J, ← h, hℓ])
        rw [update_of_ne hne]
      rw [this, sub_self, abs_zero]
  set N : ℝ := (Fintype.card (Link (RTorus (2 * L) S)) : ℝ)
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ ε * (2 * M * N) := by
    intro ε hε hε1
    let w : Link (RTorus (2 * L) S) → ℝ := fun j => if j ∈ J then ε else 1
    have hwpos : ∀ j, 0 < w j := by intro j; simp only [w]; split_ifs <;> linarith
    have hwb : ∀ j ∉ J, 1 ≤ w j := by intro j hj; simp only [w, if_neg hj]; exact le_rfl
    have h := compare_tv (haarG G) hJ hK (θ := 0) (w := w) zero_lt_one
      (fun i _ => by simp) hwpos hwb μ ν hμ hν hg hδ0 hosc
    refine h.trans ?_
    unfold Phi
    calc ∑ j, w j * δ j ≤ ∑ _j : Link (RTorus (2 * L) S), ε * (2 * M) := by
          apply Finset.sum_le_sum; intro j _
          simp only [w, δ]
          split_ifs
          · exact le_rfl
          · rw [mul_zero]; positivity
      _ = ε * (2 * M * N) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; ring
  have hx : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ 0 := by
    by_contra hne
    rw [not_le] at hne
    set a := |∫ x, g x ∂μ - ∫ x, g x ∂ν|
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have hKpos : 0 < 2 * M * N + 1 := by positivity
    have hε : 0 < min 1 (a / (2 * (2 * M * N + 1))) := lt_min one_pos (by positivity)
    have h := key _ hε (min_le_left _ _)
    have h2 : min 1 (a / (2 * (2 * M * N + 1))) * (2 * M * N)
        ≤ a / (2 * (2 * M * N + 1)) * (2 * M * N + 1) :=
      mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
    have h3 : a / (2 * (2 * M * N + 1)) * (2 * M * N + 1) = a / 2 := by field_simp
    linarith
  have := abs_nonpos_iff.mp hx
  linarith

/-- Plaquettes inside the time slab of radius `R` around `p₀`. -/
noncomputable def slabIn (p₀ : Plaquette (RTorus (2 * L) S)) (R : ℕ) :
    Finset (Plaquette (RTorus (2 * L) S)) := by
  classical
  exact Finset.univ.filter fun p => ∀ ℓ ∈ plaqSupp p, kk p₀.site.1 R ℓ ≤ 2 * R

theorem mem_slabIn {p₀ p : Plaquette (RTorus (2 * L) S)} {R : ℕ} :
    p ∈ slabIn p₀ R ↔ ∀ ℓ ∈ plaqSupp p, kk p₀.site.1 R ℓ ≤ 2 * R := by
  classical
  simp [slabIn]

theorem self_mem_slabIn (p₀ : Plaquette (RTorus (2 * L) S)) {R : ℕ} (hR : 1 ≤ R)
    (hRL : 2 * R + 1 ≤ L) : p₀ ∈ slabIn p₀ R := by
  rw [mem_slabIn]
  intro ℓ hℓ
  unfold kk
  rcases time_of_mem_supp hℓ with h | h <;> rw [h]
  · rw [sub_self, zero_add, ZMod.val_cast_of_lt (by omega)]; omega
  · rw [show p₀.site.1 + 1 - p₀.site.1 + (R : ZMod (2 * L)) = ((R + 1 : ℕ) : ZMod (2 * L)) by
      push_cast; ring, ZMod.val_cast_of_lt (by omega)]
    omega

theorem plaq_slab {p₀ p : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hp : p ∈ slabIn p₀ R)
    (U : GaugeConfig G (RTorus L S)) :
    plaqTerm (slabMap p₀.site.1 R U) p = plaqTerm U (homP cov p) := by
  rw [← plaqTerm_pullback cov_shift]
  apply plaqTerm_congr; intro ℓ hℓ
  simp only [slabMap, if_pos (mem_slabIn.mp hp ℓ hℓ)]

theorem plaq_local {p₀ p : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hp : p ∈ slabIn p₀ R) :
    SlabLocal (G := G) p₀.site.1 R fun U => plaqTerm U p :=
  fun _ _ h => plaqTerm_congr p fun ℓ hℓ => h ℓ (mem_slabIn.mp hp ℓ hℓ)

theorem homP_injOn {p₀ : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hRL : 2 * R < L) :
    Set.InjOn (homP (cov (L := L) (S := S))) (slabIn p₀ R) := by
  intro p hp p' hp' he
  have h1 := mem_slabIn.mp hp ⟨p.site, p.dir1⟩ (by simp [plaqSupp])
  have h2 := mem_slabIn.mp hp' ⟨p'.site, p'.dir1⟩ (by simp [plaqSupp])
  simp only [homP, Plaquette.mk.injEq] at he
  have hl : homL cov (⟨p.site, p.dir1⟩ : Link (RTorus (2 * L) S))
      = homL cov ⟨p'.site, p'.dir1⟩ := by
    simp only [homL, Link.mk.injEq]; exact ⟨he.1, he.2.1⟩
  have := cov_inj_slab hRL h1 h2 hl
  simp only [Link.mk.injEq] at this
  cases p; cases p'
  simp only [Plaquette.mk.injEq] at *
  exact ⟨this.1, he.2.1, he.2.2⟩

/-- The slab plaquettes seen in the `L` torus. -/
noncomputable def slabIn₁ (p₀ : Plaquette (RTorus (2 * L) S)) (R : ℕ) :
    Finset (Plaquette (RTorus L S)) := by
  classical
  exact (slabIn p₀ R).image (homP cov)

theorem actIn_slab {p₀ : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hRL : 2 * R < L)
    (U : GaugeConfig G (RTorus L S)) :
    actIn (slabIn p₀ R) (slabMap p₀.site.1 R U) = actIn (slabIn₁ p₀ R) U := by
  classical
  unfold actIn slabIn₁
  rw [Finset.sum_image (homP_injOn hRL)]
  exact Finset.sum_congr rfl fun p hp => plaq_slab hp U

theorem num_slab {p₀ : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hRL : 2 * R < L) (b : ℝ)
    {f : GaugeConfig G (RTorus (2 * L) S) → ℝ} (hf : Continuous f)
    (hloc : SlabLocal p₀.site.1 R f) :
    num (slabIn₁ p₀ R) b 0 (fun U => f (slabMap p₀.site.1 R U)) = num (slabIn p₀ R) b 0 f := by
  have hw : ∀ (In : Finset (Plaquette (RTorus (2 * L) S))) (V : GaugeConfig G (RTorus (2 * L) S)),
      wt In b 0 V = Real.exp (-(b * actIn In V)) := fun In V => by simp [wt]
  have hw₁ : ∀ (In : Finset (Plaquette (RTorus L S))) (V : GaugeConfig G (RTorus L S)),
      wt In b 0 V = Real.exp (-(b * actIn In V)) := fun In V => by simp [wt]
  have hc : Continuous fun V : GaugeConfig G (RTorus (2 * L) S) =>
      wt (slabIn p₀ R) b 0 V * f V := (continuous_wt _ b 0).mul hf
  have hl : SlabLocal p₀.site.1 R fun V : GaugeConfig G (RTorus (2 * L) S) =>
      wt (slabIn p₀ R) b 0 V * f V := by
    intro U U' h
    have : actIn (slabIn p₀ R) U = actIn (slabIn p₀ R) U' :=
      Finset.sum_congr rfl fun p hp => plaq_local hp U U' h
    simp only [hw, this, hloc U U' h]
  have := haar_slab hRL hc hl
  simp only [num]
  rw [← this]
  congr 1; funext U
  rw [hw, hw₁, actIn_slab hRL]

/-- **Free slab identity.** -/
theorem ex_slab {p₀ : Plaquette (RTorus (2 * L) S)} {R : ℕ} (hRL : 2 * R < L) (b : ℝ)
    {f : GaugeConfig G (RTorus (2 * L) S) → ℝ} (hf : Continuous f)
    (hloc : SlabLocal p₀.site.1 R f) :
    ex (slabIn₁ p₀ R) b 0 (fun U => f (slabMap p₀.site.1 R U)) = ex (slabIn p₀ R) b 0 f := by
  unfold ex
  rw [num_slab hRL b hf hloc,
    ← num_slab (G := G) hRL b (f := fun _ => 1) continuous_const fun _ _ _ => rfl]

theorem ex_slab_plaq (p₀ : Plaquette (RTorus (2 * L) S)) {R : ℕ} (hR : 1 ≤ R)
    (hRL : 2 * R + 1 ≤ L) (b : ℝ) :
    ex (slabIn₁ p₀ R) b 0 (fun U : GaugeConfig G (RTorus L S) => plaqTerm U (homP cov p₀))
      = ex (slabIn p₀ R) b 0 fun V : GaugeConfig G (RTorus (2 * L) S) => plaqTerm V p₀ := by
  have hp := self_mem_slabIn p₀ hR hRL
  rw [← ex_slab (G := G) (by omega) b (continuous_plaqTerm p₀) (plaq_local hp)]
  congr 1; funext U
  exact (plaq_slab hp U).symm

end YangMills.TrackW
