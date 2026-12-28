import YangMills.TrackES.Narrow
import YangMills.TrackC.StrongCoupling

/-!
# Track CN, part 3: Track C's gauge fixing for a general class potential

`h` continuous, `0 ≤ h ≤ 2`, invariant under conjugation (`Cls h`); the weight is `exp (-β h)`. `Fh_bound_fix`: the defect of the box `L`
is at most `#plaquettes · 8 s^{-(R-1)} β` if `12 tanh β · s < 1`, against `18 β s < 1` in Track ES.

Adapted from Track C (`GaugeFix`, `Compare`, `StrongCoupling`) and Track ES (`Gibbs`), which follow the vendor files
`DobWilson`, `DobSlab`, `DobSeed` (MIT, José Cláudio da Silva Junior), with the Wilson plaquette term replaced by `h`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function Set
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob Dob.Wilson Dob.Geom Dob.Slab

noncomputable section

namespace YangMills.TrackCN

open YangMills.TrackC YangMills.TrackES

variable {d : ℕ} {G : UGroup d} {h : G.carrier → ℝ}

/-- Invariance under conjugation. -/
def Cls (h : G.carrier → ℝ) : Prop := ∀ g u, h (g * u * g⁻¹) = h u

section Gauge

variable {Site : Type*} [Lattice4D Site]

theorem pt_gauge (ch : Cls h) (g : GaugeTransformation G Site) (U : GaugeConfig G Site) (p : Plaquette Site) :
    pt h (gaugeAction g U) p = pt h U p := by
  have hs := Lattice4D.shift_comm p.site p.dir1 p.dir2
  unfold pt
  rw [← ch (g p.site) (plaquetteHolonomy U p)]
  congr 1
  simp only [plaquetteHolonomy, gaugeAction, hs]
  group

variable [DecidableEq Site] [Fintype Site] (C : Coord Site)

theorem pt_gfix (ch : Cls h) (U : GaugeConfig G Site) (p : Plaquette Site) :
    pt h (C.gfix U) p = pt h U p := pt_gauge ch _ _ _

theorem actH_gauge (ch : Cls h) (β : ℝ) (g : GaugeTransformation G Site) (U : GaugeConfig G Site) :
    actH h β (gaugeAction g U) = actH h β U := by
  unfold actH; simp only [pt_gauge ch]

/-- Influence of the link `j` on the kernel at `i`: at most `tanh β` per shared plaquette. -/
theorem infl_tanh (hh : Term h) {β : ℝ} (hβ : 0 ≤ β) {i j : Link Site} (hji : j ≠ i)
    (x : GaugeConfig G Site) (t : G.carrier) :
    ∫ s, |kerH h β i (update x j t) s - kerH h β i x s| ∂(haarG G)
      ≤ 2 * (Real.tanh β * (mult i j : ℝ)) := by
  have hω : 0 ≤ 2 * 2 * β * (mult i j : ℝ) := by positivity
  have h1 := condK_infl_tanh (haarG G) (hh.cont_actH (X := Site) β) i j hω (fun x t s s' =>
    osc_local (fun p U => pt h U p) plaqSupp hβ (fun p U => hh.pt_nonneg U p)
      (fun p U => hh.pt_le_two U p) (fun p U ℓ t h' => pt_update_of_not_mem p U ℓ t h') hji x t s s') x t
  have h' := tanh_nat_mul_le hβ (mult i j)
  rw [show 2 * 2 * β * (mult i j : ℝ) / 4 = (mult i j : ℝ) * β by ring] at h1
  unfold kerH
  linarith

/-- The gauge-fixed kernel. -/
def fixH (h : G.carrier → ℝ) (β : ℝ) (i : Link Site) (U : GaugeConfig G Site) : G.carrier → ℝ :=
  kerH h β i (C.freeze U)

theorem continuous_fixH (hh : Term h) (β : ℝ) (i : Link Site) : Continuous (fixH C h β i).uncurry := by
  have h1 : Continuous (kerH (X := Site) h β i).uncurry :=
    continuous_condK (haarG G) (hh.cont_actH β) i
  have hp : Continuous fun p : GaugeConfig G Site × G.carrier => (C.freeze p.1, p.2) :=
    (C.continuous_freeze.comp continuous_fst).prodMk continuous_snd
  have := h1.comp hp
  exact this

theorem Kop_gfixH (ch : Cls h) (β : ℝ) {i : Link Site} (hi : ¬ C.Frozen i) (g : GaugeConfig G Site → ℝ)
    (U : GaugeConfig G Site) :
    Kop (haarG G) (fixH C h β i) i g (C.gfix U)
      = Kop (haarG G) (kerH h β i) i (fun V => g (C.gfix V)) U := by
  set a := C.hol U i.site
  set b := (C.hol U (Lattice4D.shift i.site i.dir))⁻¹
  have sub : ∀ f : G.carrier → ℝ, ∫ s, f (a * s * b) ∂(haarG G) = ∫ s, f s ∂(haarG G) := by
    intro f
    rw [integral_mul_left_eq_self (μ := haarG G) (fun s => f (s * b)) a]
    exact integral_mul_right_eq_self f b
  have act : ∀ s, actH h β (update (C.gfix U) i (a * s * b))
      = actH h β (update U i s) := by
    intro s; rw [← C.gfix_update U hi]; exact actH_gauge ch _ _ _
  have hZ : condZ (haarG G) (actH h β) i (C.gfix U)
      = condZ (haarG G) (actH h β) i U := by
    unfold condZ
    rw [← sub]; simp only [act]
  have hk : ∀ s, fixH C h β i (C.gfix U) (a * s * b) = kerH h β i U s := by
    intro s
    unfold fixH kerH condK
    rw [C.freeze_gfix, hZ, act]
  unfold Kop
  rw [← sub]
  congr 1; funext s
  rw [hk]; beta_reduce; rw [C.gfix_update U hi]

theorem fix_invariantH (hh : Term h) (ch : Cls h) (β : ℝ) {i : Link Site} (hi : ¬ C.Frozen i)
    (μ : Measure (GaugeConfig G Site)) [IsProbabilityMeasure μ]
    (hμ : ∀ g : GaugeConfig G Site → ℝ, Continuous g →
      ∫ U, Kop (haarG G) (kerH h β i) i g U ∂μ = ∫ U, g U ∂μ)
    {g : GaugeConfig G Site → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (fixH C h β i) i g U ∂(μ.map C.gfix) = ∫ U, g U ∂(μ.map C.gfix) := by
  have hm := (C.continuous_gfix (G := G)).measurable.aemeasurable (μ := μ)
  have hkc := continuous_fixH C hh β i
  rw [integral_map hm (continuous_Kop' _ hkc i hg).aestronglyMeasurable,
    integral_map hm hg.aestronglyMeasurable]
  simp only [Kop_gfixH C ch β hi]
  exact hμ _ (hg.comp C.continuous_gfix)

theorem fixed_kerDataH (hh : Term h) {β : ℝ} (hβ : 0 ≤ β) (J : Finset (Link Site))
    (hJ : ∀ i ∈ J, ¬ C.Frozen i) :
    KerDataTV (haarG G) (fun i => fixH C h β i) J (C.fixCoef β) := by
  have hV := hh.cont_actH (X := Site) β
  refine ⟨fun i _ => continuous_fixH C hh β i, fun i _ x s => condK_nonneg _ hV i _ s,
    fun i _ x => condK_norm _ hV i _, fun i hi x t => ?_, fun i hi x j t hji => ?_, fun i j => ?_⟩
  · unfold fixH
    rw [C.freeze_update _ (hJ i hi)]; exact condK_indep _ i _ _
  · unfold fixH Coord.fixCoef
    by_cases hj : C.Frozen j
    · simp [C.freeze_update_frozen x hj, hj]
    · rw [C.freeze_update _ hj, if_neg (by tauto)]
      exact infl_tanh hh hβ hji _ t
  · unfold Coord.fixCoef; split_ifs
    · exact le_rfl
    · exact mul_nonneg (tanh_nonneg' hβ) (Nat.cast_nonneg _)

end Gauge

theorem slab_invariantH {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (hh : Term h) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hRL : 2 * R + 1 ≤ L) (hL1 : 1 < L) (hS : ∀ k, 1 < S k) (t₀ : ZMod (2 * L))
    {i : Link (RTorus (2 * L) S)} (h1 : 1 ≤ kk t₀ R i) (h2 : kk t₀ R i ≤ 2 * R - 1)
    {g : GaugeConfig G (RTorus (2 * L) S) → ℝ} (hg : Continuous g) :
    ∫ x, Kop (haarG G) (kerH h β i) i g x ∂((gibbs h (RTorus L S) β).map (slabMap t₀ R))
      = ∫ x, g x ∂((gibbs h (RTorus L S) β).map (slabMap t₀ R)) := by
    have hRL' : 2 * R < L := by omega
    have hR2 : 2 * R < 2 * L := by omega
    have hi2 : kk t₀ R i ≤ 2 * R := by omega
    have hKc : Continuous (Kop (haarG G) (kerH h β i) i g) :=
      continuous_Kop' _ ((hh.kerData hβ {i}).cont i
        (Finset.mem_singleton_self i)) i hg
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable hKc.aestronglyMeasurable,
      integral_map (continuous_slabMap _ _).measurable.aemeasurable hg.aestronglyMeasurable]
    have hpt : ∀ U, Kop (haarG G) (kerH h β i) i g (slabMap t₀ R U)
        = Kop (haarG G) (kerH h β (homL cov i)) (homL cov i)
            (fun U => g (slabMap t₀ R U)) U := by
      intro U
      have hk : kerH h β i (slabMap t₀ R U) = kerH h β (homL cov i) U := by
        apply kerH_cover hL1 hS
        intro p hp ℓ' hℓ'
        have ht := time_diff_of_mem_supp hp hℓ'
        have hn := kk_neighbor hR2 h1 h2 ht
        have : kk t₀ R ℓ' ≤ 2 * R := by omega
        simp only [slabMap, if_pos this]
      simp only [Kop, hk, slabMap_update hRL' U hi2]
    simp only [hpt]
    exact hh.gibbs_invariant (homL cov i) (hg.comp (continuous_slabMap _ _))

theorem plaq_compare_fixH (hh : Term h) (ch : Cls h) {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β s : ℝ} (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 12 * Real.tanh β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, pt h U p₀ ∂(gibbs h (RTorus (2 * L) S) β)
      - ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β)|
      ≤ 8 * (s⁻¹) ^ (R - 1) := by
  classical
  haveI := hh.isProb (X := RTorus (2 * L) S) β
  haveI := hh.isProb (X := RTorus L S) β
  have hL1 : 1 < L := by omega
  have hS1 : ∀ k, 1 < S k := fun k => by have := hS k; omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  let C : Coord (RTorus (2 * L) S) := boxC p₀.site R
  have hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ := by
    intro μ
    induction μ using Fin.cases with
    | zero => show 2 * R + 1 ≤ 2 * L; omega
    | succ k => exact hS k
  have hc0 : ∀ μ, C.c μ p₀.site = R := fun μ =>
    boxC_center p₀.site (by omega) (fun k => by have := hS k; omega) μ
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, ∀ μ, C.c μ ℓ.site = R ∨ C.c μ ℓ.site = R + 1 := by
    intro ℓ hℓ μ
    have h1 := hc0 μ
    have h2 := hsz μ
    rcases coord_of_mem C hℓ μ with h | h | h <;> omega
  have hkk : ∀ ℓ : Link (RTorus (2 * L) S), kk p₀.site.1 R ℓ = C.c 0 ℓ.site := fun ℓ => rfl
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => Inside C R ℓ ∧ ¬ C.Frozen ℓ
  have hJF : ∀ i ∈ J, ¬ C.Frozen i := fun i hi => (Finset.mem_filter.mp hi).2.2
  have hJI : ∀ i ∈ J, Inside C R i := fun i hi => (Finset.mem_filter.mp hi).2.1
  let w : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if C.Frozen ℓ then 1 else (s⁻¹) ^ depth C R ℓ.site
  let δ : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if ℓ ∈ plaqSupp p₀ ∧ ¬ C.Frozen ℓ then 2 else 0
  let μ₂ := (gibbs h (RTorus (2 * L) S) β).map (C.gfix (G := G))
  let ν₀ := (gibbs h (RTorus L S) β).map (slabMap (G := G) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  let ν := ν₀.map (C.gfix (G := G))
  have hgm : ∀ ρ : Measure (GaugeConfig G (RTorus (2 * L) S)), AEMeasurable (C.gfix (G := G)) ρ :=
    fun ρ => C.continuous_gfix.measurable.aemeasurable
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hgm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hgm _)
  have hJ : J.Nonempty := by
    have hin : ∀ ν : Fin 4, Inside C R ⟨p₀.site, ν⟩ := fun ν μ => by
      have := hc0 μ
      show 1 ≤ C.c μ p₀.site ∧ C.c μ p₀.site ≤ 2 * R - 1
      omega
    by_cases h : C.dirAt p₀.site = p₀.dir1
    · refine ⟨⟨p₀.site, p₀.dir2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _, ?_⟩⟩
      intro hf; exact p₀.h_lt.ne (h.symm.trans hf.1)
    · exact ⟨⟨p₀.site, p₀.dir1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _,
        fun hf => h hf.1⟩⟩
  have hK := fixed_kerDataH C hh hβ J hJF
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact one_pos
    · exact pow_pos hsinv0 _
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [w]
    split_ifs with hF
    · exact le_rfl
    · have hI : ¬ Inside C R j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hF⟩)
      unfold Inside at hI
      push Not at hI
      obtain ⟨μ, hμ⟩ := hI
      have h0 : dep R (C.c μ j.site) = 0 := by
        unfold dep
        by_cases h1 : 1 ≤ C.c μ j.site
        · have := hμ h1; omega
        · omega
      have : depth C R j.site = 0 := by
        have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ j.site)) (Finset.mem_univ μ)
        unfold depth; omega
      rw [this, pow_zero]
  have hstep : ∀ i ∈ J, ∀ j, C.fixCoef β i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    have hjF : ¬ C.Frozen j := by
      intro hf; apply hc; unfold Coord.fixCoef; rw [if_pos (Or.inr hf)]
    obtain ⟨p, hp, hpj⟩ := mem_of_fixCoef_ne hc
    simp only [w, if_neg hjF, if_neg (hJF i hi)]
    have hd : depth C R i.site ≤ depth C R j.site + 1 := by
      obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun μ : Fin 4 => dep R (C.c μ j.site))
      have h1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
      have h2 := inside_neighbor C hsz (hJI i hi) hp hpj μ
      have h3 : dep R (C.c μ i.site) ≤ dep R (C.c μ j.site) + 1 := by unfold dep; omega
      unfold depth; rw [hμ]; exact h1.trans h3
    calc (s⁻¹) ^ depth C R j.site = s * (s⁻¹) ^ (depth C R j.site + 1) := by
          rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      _ ≤ s * (s⁻¹) ^ depth C R i.site :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hsinv0.le hsinv1 hd) (by linarith)
  have hθ' : ∀ i ∈ J, ∑ j, C.fixCoef β i j * w j ≤ (12 * Real.tanh β * s) * w i := by
    intro i hi
    calc ∑ j, C.fixCoef β i j * w j ≤ ∑ j, C.fixCoef β i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : C.fixCoef β i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, C.fixCoef β i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (12 * Real.tanh β) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_fixCoef_le C hsz hβ (hJI i hi) (hJF i hi))
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (12 * Real.tanh β * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (fixH C h β i) i g x ∂μ₂ = ∫ x, g x ∂μ₂ :=
    fun i hi g hg => fix_invariantH C hh ch β (hJF i hi) _ (fun f hf => hh.gibbs_invariant i hf) hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig G (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG G) (fixH C h β i) i g x ∂ν = ∫ x, g x ∂ν :=
    fun i hi g hg => fix_invariantH C hh ch β (hJF i hi) _ (fun f hf =>
      slab_invariantH hh hβ hRL hL1 hS1 _ (by rw [hkk]; exact (hJI i hi 0).1)
        (by rw [hkk]; exact (hJI i hi 0).2) hf) hg
  -- the observable, read off the frozen configuration
  let g₀ : GaugeConfig G (RTorus (2 * L) S) → ℝ := fun U => pt h (C.freeze U) p₀
  have hg : Continuous g₀ := (hh.cont_pt p₀).comp C.continuous_freeze
  have hgf : ∀ U, g₀ (C.gfix U) = pt h U p₀ := fun U => by
    show pt h (C.freeze (C.gfix U)) p₀ = _
    rw [C.freeze_gfix, pt_gfix C ch]
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> norm_num
  have hosc : OscBound g₀ δ := by
    intro x j t
    show |pt h (C.freeze (update x j t)) p₀ - pt h (C.freeze x) p₀| ≤ δ j
    by_cases hF : C.Frozen j
    · rw [C.freeze_update_frozen x hF, sub_self, abs_zero]; exact hδ0 j
    · rw [C.freeze_update x hF]
      by_cases hj : j ∈ plaqSupp p₀
      · simp only [δ, if_pos (And.intro hj hF)]
        have := hh.pt_nonneg (update (C.freeze x) j t) p₀
        have := hh.pt_le_two (update (C.freeze x) j t) p₀
        have := hh.pt_nonneg (C.freeze x) p₀
        have := hh.pt_le_two (C.freeze x) p₀
        rw [abs_le]; constructor <;> linarith
      · rw [pt_update_of_not_mem p₀ _ j t hj, sub_self, abs_zero]; exact hδ0 j
  have key := compare_tv (haarG G) hJ hK hθ hθ' hwpos hwb μ₂ ν hμ hν hg hδ0 hosc
  have hμg : ∫ x, g₀ x ∂μ₂ = ∫ U, pt h U p₀ ∂(gibbs h (RTorus (2 * L) S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
  have hνg : ∫ x, g₀ x ∂ν
      = ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable
      (hh.cont_pt p₀).aestronglyMeasurable]
    congr 1; funext U
    rw [← pt_pullback cov_shift]
    apply pt_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by
      rw [hkk]; rcases hk0 ℓ hℓ 0 with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hμg, hνg] at key
  refine key.trans ?_
  unfold Phi
  rw [← Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
    (fun j _ hj => by simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ _ => hj h.1), mul_zero])]
  calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * 2 := by
        apply Finset.sum_le_sum; intro j hj
        by_cases hF : C.Frozen j
        · simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ ¬ C.Frozen j => h.2 hF), mul_zero]
          positivity
        · simp only [δ, if_pos (And.intro hj hF), w, if_neg hF]
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          apply pow_le_pow_of_le_one hsinv0.le hsinv1
          unfold depth
          apply Finset.le_inf'
          intro μ _
          unfold dep
          rcases hk0 j hj μ with h | h <;> rw [h] <;> omega
    _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * ((s⁻¹) ^ (R - 1) * 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_plaqSupp_le p₀
    _ = 8 * (s⁻¹) ^ (R - 1) := by ring

/-- **The defect of a general class weight at strong coupling, gauge fixed.** -/
theorem Fh_bound_fix (hh : Term h) (ch : Cls h) {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {β s : ℝ}
    (hβ : 0 ≤ β) (hs : 1 ≤ s) (hθ : 12 * Real.tanh β * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k) :
    |Fh h L S β| ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (8 * (s⁻¹) ^ (R - 1))) * β := by
  have hbd : ∀ b ∈ Ico (0 : ℝ) β, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, pt h U p ∂(gibbs h (RTorus (2 * L) S) b)
          - ∫ U, pt h U (homP cov p) ∂(gibbs h (RTorus L S) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) : ℝ) * (8 * (s⁻¹) ^ (R - 1)) := by
    intro b hb
    have hθb : 12 * Real.tanh b * s < 1 := by
      have := mul_le_mul_of_nonneg_right (tanh_mono' hb.2.le) (show 0 ≤ s by linarith)
      linarith
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ => plaq_compare_fixH hh ch hb.1 hs hθb hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b _ => (hh.hasDerivAt_Fh (L := L) (S := S) b).hasDerivWithinAt) hbd β ⟨hβ, le_rfl⟩
  rw [Fh_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

end YangMills.TrackCN

#print axioms YangMills.TrackCN.Fh_bound_fix
