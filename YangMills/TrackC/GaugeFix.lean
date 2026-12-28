import YangMills.TrackC.Tilt

/-!
# Track C: gauge fixing along straight lines, and the kernels it leaves

`pat` assigns to each parity class of sites a direction such that every plaquette contains a link
`(x, pat x)` and `pat` is constant along each line it selects. Fixing those links to `1` by a
gauge transformation leaves at most 3 random links in every plaquette away from a seam, so a link
has `6 · 2 = 12` neighbours instead of 18.

* `Coord`: site coordinates with no wrap-around before `sz`.
* `gfix U`: the gauge-fixed configuration. It equals `1` on `Frozen` links (`gfix_frozen`).
* `Kop_gfix`: resampling an unfrozen link commutes with `gfix`.
* `fixed_kerDataTV`: Dobrushin data for the gauge-fixed kernels, zero influence from frozen links.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace YangMills.TrackC

open Dob Dob.Wilson

/-- The direction attached to a parity class of sites (found by computer search). -/
def pat (q : Fin 4 → Bool) : Fin 4 :=
  match q 0, q 1, q 2, q 3 with
  | false, false, false, false => 0
  | false, false, false, true => 1
  | false, false, true, false => 3
  | false, false, true, true => 3
  | false, true, false, false => 2
  | false, true, false, true => 1
  | false, true, true, false => 2
  | false, true, true, true => 0
  | true, false, false, false => 0
  | true, false, false, true => 2
  | true, false, true, false => 1
  | true, false, true, true => 2
  | true, true, false, false => 3
  | true, true, false, true => 3
  | true, true, true, false => 1
  | true, true, true, true => 0

/-- `pat` is constant along the line it selects. -/
theorem pat_line : ∀ q : Fin 4 → Bool, pat (update q (pat q) (!q (pat q))) = pat q := by
  decide

/-- Every plaquette contains a selected link. -/
theorem pat_plaq : ∀ (q : Fin 4 → Bool) (μ ν : Fin 4), μ ≠ ν →
    pat q = μ ∨ pat (update q μ (!q μ)) = ν ∨ pat (update q ν (!q ν)) = μ ∨ pat q = ν := by
  decide

/-- Natural-number coordinates on a lattice, wrapping to `0` only at `sz`. -/
structure Coord (Site : Type*) [Lattice4D Site] where
  c : Fin 4 → Site → ℕ
  sz : Fin 4 → ℕ
  step : ∀ μ x, c μ x + 1 < sz μ → c μ (Lattice4D.shift x μ) = c μ x + 1
  wrap : ∀ μ x, ¬ c μ x + 1 < sz μ → c μ (Lattice4D.shift x μ) = 0
  other : ∀ μ ν x, μ ≠ ν → c μ (Lattice4D.shift x ν) = c μ x
  inj : ∀ μ, Injective fun x : Site => Lattice4D.shift x μ
  surj : ∀ μ, Surjective fun x : Site => Lattice4D.shift x μ

variable {d : ℕ} {G : UGroup d}
variable {Site : Type*} [Lattice4D Site]

namespace Coord

variable (C : Coord Site)

/-- Parity class of a site. -/
def par (x : Site) : Fin 4 → Bool := fun μ => (C.c μ x).bodd

/-- Selected direction at a site. -/
def dirAt (x : Site) : Fin 4 := pat (C.par x)

/-- Links set to `1`: the selected link at each site, except across the seam. -/
def Frozen (ℓ : Link Site) : Prop := C.dirAt ℓ.site = ℓ.dir ∧ C.c ℓ.dir ℓ.site + 1 < C.sz ℓ.dir

theorem par_shift {x : Site} {μ : Fin 4} (h : C.c μ x + 1 < C.sz μ) :
    C.par (Lattice4D.shift x μ) = update (C.par x) μ (!C.par x μ) := by
  funext ν
  by_cases hν : ν = μ
  · subst hν; simp [par, C.step _ _ h]
  · simp [par, update_of_ne hν, C.other _ _ _ hν]

theorem dirAt_shift {x : Site} (h : C.c (C.dirAt x) x + 1 < C.sz (C.dirAt x)) :
    C.dirAt (Lattice4D.shift x (C.dirAt x)) = C.dirAt x := by
  unfold dirAt at h ⊢
  rw [C.par_shift h]; exact pat_line _

/-- Away from the seam every plaquette contains a frozen link. -/
theorem exists_frozen [DecidableEq Site] (p : Plaquette Site) (h : ∀ μ, C.c μ p.site + 1 < C.sz μ) :
    ∃ ℓ ∈ plaqSupp p, C.Frozen ℓ := by
  have hne : p.dir1 ≠ p.dir2 := p.h_lt.ne
  rcases pat_plaq (C.par p.site) p.dir1 p.dir2 hne with e | e | e | e
  · exact ⟨⟨p.site, p.dir1⟩, by simp [plaqSupp], e, h _⟩
  · refine ⟨⟨Lattice4D.shift p.site p.dir1, p.dir2⟩, by simp [plaqSupp], ?_, ?_⟩
    · show pat (C.par _) = _
      rw [C.par_shift (h _)]; exact e
    · show C.c p.dir2 _ + 1 < _
      rw [C.other _ _ _ hne.symm]; exact h _
  · refine ⟨⟨Lattice4D.shift p.site p.dir2, p.dir1⟩, by simp [plaqSupp], ?_, ?_⟩
    · show pat (C.par _) = _
      rw [C.par_shift (h _)]; exact e
    · show C.c p.dir1 _ + 1 < _
      rw [C.other _ _ _ hne]; exact h _
  · exact ⟨⟨p.site, p.dir2⟩, by simp [plaqSupp], e, h _⟩

/-- Backward shift. -/
noncomputable def back (μ : Fin 4) : Site → Site := surjInv (C.surj μ)

theorem shift_back (μ : Fin 4) (x : Site) : Lattice4D.shift (C.back μ x) μ = x :=
  surjInv_eq (C.surj μ) x

theorem back_shift (μ : Fin 4) (x : Site) : C.back μ (Lattice4D.shift x μ) = x :=
  C.inj μ (C.shift_back μ _)

/-- Product of the `n` links before `x` in direction `μ`. -/
noncomputable def line (U : GaugeConfig G Site) (μ : Fin 4) : ℕ → Site → G.carrier
  | 0, _ => 1
  | n + 1, x => line U μ n (C.back μ x) * U ⟨C.back μ x, μ⟩

/-- The gauge transformation that trivializes the frozen links. -/
noncomputable def hol (U : GaugeConfig G Site) : GaugeTransformation G Site :=
  fun x => C.line U (C.dirAt x) (C.c (C.dirAt x) x) x

/-- The gauge-fixed configuration. -/
noncomputable def gfix (U : GaugeConfig G Site) : GaugeConfig G Site := gaugeAction (C.hol U) U

theorem gfix_frozen (U : GaugeConfig G Site) {ℓ : Link Site} (h : C.Frozen ℓ) :
    C.gfix U ℓ = 1 := by
  obtain ⟨x, μ⟩ := ℓ
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  subst h1
  have e : C.hol U (Lattice4D.shift x (C.dirAt x)) = C.hol U x * U ⟨x, C.dirAt x⟩ := by
    unfold hol
    rw [C.dirAt_shift h2, C.step _ _ h2]
    simp only [line, C.back_shift]
  simp only [gfix, gaugeAction, e]
  group

theorem line_congr {U U' : GaugeConfig G Site} (h : ∀ ℓ, C.Frozen ℓ → U ℓ = U' ℓ) (n : ℕ) :
    ∀ x, C.c (C.dirAt x) x = n → C.line U (C.dirAt x) n x = C.line U' (C.dirAt x) n x := by
  induction n with
  | zero => intro x _; rfl
  | succ n ih =>
    intro x hx
    set μ := C.dirAt x with hμ
    set y := C.back μ x with hy
    have hyx : Lattice4D.shift y μ = x := C.shift_back μ x
    have hlt : C.c μ y + 1 < C.sz μ := by
      by_contra hc
      have := C.wrap μ y hc
      rw [hyx] at this; omega
    have hcy : C.c μ y = n := by
      have := C.step μ y hlt
      rw [hyx] at this; omega
    have hdy : C.dirAt y = μ := by
      have hp := C.par_shift hlt
      rw [hyx] at hp
      have hp' : C.par y = update (C.par x) μ (!C.par x μ) := by
        rw [hp]; funext ν
        by_cases hν : ν = μ
        · subst hν; simp
        · simp [update_of_ne hν]
      unfold dirAt; rw [hp']; exact pat_line _
    have h1 := ih y (by rw [hdy]; exact hcy)
    rw [hdy] at h1
    simp only [line]
    rw [← hy, h1, h ⟨y, μ⟩ ⟨hdy, hlt⟩]

variable [DecidableEq Site]

theorem hol_update (U : GaugeConfig G Site) {i : Link Site} (hi : ¬ C.Frozen i) (s : G.carrier) :
    C.hol (update U i s) = C.hol U := by
  funext x
  refine C.line_congr (fun ℓ hℓ => ?_) _ x rfl
  have hne : ℓ ≠ i := by rintro rfl; exact hi hℓ
  exact update_of_ne hne _ _

theorem gfix_update (U : GaugeConfig G Site) {i : Link Site} (hi : ¬ C.Frozen i) (s : G.carrier) :
    C.gfix (update U i s) = update (C.gfix U) i
      (C.hol U i.site * s * (C.hol U (Lattice4D.shift i.site i.dir))⁻¹) := by
  unfold gfix
  rw [C.hol_update U hi]
  funext ℓ
  by_cases hℓ : ℓ = i
  · subst hℓ; simp [gaugeAction]
  · simp [gaugeAction, update_of_ne hℓ]

omit [DecidableEq Site] in
theorem continuous_line (μ : Fin 4) (n : ℕ) :
    ∀ x, Continuous fun U : GaugeConfig G Site => C.line U μ n x := by
  induction n with
  | zero => intro x; exact continuous_const
  | succ n ih => intro x; exact (ih _).mul (continuous_apply _)

omit [DecidableEq Site] in
theorem continuous_gfix : Continuous (C.gfix (G := G)) := by
  apply continuous_pi; intro ℓ
  have h : ∀ x, Continuous fun U : GaugeConfig G Site => C.hol U x :=
    fun x => C.continuous_line _ _ x
  exact ((h _).mul (continuous_apply _)).mul (h _).inv

omit [DecidableEq Site] in
theorem plaqTerm_gfix (U : GaugeConfig G Site) (p : Plaquette Site) :
    plaqTerm (C.gfix U) p = plaqTerm U p := plaqTerm_gauge _ _ _

open Classical in
/-- Set the frozen links to `1`. -/
noncomputable def freeze (U : GaugeConfig G Site) : GaugeConfig G Site :=
  fun ℓ => if C.Frozen ℓ then 1 else U ℓ

omit [DecidableEq Site] in
theorem freeze_gfix (U : GaugeConfig G Site) : C.freeze (C.gfix U) = C.gfix U := by
  funext ℓ; unfold freeze; split_ifs with h
  · exact (C.gfix_frozen U h).symm
  · rfl

omit [DecidableEq Site] in
theorem continuous_freeze : Continuous (C.freeze (G := G)) := by
  apply continuous_pi; intro ℓ; unfold freeze
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

theorem freeze_update_frozen (U : GaugeConfig G Site) {j : Link Site} (hj : C.Frozen j)
    (t : G.carrier) : C.freeze (update U j t) = C.freeze U := by
  funext ℓ; unfold freeze; split_ifs with h
  · rfl
  · exact update_of_ne (by rintro rfl; exact h hj) _ _

theorem freeze_update (U : GaugeConfig G Site) {j : Link Site} (hj : ¬ C.Frozen j)
    (t : G.carrier) : C.freeze (update U j t) = update (C.freeze U) j t := by
  funext ℓ
  by_cases hℓ : ℓ = j
  · subst hℓ; simp [freeze, hj]
  · simp [freeze, update_of_ne hℓ]

variable [Fintype Site]

/-- Gauge-fixed Wilson kernel. -/
noncomputable def fixK (β : ℝ) (i : Link Site) (U : GaugeConfig G Site) : G.carrier → ℝ :=
  wilsonK β i (C.freeze U)

theorem continuous_fixK (β : ℝ) (i : Link Site) : Continuous (C.fixK (G := G) β i).uncurry := by
  have h : Continuous (wilsonK (G := G) (Site := Site) β i).uncurry :=
    continuous_condK (haarG G) (continuous_wilsonAction' β) i
  have hp : Continuous fun p : GaugeConfig G Site × G.carrier => (C.freeze p.1, p.2) :=
    (C.continuous_freeze.comp continuous_fst).prodMk continuous_snd
  have := h.comp hp
  exact this

/-- Resampling an unfrozen link commutes with gauge fixing. -/
theorem Kop_gfix (β : ℝ) {i : Link Site} (hi : ¬ C.Frozen i) (g : GaugeConfig G Site → ℝ)
    (U : GaugeConfig G Site) :
    Kop (haarG G) (C.fixK β i) i g (C.gfix U)
      = Kop (haarG G) (wilsonK β i) i (fun V => g (C.gfix V)) U := by
  set a := C.hol U i.site
  set b := (C.hol U (Lattice4D.shift i.site i.dir))⁻¹
  have sub : ∀ f : G.carrier → ℝ, ∫ s, f (a * s * b) ∂(haarG G) = ∫ s, f s ∂(haarG G) := by
    intro f
    rw [integral_mul_left_eq_self (μ := haarG G) (fun s => f (s * b)) a]
    exact integral_mul_right_eq_self f b
  have act : ∀ s, wilsonAction β (update (C.gfix U) i (a * s * b))
      = wilsonAction β (update U i s) := by
    intro s; rw [← C.gfix_update U hi]; exact wilsonAction_gauge _ _ _
  have hZ : condZ (haarG G) (wilsonAction β) i (C.gfix U)
      = condZ (haarG G) (wilsonAction β) i U := by
    unfold condZ
    rw [← sub]; simp only [act]
  have hk : ∀ s, C.fixK β i (C.gfix U) (a * s * b) = wilsonK β i U s := by
    intro s
    unfold fixK wilsonK condK
    rw [C.freeze_gfix, hZ, act]
  unfold Kop
  rw [← sub]
  congr 1; funext s
  rw [hk]; beta_reduce; rw [C.gfix_update U hi]

/-- Invariance under the Wilson kernel at `i` passes to the gauge-fixed law. -/
theorem fix_invariant (β : ℝ) {i : Link Site} (hi : ¬ C.Frozen i)
    (μ : Measure (GaugeConfig G Site)) [IsProbabilityMeasure μ]
    (hμ : ∀ g : GaugeConfig G Site → ℝ, Continuous g →
      ∫ U, Kop (haarG G) (wilsonK β i) i g U ∂μ = ∫ U, g U ∂μ)
    {g : GaugeConfig G Site → ℝ} (hg : Continuous g) :
    ∫ U, Kop (haarG G) (C.fixK β i) i g U ∂(μ.map C.gfix) = ∫ U, g U ∂(μ.map C.gfix) := by
  have hm := (C.continuous_gfix (G := G)).measurable.aemeasurable (μ := μ)
  have hkc := C.continuous_fixK (G := G) β i
  rw [integral_map hm (continuous_Kop' _ hkc i hg).aestronglyMeasurable,
    integral_map hm hg.aestronglyMeasurable]
  simp only [C.Kop_gfix β hi]
  exact hμ _ (hg.comp C.continuous_gfix)

open Classical in
/-- Influence coefficients after gauge fixing. -/
noncomputable def fixCoef (β : ℝ) (i j : Link Site) : ℝ :=
  if j = i ∨ C.Frozen j then 0 else Real.tanh β * (mult i j : ℝ)

theorem fixed_kerDataTV {β : ℝ} (hβ : 0 ≤ β) (J : Finset (Link Site))
    (hJ : ∀ i ∈ J, ¬ C.Frozen i) :
    KerDataTV (haarG G) (fun i => C.fixK (G := G) β i) J (C.fixCoef β) := by
  have hV := continuous_wilsonAction' (G := G) (Site := Site) β
  refine ⟨fun i _ => C.continuous_fixK β i, fun i _ x s => condK_nonneg _ hV i _ s,
    fun i _ x => condK_norm _ hV i _, fun i hi x t => ?_, fun i hi x j t hji => ?_, fun i j => ?_⟩
  · unfold fixK
    rw [C.freeze_update _ (hJ i hi)]; exact condK_indep _ i _ _
  · unfold fixK fixCoef
    by_cases hj : C.Frozen j
    · simp [C.freeze_update_frozen x hj, hj]
    · rw [C.freeze_update _ hj, if_neg (by tauto)]
      exact wilson_infl_tanh hβ hji _ t
  · unfold fixCoef; split_ifs
    · exact le_rfl
    · exact mul_nonneg (tanh_nonneg' hβ) (Nat.cast_nonneg _)

end Coord

end YangMills.TrackC
