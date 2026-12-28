import StepOrder
import YM.FullVolume.Auvi.Rails
import YM.Extra.WILSON_STARTUP.Engine

/-! # The path data of the source allow one order for all periods

`Enough A N m C` in `StepOrder.lean` asks that the short path atoms of the step have indices below `C`. Here it is
derived from the way the source makes its path data: below the top level the `i`-th atom has the `i`-th path of a
fixed list (`Prairie`), and only finitely many paths of that list are short. At the top level the atoms repeat, but
only finitely many have a coefficient other than zero. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.PhysicalNext.Repeat YM.PhysicalNext
open Function Filter Lattice RG Pressure Pressure.Tube Tree Wilson Finset MeasureTheory
open ConnectedActivityE6 AnalyticBridge VerifiedReset Collection Stationary Stationary.Shade
open YM.ConnectedActivityE6.Lim YM.PhysicalNext.Repeat.Meadow YM.WilsonStartup
open scoped Topology BigOperators Classical

variable {G : Gauge}

/-- Only finitely many paths of the fixed list are short. -/
theorem short_letters (t : ℕ) [NeZero t] (b : ℕ) : ∃ C, ∀ i, stretch t i ≤ b → i < C := by
  have h := (silts t one_pos).tendsto_atTop_zero.eventually (gt_mem_nhds (Real.exp_pos (-(b : ℝ))))
  obtain ⟨C, hC⟩ := eventually_atTop.mp h
  refine ⟨C, fun i hi => not_le.mp fun hn => ?_⟩
  have h1 := hC i hn; unfold chants at h1; rw [Real.exp_lt_exp] at h1
  have h2 : (stretch t i : ℝ) ≤ b := by exact_mod_cast hi
  linarith

theorem few_of_prairie {P : PathData G} (h : Lark.Prairie P) (b : ℕ) : ∃ C, Few P b C := by
  obtain ⟨J, hJ⟩ := tagSet b
  obtain ⟨C₁, h1⟩ := short_letters 1 b; obtain ⟨C₂, h2⟩ := short_letters 2 b; obtain ⟨C₃, h3⟩ := short_letters 3 b
  have hj (i : ℕ) (hi : (Beacon.flag i).length ≤ b) : i < J.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hJ i hi))
  refine ⟨C₁ + C₂ + C₃ + (J.sup id + 1), fun i hi => ?_⟩
  rw [← h] at hi
  rcases i with ⟨q, i | ⟨x, y⟩⟩ | i | i | i
  · simp [bough]
  · change (Beacon.flag x).length + (Beacon.flag y).length ≤ b at hi
    have := hj x (by omega); have := hj y (by omega)
    simp only [bough, inl_mem_disjSum, mem_product, mem_univ, true_and, inr_mem_disjSum, Finset.mem_range]; omega
  · have := h2 i ((pervade (Cad.pure P).path.cubic (fun _ => rfl) i).ge.trans hi)
    simp only [bough, inr_mem_disjSum, inl_mem_disjSum, Finset.mem_range]; omega
  · have := h3 i ((pervade (Cad.pure P).path.quartic (fun _ => rfl) i).ge.trans hi)
    simp only [bough, inr_mem_disjSum, inl_mem_disjSum, Finset.mem_range]; omega
  · have := h1 i ((pervade (Cad.pure P).path.loop (fun _ => rfl) i).ge.trans hi)
    simp only [bough, inr_mem_disjSum, Finset.mem_range]; omega

theorem Few.thin {P : PathData G} {b C : ℕ} (h : Few P b C) : Thin P b C := by
  refine ⟨fun i hi hl => ?_, fun i hi hl => ?_, fun i hi hl => ?_⟩
  · have := h (.inr (.inl i)) hl; simp only [bough, inr_mem_disjSum, inl_mem_disjSum, Finset.mem_range] at this; omega
  · have := h (.inr (.inr (.inl i))) hl; simp only [bough, inr_mem_disjSum, inl_mem_disjSum, Finset.mem_range] at this; omega
  · have := h (.inr (.inr (.inr i))) hl; simp only [bough, inr_mem_disjSum, Finset.mem_range] at this; omega

theorem Thin.mono {P : PathData G} {b C D : ℕ} (h : Thin P b C) (hD : C ≤ D) : Thin P b D :=
  ⟨fun i hi => h.cubic i (hD.trans_lt hi), fun i hi => h.quartic i (hD.trans_lt hi), fun i hi => h.loop i (hD.trans_lt hi)⟩

theorem Few.mono {P : PathData G} {b C D : ℕ} (h : Few P b C) (hD : C ≤ D) : Few P b D :=
  fun i hi => bough_mono hD (h i hi)

/-- The path data of the top level. -/
theorem thin_top (p : Clip) : ∃ C, ∀ b, Thin (Design.top G p) b C := by
  refine ⟨(Finset.univ : Finset PlaqAxes).sup (Padded.index (α := PlaqAxes)), fun b => ⟨fun i _ _ => ?_, fun i hi _ => ?_, fun i _ _ => ?_⟩⟩
  · funext v; simp [Design.top, Design.extractAtom]
  · have hn : ¬ Padded.fixed PlaqAxes i := fun hf => by
      have := Finset.le_sup (f := Padded.index (α := PlaqAxes)) (Finset.mem_univ (Padded.name PlaqAxes i))
      rw [Padded.index_name hf] at this; omega
    funext v; simp [Design.top, Design.four, Design.extractAtom, hn]
  · funext v; simp [Design.top, Design.extractAtom]

section chord
open ConnectedActivityE6 Shell Coat SliceRows Pulse Mask Raw Matter Pond
open Push Push.AbsoluteSums Gas Ursell Trees Multiple Letter OmitClusters RG Shoot Precision SectorMeasure Oriented Reserves
open AnalyticBridge VerifiedReset Collection Quotes UVNext Next.Scheduling Org
open Extra.Iteration Greenbelt Match Song Refrain
open ConnectedActivityE6.Blaze Blaze.March Captain Silica Height Brim Time Supply Input Testing PriceCompiler Opera
open UVNext.CouplingReset Animals Progress.DirectedRecipe Ovens
open Stationary Stationary.Beacon Stationary.Shade Laurent Exterior Bloch
open Rain Pane Roof ConnectedActivityE6.Lim FullVolume.Shadow
open YM.PhysicalNext.Repeat.Lark

variable {X : Metals G} {D : Supply.Rolls X.p} {A : Alloy X D}

/-- **One order for all periods**, from the two facts about the path data. -/
theorem enough_of_paths {N m : ℕ} (htop : ∀ N, A.B.kin.path N N = Design.top G (A.B.a.params N).clip)
    (hform : ∀ N m, m < N → Prairie (A.B.kin.path N m)) (hm : m < N) : ∃ C, Enough A N m C := by
  obtain ⟨C₂, h2⟩ := few_of_prairie (hform N m hm) (radiusB (A.B.a.clock.hatBeta m))
  obtain ⟨C₁, h1⟩ : ∃ C, Thin (A.B.kin.path N (m + 1)) (radiusB (A.B.a.clock.hatBeta m)) C := by
    rcases (Nat.succ_le_of_lt hm).lt_or_eq with h | h
    · exact (few_of_prairie (hform N (m + 1) h) _).imp fun _ h => h.thin
    · obtain ⟨C, hC⟩ := thin_top (G := G) (A.B.a.params (m + 1)).clip
      refine ⟨C, ?_⟩; subst h; rw [htop]; exact hC _
  exact ⟨max C₁ C₂, h1.mono (le_max_left _ _), h2.mono (le_max_right _ _)⟩

/-- The source states the form of the path data only for `N` large, at each `m`. This is what that gives. -/
theorem enough_eventually
    (h : Stationary.Artes.Cadre A.post A.B.kin) (m : ℕ) : ∀ᶠ N in atTop, ∃ C, Enough A N m C := by
  filter_upwards [shallows m h, shallows (m + 1) h] with N h0 h1
  obtain ⟨C₁, h1⟩ := few_of_prairie h1 (radiusB (A.B.a.clock.hatBeta m))
  obtain ⟨C₂, h2⟩ := few_of_prairie h0 (radiusB (A.B.a.clock.hatBeta m))
  exact ⟨max C₁ C₂, h1.thin.mono (le_max_left _ _), h2.mono (le_max_right _ _)⟩

end chord

/-! ## The source's construction has the form at every level -/

section kin
open Exterior Precision Laurent Supply Bloch Beacon Flagship ConeRay Tralis WilsonStartup.Change Next.Free
variable {a : Levels G} {s : Supply.Sheet G} {L : Supply.Rolls s} {V : Horizon a} {Z : ChartRatio G} {Q : PostCost L}

/-- The path data made by the source have the fixed form at every level below the top. -/
theorem prairie_of_inspected {U : Kin V Z} {W : ℕ → Reel G} (h : Inspected U Q W) {N m : ℕ} (hm : m < N) :
    Lark.Prairie (U.path N m) := by
  obtain ⟨x, h1, -⟩ := Stationary.Beacon.Flagship.laying (h.records m N hm).2
  have h0 := h.sight.row N m hm.le
  obtain ⟨h2, h3, h4⟩ := h1
  generalize U.path N m = P at *
  rcases P with ⟨r, l, c, q⟩
  dsimp only at h0 h2 h3 h4
  subst h0 h2 h3 h4
  rfl

/-- The same after the source has replaced the data of the top level. -/
theorem prairie_of_revised {U : Kin V Z} {W : ℕ → Reel G} (h : Inspected U Q W) {N m : ℕ} (hm : m < N) :
    Lark.Prairie (Change.revised U N m) := by
  rw [Change.revised, if_neg hm.ne]; exact prairie_of_inspected h hm

end kin
end YangMills.Locality.Step

#print axioms YangMills.Locality.Step.enough_of_paths
#print axioms YangMills.Locality.Step.enough_eventually
#print axioms YangMills.Locality.Step.prairie_of_revised
