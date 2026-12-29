import CostHome
import YM.Extra.ITERATION_NO_LOSS.Sums
import YM.Work.H03

/-! # The transplanted input

`transplant r R N`: the incoming density `R` on the torus `m`, moved to the torus `N`. The activities whose support fits
in the window of radius `r` are read off at `0` and copied to every site of `N`; those with a larger support are dropped.
Path, budget, coupling and vacuum constant stay. The periods need not divide each other. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Wilson Finset Function
open scoped Classical

variable {G : Gauge} {m N : Side} {r : ℕ}

/-! ## A window of the field -/

lemma mem_pull {n : Side} (s : Signed) (b : Site n) (t : ℝ) (U : Config G n) (v : Site n) :
    v ∈ flags t (pull s b U) ↔ affine s b v ∈ flags t U := by
  rw [← Work.H03.flags_send s b t U]
  refine ⟨mem_image_of_mem _, fun h => ?_⟩
  obtain ⟨u, hu, h1⟩ := mem_image.1 h
  exact s.act_injective (add_right_cancel h1) ▸ hu

section window
variable {P : Support m} (hP : ∀ v ∈ P, pdist v ≤ r) (F : Fit m N r) (y : Site N)
include hP F

lemma agrees_fold {X : Type*} {U V : Edge (Site N) → X} (h : Agrees (P.image (slide y) : Set (Site N)) U V) :
    Agrees (P : Set (Site m)) (fold m y U) (fold m y V) := fun e h1 h2 => by
  have a := hP _ h1
  have b := F.small
  have c := F.wide
  refine h (slide y e.1, e.2) (mem_image_of_mem _ h1) ?_
  rw [← slide_step y (by omega)]
  exact mem_image_of_mem _ h2

lemma mem_window {v : Site m} (h : pdist v ≤ r) : slide y v ∈ P.image (slide y) ↔ v ∈ P := by
  have b := F.small
  refine ⟨fun h1 => ?_, mem_image_of_mem _⟩
  obtain ⟨u, hu, h2⟩ := mem_image.1 h1
  have a := hP u hu
  exact slide_inj F.le y (by omega) h2 ▸ hu

lemma window_flags (t : ℝ) (U : Config G N) :
    P.image (slide y) ∩ flags t U = (P ∩ flags t (fold m y U)).image (slide y) := by
  have b := F.small
  have c := F.wide
  ext z
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, h1⟩
    have a := hP v hv
    exact ⟨v, ⟨hv, (flags_fold F.le t y U (by omega)).2 h1⟩, rfl⟩
  · rintro ⟨v, ⟨hv, h1⟩, rfl⟩
    have a := hP v hv
    exact ⟨⟨v, hv, rfl⟩, (flags_fold F.le t y U (by omega)).1 h1⟩

lemma window_inj {A B : Support m} (hA : A ⊆ P) (hB : B ⊆ P) (h : A.image (slide y) = B.image (slide y)) : A = B := by
  have b := F.small
  have key : ∀ A B : Support m, A ⊆ P → B ⊆ P → A.image (slide y) = B.image (slide y) → A ⊆ B := fun A B hA hB h v hv => by
    obtain ⟨u, hu, h2⟩ := mem_image.1 (h ▸ mem_image_of_mem (slide y) hv)
    have a1 := hP _ (hA hv)
    have a2 := hP _ (hB hu)
    exact slide_inj F.le y (by omega) h2 ▸ hu
  exact Finset.Subset.antisymm (key A B hA hB h) (key B A hB hA h.symm)

lemma flags_same {t : ℝ} {U V : Config G N}
    (h : P.image (slide y) ∩ flags t U = P.image (slide y) ∩ flags t V) :
    P ∩ flags t (fold m y U) = P ∩ flags t (fold m y V) := by
  rw [window_flags hP F, window_flags hP F] at h
  exact window_inj hP F y inter_subset_left inter_subset_left h

lemma healthy_fold {t : ℝ} {U : Config G N} (h : Healthy t (P.image (slide y)) U) : Healthy t P (fold m y U) := by
  unfold Healthy at h ⊢
  rw [disjoint_iff_inter_eq_empty] at h ⊢
  rw [window_flags hP F, image_eq_empty] at h
  exact h

lemma fold_gauge (k : Site N → G.El) (U : Config G N) :
    Agrees (P : Set (Site m)) (fold m y (Lattice.gauge k U)) (Lattice.gauge (fun v => k (slide y v)) (fold m y U)) := fun e h1 _ => by
  have a := hP _ h1
  have b := F.small
  have c := F.wide
  unfold fold Lattice.gauge
  dsimp only
  rw [slide_step y (by omega)]

omit hP in
/-- A symmetry of the large torus is one of the small torus in the window. -/
lemma turn_point (s : Signed) (b : Site N) {t : Site m} (ht : pdist t ≤ r) {v : Site m} (hv : pdist v ≤ r) :
    slide (slide (affine s b y) (-t)) (affine s t v) = affine s b (slide y v) := by
  have b' := F.small
  have a := pdist_triangle (s.act v) t
  rw [pdist_invariant] at a
  unfold affine
  rw [slide_slide _ (by rw [pdist_neg]; omega), add_neg_cancel_right]
  exact slide_signed s b y (by omega)

lemma fold_pull (s : Signed) (b : Site N) {t : Site m} (ht : pdist t ≤ r) (U : Config G N) :
    Agrees (P : Set (Site m)) (fold m y (pull s b U)) (pull s t (fold m (slide (affine s b y) (-t)) U)) :=
  fun e h1 _ => by
    have a := hP _ h1
    have b' := F.small
    have c := F.wide
    have d := pdist_triangle (s.act e.1) t
    rw [pdist_invariant] at d
    change ((posDir e.2).rotate s).read U (affine s b (slide y e.1)) = Step.read _ (fold m _ U) (affine s t e.1)
    rw [read_fold _ U _ (by unfold affine; omega), turn_point F y s b ht a]

lemma flags_pull (s : Signed) (b : Site N) {t : Site m} (ht : pdist t ≤ r) (l : ℝ) (U : Config G N) :
    P ∩ flags l (fold m y (pull s b U)) = P ∩ flags l (pull s t (fold m (slide (affine s b y) (-t)) U)) := by
  have b' := F.small
  have c := F.wide
  ext v
  simp only [mem_inter]
  refine and_congr_right fun hv => ?_
  have a := hP v hv
  have d := pdist_triangle (s.act v) t
  rw [pdist_invariant] at d
  rw [flags_fold F.le l y _ (by omega), mem_pull, mem_pull,
    flags_fold F.le l _ U (by unfold affine; omega), turn_point F y s b ht a]
end window

/-! ## The activities -/

/-- Labels: activities in the window, placed at a site; and one empty label for each site and number. -/
abbrev RegularLabel (A : Activities G m) (N : Side) (r : ℕ) :=
  {q : ℕ × Site N // (A.reg q.1).site = 0 ∧ ∀ v ∈ (A.reg q.1).support, pdist v ≤ r}

abbrev ForcedLabel (A : Activities G m) (N : Side) (r : ℕ) :=
  {q : ℕ × Site N // Centred r (A.forced q.1).support}

variable (A : Activities G m)

def regularAt : RegularLabel A N r ⊕ (ℕ × Site N) → RegularAddress N
  | .inl q => ⟨q.1.2, (A.reg q.1.1).support.image (slide q.1.2), by
      have h := mem_image_of_mem (slide q.1.2) (A.reg q.1.1).anchor
      rwa [q.2.1, slide_zero] at h⟩
  | .inr j => ⟨j.2, {j.2}, mem_singleton_self _⟩

def regularValue : RegularLabel A N r ⊕ (ℕ × Site N) → Config G N → ℝ
  | .inl q => fun U => A.E q.1.1 (fold m q.1.2 U)
  | .inr _ => 0

def forcedAt : ForcedLabel A N r ⊕ (ℕ × Site N) → ForcedAddress G N
  | .inl q => ⟨(A.forced q.1.1).support.image (slide q.1.2), (A.forced q.1.1).inventory.image (slide q.1.2),
      (A.forced q.1.1).inventory_ne.image _, image_subset_image (A.forced q.1.1).inventory_sup,
      fun U => (A.forced q.1.1).extraTest (fold m q.1.2 U)⟩
  | .inr j => ⟨{j.2}, {j.2}, singleton_nonempty _, Finset.Subset.refl _, fun _ => True⟩

def forcedValue : ForcedLabel A N r ⊕ (ℕ × Site N) → Config G N → ℝ
  | .inl q => fun U => A.K q.1.1 (fold m q.1.2 U)
  | .inr _ => 0

variable (N r) in
def regularName : ℕ ≃ RegularLabel A N r ⊕ (ℕ × Site N) := Extra.Iteration.numbering _

variable (N r) in
def forcedName : ℕ ≃ ForcedLabel A N r ⊕ (ℕ × Site N) := Extra.Iteration.numbering _

variable (N r) in
/-- The activities on the other torus. -/
def moved : Activities G N where
  reg i := regularAt A (regularName N r A i)
  forced i := forcedAt A (forcedName N r A i)
  E i := regularValue A (regularName N r A i)
  K i := forcedValue A (forcedName N r A i)

/-- **The transplanted input.** -/
def transplant (r : ℕ) (R : Rep G m) (N : Side) : Rep G N := { R with activities := moved N r R.activities }

end YangMills.Locality.Source
