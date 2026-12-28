import StepCut
import YM.Corona.Fit

/-! # Moving a local function from one torus to another

`mv o x` maps the site `y` of the torus of side `n` to the site of the torus of side `N` that lies in the same
position relative to `x` as `y` relative to `o`. `look o x` reads a field on the large torus along this map. A function of
the field near `o` becomes a function of the field near `x`. For `n ≤ N`, and a support that is
small compared to `n`, everything that the published norm measures is unchanged: locality, gauge invariance, the flags,
the derivatives of every order with their weights, the condition at flat fields, and the size of the support
(`regular_look`, `sup_look`, `hessian_look`, `cover_mv`). The sides need not divide each other. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Step
open YM YM.Lattice YM.RG YM.Wilson
open scoped Classical Matrix.Norms.Frobenius ContDiff

variable {n N : Side}

/-! ## Sites -/

/-- The site in the same position relative to `x` as `y` relative to `o`. -/
def mv (o : Site n) (x : Site N) (y : Site n) : Site N := x + wrap N (lift (y - o))

/-- The relative position of `y` also fits in the other torus. -/
def Fits (N : Side) (o y : Site n) : Prop :=
  ∀ i, -(N.val : ℤ) < 2 * lift (y - o) i ∧ 2 * lift (y - o) i ≤ N.val

theorem fits_of_le (h : n.val ≤ N.val) (o y : Site n) : Fits N o y := fun i => by
  have := lift_centers (y - o) i; omega

theorem fits_of_near {o y : Site n} {r : ℕ} (hy : separation y o ≤ r) (h : 2 * r < N.val) : Fits N o y :=
  fun i => by have := (component_le (y - o) i).trans hy; omega

theorem lift_mv {o y : Site n} (x : Site N) (h : Fits N o y) : lift (mv o x y - x) = lift (y - o) :=
  lift_eq_iff.2 ⟨by unfold mv; abel, h⟩

theorem mv_mv {o y : Site n} (x : Site N) (h : Fits N o y) : mv x o (mv o x y) = y := by
  unfold mv; rw [show x + wrap N (lift (y - o)) - x = mv o x y - x from rfl, lift_mv x h, wrap_lift]; abel

theorem sep_mv {o y : Site n} (x : Site N) (h : Fits N o y) : separation (mv o x y) x = separation y o := by
  unfold separation pdist; rw [lift_mv x h]

@[simp] theorem mv_self (o : Site n) (x : Site N) : mv o x o = x := by
  unfold mv
  rw [sub_self, show lift (0 : Site n) = 0 by funext i; simp [lift]]; simp

/-- The map keeps distances near the center. -/
theorem sep_pair {o y z : Site n} (x : Site N) {r : ℕ} (hy : separation y o ≤ r) (hz : separation z o ≤ r)
    (hn : 4 * r < n.val) (hN : 4 * r < N.val) : separation (mv o x y) (mv o x z) = separation y z := by
  have e1 : lift (y - z) = lift (y - o) - lift (z - o) := lift_eq_iff.2 ⟨by
    rw [map_sub, wrap_lift, wrap_lift]; abel, fun i => by
      have h1 := (component_le (y - o) i).trans hy
      have h2 := (component_le (z - o) i).trans hz
      rw [Pi.sub_apply]; omega⟩
  have e2 : lift (mv o x y - mv o x z) = lift (y - o) - lift (z - o) := lift_eq_iff.2 ⟨by
    unfold mv; rw [map_sub]; abel, fun i => by
      have h1 := (component_le (y - o) i).trans hy
      have h2 := (component_le (z - o) i).trans hz
      rw [Pi.sub_apply]; omega⟩
  unfold separation pdist; rw [e1, e2]

theorem sep_vec (y : Site n) (d : Step) : separation (y + d.vec) y ≤ 1 := by
  unfold separation
  rw [add_sub_cancel_left, Step.vec]
  split
  · rw [pdist_neg]; exact pdist_step _
  · exact pdist_step _

theorem mv_vec {o y : Site n} (x : Site N) {r : ℕ} (hy : separation y o ≤ r) (hn : 2 * (r + 1) < n.val)
    (d : Step) : mv o x (y + d.vec) = mv o x y + d.vec := by
  have hv (i) : ((d.vec : Cover) i).natAbs ≤ 1 := by
    rcases d with ⟨j, _ | _⟩ <;> simp only [Step.vec] <;>
      by_cases h : i = j <;> simp [step_apply, h]
  have e : lift (y + d.vec - o) = lift (y - o) + (d.vec : Cover) := lift_eq_iff.2 ⟨by
    rw [map_add, wrap_lift, wrap_vec]; abel, fun i => by
      have h1 := (component_le (y - o) i).trans hy
      have h2 := hv i
      rw [Pi.add_apply]; omega⟩
  unfold mv; rw [e, map_add, wrap_vec]; abel

theorem mv_step {o y : Site n} (x : Site N) {r : ℕ} (hy : separation y o ≤ r) (hn : 2 * (r + 1) < n.val)
    (i : Axis) : mv o x (y + step i) = mv o x y + step i := by
  simpa using mv_vec x hy hn (posDir i)

/-! ## Size of supports -/

/-- The radius of a support with cover number at most `s`. -/
def reach (M s : ℕ) : ℕ := s * (4 * M + 2) + 2 * M

theorem near_of_cover {o : Site n} {M s : ℕ} {X : Support n} (ho : o ∈ X) (hs : coverNumber M X ≤ s) :
    ∀ y ∈ X, separation y o ≤ reach M s := fun _ hy =>
  (Corona.extent X M hy ho).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _)

theorem cover_mv_le {o : Site n} (x : Site N) {M s : ℕ} {X : Support n} (ho : o ∈ X)
    (hs : coverNumber M X ≤ s) (hn : 4 * reach M s < n.val) (hN : 4 * reach M s < N.val) :
    coverNumber M (X.image (mv o x)) ≤ coverNumber M X := by
  have hX := near_of_cover ho hs
  obtain ⟨D, hD, hc⟩ := coverNumber_realized M X
  set r := reach M s with hr
  have ship := Corona.halo_ship M hD.2
  obtain ⟨L, hL, R, hR, hh⟩ := Corona.ring_path _ ship
  have near (z) (hz : z ∈ D) : separation z o ≤ r := by
    obtain ⟨a, ha, ha'⟩ := halo_spec.1 (hD.1 ho)
    have h : separation z a ≤ L := by
      obtain ⟨i, hi, hg⟩ := hh z hz
      obtain ⟨j, hj, hg'⟩ := hh a ha
      rw [← hg, ← hg']
      rcases le_total i j with H | H
      · exact (Corona.path_span hR _ _ H hj).trans (by omega)
      · rw [separation_comm]; exact (Corona.path_span hR _ _ H hi).trans (by omega)
    have h2 := separation_triangle z a o
    rw [hc, show M + M + 1 + (M + M + 1) = 4 * M + 2 by omega] at hL
    have h3 := Nat.mul_le_mul_right (4 * M + 2) hs
    unfold reach at hr
    omega
  refine (Corona.list_cost M (D := D.image (mv o x)) ⟨fun z hz => ?_, ?_⟩).trans
    (Finset.card_image_le.trans hc.le)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨a, ha, ha'⟩ := halo_spec.1 (hD.1 hy)
    exact halo_spec.2 ⟨mv o x a, Finset.mem_image_of_mem _ ha, by
      rwa [sep_pair x (near a ha) (hX y hy) hn hN]⟩
  · refine Corona.ship_halo M fun a ha b hb => ?_
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 hb
    refine (ship a ha' b hb').lift (mv o x) fun u v h => ?_
    exact ⟨Finset.mem_image_of_mem _ h.1, Finset.mem_image_of_mem _ h.2.1, by
      rw [sep_pair x (near u h.1) (near v h.2.1) hn hN]; exact h.2.2⟩

theorem image_back {o : Site n} (x : Site N) {X : Support n} (h : ∀ y ∈ X, Fits N o y) :
    (X.image (mv o x)).image (mv x o) = X := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun y hy => ?_).trans Finset.image_id
  exact mv_mv x (h y hy)

/-- **The size of a small support does not change.** -/
theorem cover_mv {o : Site n} (x : Site N) {M s : ℕ} {X : Support n} (ho : o ∈ X)
    (hs : coverNumber M X ≤ s) (hn : 4 * reach M s < n.val) (hN : 4 * reach M s < N.val) :
    coverNumber M (X.image (mv o x)) = coverNumber M X := by
  have h1 := cover_mv_le x ho hs hn hN
  refine le_antisymm h1 ?_
  have h2 := cover_mv_le o (X := X.image (mv o x)) (by
    have := Finset.mem_image_of_mem (mv o x) ho; rwa [mv_self] at this) (h1.trans hs) hN hn
  rwa [image_back x fun y hy => fits_of_near (near_of_cover ho hs y hy) (by omega)] at h2

/-! ## Fields -/

/-- A field on the torus of side `N`, read in the position of `o` relative to `x`. -/
def look {K : Type*} (o : Site n) (x : Site N) (U : Links (Per N) K) : Links (Per n) K :=
  fun e => U (mv o x e.1, e.2)

theorem look_look {K : Type*} (h : n.val ≤ N.val) (o : Site n) (x : Site N) (U : Links (Per n) K) :
    look o x (look x o U) = U := by
  funext e; unfold look; rw [mv_mv x (fits_of_le h o e.1)]

/-- Two fields that agree in corresponding positions up to distance `R`. -/
def Same {K : Type*} (o : Site n) (x : Site N) (R : ℕ) (U : Links (Per n) K) (V : Links (Per N) K) : Prop :=
  ∀ y, separation y o ≤ R → ∀ i, U (y, i) = V (mv o x y, i)

theorem same_look {K : Type*} (o : Site n) (x : Site N) (R : ℕ) (V : Links (Per N) K) :
    Same o x R (look o x V) V := fun _ _ _ => rfl

theorem Same.symm {K : Type*} {o : Site n} {x : Site N} {R : ℕ} {U : Links (Per n) K} {V : Links (Per N) K}
    (h : Same o x R U V) (hn : 2 * R < n.val) : Same x o R V U := fun y hy i => by
  have hf := fits_of_near hy hn
  rw [h (mv x o y) (by rw [sep_mv o hf]; exact hy), mv_mv o hf]

theorem Same.travel {K : Type*} [Group K] {o : Site n} {x : Site N} {R : ℕ} {U : Links (Per n) K}
    {V : Links (Per N) K} (h : Same o x R U V) (hn : 2 * (R + 1) < n.val) (w : Walk) (y : Site n)
    (hy : separation y o + w.length ≤ R) :
    travel U y w = travel V (mv o x y) w ∧ (visits y w).map (mv o x) = visits (mv o x y) w := by
  induction w generalizing y with
  | nil => exact ⟨rfl, rfl⟩
  | cons d w ih =>
    rw [List.length_cons] at hy
    have h1 := separation_triangle (y + d.vec) y o
    have h2 := sep_vec y d
    have h3 := mv_vec x (r := R) (y := y) (o := o) (by omega) hn d
    obtain ⟨i1, i2⟩ := ih (y + d.vec) (by omega)
    rw [h3] at i1 i2
    have hd : d.read U y = d.read V (mv o x y) := by
      rcases d with ⟨i, _ | _⟩
      · exact h y (by omega) i
      · change (negDir i).read U y = (negDir i).read V (mv o x y)
        have h4 : (Step.vec ⟨i, true⟩ : Site n) = - step i := rfl
        have h5 : (Step.vec ⟨i, true⟩ : Site N) = - step i := rfl
        rw [h4, h5, ← sub_eq_add_neg, ← sub_eq_add_neg] at h3
        rw [h4, ← sub_eq_add_neg] at h1 h2
        rw [Step.neg_read, Step.neg_read, h _ (by omega) i, h3]
    exact ⟨by simp only [YM.Lattice.travel, hd, i1], by simp only [visits, List.map_cons, i2]⟩

theorem visits_near (w : Walk) (y z : Site n) (h : z ∈ visits y w) : separation z y ≤ w.length := by
  induction w generalizing y with
  | nil => simp only [visits, List.mem_singleton] at h; subst h; simp
  | cons d w ih =>
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have h1 := ih _ h
      have h2 := separation_triangle z (y + d.vec) y
      have h3 := sep_vec y d
      rw [List.length_cons]; omega

variable {G : Gauge}

theorem flag_imp {o : Site n} {x : Site N} {r : ℕ} {t : ℝ} {U : Config G n} {V : Config G N}
    (h : Same o x (r + 8) U V) (hn : 2 * (r + 9) < n.val) {y : Site n} (hy : separation y o ≤ r)
    (hf : y ∈ flags t U) : mv o x y ∈ flags t V := by
  obtain ⟨q, hq, hc⟩ := (flags_spec t U y).1 hf
  have h1 := visits_near _ _ _ (List.mem_toFinset.1 hq)
  have h2 := separation_triangle q.1 y o
  rw [separation_comm q.1 y] at h2
  have hl : (square q.2.val.1 q.2.val.2).length = 4 := rfl
  rw [hl] at h1
  obtain ⟨e1, e2⟩ := h.travel hn (square q.2.val.1 q.2.val.2) q.1 (by rw [hl]; omega)
  refine (flags_spec t V _).2 ⟨(mv o x q.1, q.2), ?_, ?_⟩
  · unfold touched
    rw [← e2]
    exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_toFinset.1 hq))
  · unfold faceValue at hc ⊢; rwa [← e1]

/-- **The flags near the center agree.** -/
theorem flag_iff {o : Site n} {x : Site N} {r : ℕ} {t : ℝ} {U : Config G n} {V : Config G N}
    (h : Same o x (r + 8) U V) (hn : 2 * (r + 9) < n.val) (hN : 2 * (r + 9) < N.val) {y : Site n}
    (hy : separation y o ≤ r) : y ∈ flags t U ↔ mv o x y ∈ flags t V := by
  refine ⟨flag_imp h hn hy, fun hf => ?_⟩
  have e := fits_of_near (N := N) hy (by omega)
  have := flag_imp (h.symm (by omega)) hN (by rw [sep_mv x e]; exact hy) hf
  rwa [mv_mv x e] at this

section Local
variable {o : Site n} {x : Site N} {r : ℕ} {X : Support n} {t : ℝ}

theorem healthy_iff (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    (hN : 2 * (r + 9) < N.val) {U : Config G n} {V : Config G N} (h : Same o x (r + 8) U V) :
    Healthy t X U ↔ Healthy t (X.image (mv o x)) V := by
  unfold Healthy
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro H z hz hf
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    exact H hy ((flag_iff h hn hN (hX y hy)).2 hf)
  · intro H y hy hf
    exact H (Finset.mem_image_of_mem _ hy) ((flag_iff h hn hN (hX y hy)).1 hf)

theorem agrees_look {K : Type*} (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    {U V : Links (Per N) K} (h : Agrees (X.image (mv o x) : Finset (Site N)) U V) :
    Agrees X (look o x U) (look o x V) := fun e h1 h2 => by
  refine h (mv o x e.1, e.2) (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h1)) ?_
  dsimp only
  rw [← mv_step x (hX _ h1) (by omega)]
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ h2)

theorem agrees_gauge (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    (k : Site N → G.El) (U : Config G N) :
    Agrees X (look o x (gauge k U)) (gauge (fun y => k (mv o x y)) (look o x U)) := fun e h1 _ => by
  unfold look Lattice.gauge
  dsimp only
  rw [mv_step x (hX _ h1) (by omega)]

theorem inter_flags (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    (hN : 2 * (r + 9) < N.val) {U V : Config G N}
    (h : X.image (mv o x) ∩ flags t U = X.image (mv o x) ∩ flags t V) :
    X ∩ flags t (look o x U) = X ∩ flags t (look o x V) := by
  ext y
  simp only [Finset.mem_inter]
  refine and_congr_right fun hy => ?_
  rw [flag_iff (same_look o x _ U) hn hN (hX y hy), flag_iff (same_look o x _ V) hn hN (hX y hy)]
  have := Finset.ext_iff.1 h (mv o x y)
  simpa only [Finset.mem_inter, Finset.mem_image_of_mem (mv o x) hy, true_and] using this

theorem uses_look {A : Sort*} (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    (hN : 2 * (r + 9) < N.val) {f : Config G n → A} (h : UsesFinal t X f) :
    UsesFinal t (X.image (mv o x)) fun U : Config G N => f (look o x U) :=
  fun _ _ h1 h2 => h _ _ (agrees_look hX hn h1) (inter_flags hX hn hN h2)

/-- Gauge invariance, for a function that may also read the flags. -/
theorem gauge_look {A : Type*} (hX : ∀ y ∈ X, separation y o ≤ r) (hn : 2 * (r + 9) < n.val)
    (hN : 2 * (r + 9) < N.val) {f : Config G n → A} (h : UsesFinal t X f) (hg : GaugeInvariant f) :
    GaugeInvariant fun U : Config G N => f (look o x U) := fun k U => by
  refine (h _ _ (agrees_gauge hX hn k U) ?_).trans (hg _ _)
  rw [gauge_flags]
  ext y
  simp only [Finset.mem_inter]
  refine and_congr_right fun hy => ?_
  rw [flag_iff (same_look o x _ _) hn hN (hX y hy), flag_iff (same_look o x _ U) hn hN (hX y hy),
    gauge_flags]

end Local

theorem measurable_look (o : Site n) (x : Site N) : Measurable (look o x : Config G N → Config G n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

end YangMills.Locality.Step
