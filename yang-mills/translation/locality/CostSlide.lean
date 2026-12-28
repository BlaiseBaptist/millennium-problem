import YM.RG.Activities
import YM.Work.E04
import YM.Corona.Fill

/-! # A window of one torus inside another

`slide y v` puts the point `v` of the torus `m`, read in the centered chart about `0`, at the position `y` of the torus
`N`. The two periods need not divide each other. Inside a window of a tenth of the smaller torus, `slide` respects
steps, distances, symmetries, plaquettes and flags. `coverNumber_slide`: a support in the window is not harder to cover
after the move. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM YM.Lattice YM.RG YM.Wilson Finset Function
open scoped Classical

variable {m N : Side}

/-- The point `v`, seen from `0`, moved to `y`. -/
def slide (y : Site N) (v : Site m) : Site N := y + wrap N (lift v)

/-- The window of radius `r` fits, and the second torus is not smaller. -/
structure Fit (m N : Side) (r : ℕ) : Prop where
  small : 10 * r < m.val
  wide : 200 ≤ m.val
  le : m.val ≤ N.val

lemma lift_wrap {p : Cover} (h : ∀ i, 2 * (p i).natAbs < m.val) : lift (wrap m p) = p :=
  lift_eq_iff.mpr ⟨rfl, fun i => by have := h i; omega⟩

lemma lift_plus {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val) : lift (u + v) = lift u + lift v := by
  rw [show u + v = wrap m (lift u + lift v) by rw [map_add, wrap_lift, wrap_lift]]
  refine lift_wrap fun i => ?_
  have h1 := component_le u i
  have h2 := component_le v i
  have h3 := Int.natAbs_add_le (lift u i) (lift v i)
  simp only [Pi.add_apply]
  omega

lemma lift_minus (v : Site m) (h : 2 * pdist v < m.val) : lift (-v) = -lift v := by
  rw [show -v = wrap m (-lift v) by rw [map_neg, wrap_lift]]
  refine lift_wrap fun i => ?_
  have h1 := component_le v i
  simp only [Pi.neg_apply, Int.natAbs_neg]; omega

lemma lift_signed (s : Signed) (v : Site m) (h : 2 * pdist v < m.val) : lift (s.act v) = s.act (lift v) := by
  rw [show s.act v = wrap m (s.act (lift v)) by rw [← wrap_signed, wrap_lift]]
  refine lift_wrap fun i => ?_
  obtain ⟨j, rfl⟩ := s.perm.surjective i
  have h1 := component_le v j
  rw [Signed.act_at]; split <;> [rw [Int.natAbs_neg]; skip] <;> omega

lemma pdist_wrap {p : Cover} {R : ℕ} (h : ∀ i, (p i).natAbs ≤ R) (hR : 2 * R < m.val) : pdist (wrap m p) ≤ R := by
  unfold pdist
  rw [lift_wrap fun i => by have := h i; omega]
  exact Finset.sup_le fun i _ => h i

lemma slide_zero (y : Site N) : slide y (0 : Site m) = y := by
  have : lift (0 : Site m) = 0 := by funext i; simp [lift]
  simp [slide, this]

/-- On the same torus this is a translation. -/
lemma slide_same (y v : Site m) : slide y v = v + y := by rw [slide, wrap_lift, add_comm]

lemma slide_plus (y : Site N) {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val) :
    slide y (u + v) = slide y u + wrap N (lift v) := by
  unfold slide; rw [lift_plus h, map_add, add_assoc]

/-- Moving the centre of the window. -/
lemma slide_slide (y : Site N) {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val) :
    slide (slide y v) u = slide y (u + v) := by
  unfold slide; rw [lift_plus h, map_add]; abel

lemma lift_step (h : 3 ≤ m.val) (i : Axis) : lift (step i : Site m) = step i := by
  rw [← wrap_step m i]
  refine lift_wrap fun j => ?_
  rw [step_apply]; split <;> simp <;> omega

lemma slide_step (y : Site N) {v : Site m} (h : 2 * (pdist v + 1) < m.val) (i : Axis) :
    slide y (v + step i) = slide y v + step i := by
  have h1 : pdist (step i : Site m) ≤ 1 := pdist_step i
  rw [slide_plus y (by omega), lift_step (by omega), wrap_step]

lemma slide_unstep (y : Site N) {v : Site m} (h : 2 * (pdist v + 1) < m.val) (i : Axis) :
    slide y (v - step i) = slide y v - step i := by
  have h1 : pdist (-step i : Site m) ≤ 1 := by rw [pdist_neg]; exact pdist_step i
  have h2 : pdist (step i : Site m) ≤ 1 := pdist_step i
  rw [sub_eq_add_neg, slide_plus y (by omega), lift_minus _ (by omega), lift_step (by omega), map_neg, wrap_step,
    sub_eq_add_neg]

lemma pdist_vec (d : Step) : pdist (d.vec : Site m) ≤ 1 := by
  unfold Step.vec; split
  · rw [pdist_neg]; exact pdist_step _
  · exact pdist_step _

lemma slide_vec (y : Site N) {v : Site m} (h : 2 * (pdist v + 1) < m.val) (d : Step) :
    slide y (v + d.vec) = slide y v + d.vec := by
  unfold Step.vec; split
  · rw [← sub_eq_add_neg, slide_unstep y h, sub_eq_add_neg]
  · exact slide_step y h _

lemma slide_signed (s : Signed) (b y : Site N) {v : Site m} (h : 2 * pdist v < m.val) :
    slide (affine s b y) (s.act v) = affine s b (slide y v) := by
  unfold slide affine
  rw [lift_signed s v h, ← wrap_signed, s.act_add]; abel

lemma slide_diff (y : Site N) {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val) :
    slide y u - slide y v = wrap N (lift (u - v)) := by
  rw [show u - v = u + -v from sub_eq_add_neg u v, lift_plus (by rwa [pdist_neg]), lift_minus v (by omega), map_add,
    map_neg]
  unfold slide; abel

/-- `slide` keeps distances in the window. -/
lemma slide_far (hN : m.val ≤ N.val) (y : Site N) {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val) :
    separation (slide y u) (slide y v) = separation u v := by
  unfold separation
  rw [slide_diff y h]
  unfold pdist
  rw [lift_wrap fun i => ?_]
  have h1 := component_le (u - v) i
  have h2 : pdist (u - v) ≤ pdist u + pdist v := by
    rw [sub_eq_add_neg]; exact (pdist_triangle _ _).trans (by rw [pdist_neg])
  omega

lemma slide_inj (hN : m.val ≤ N.val) (y : Site N) {u v : Site m} (h : 2 * (pdist u + pdist v) < m.val)
    (h0 : slide y u = slide y v) : u = v := by
  have h1 := slide_far hN y h
  rw [h0, separation_self] at h1
  have h2 : ∀ i, (lift (u - v) i).natAbs = 0 := fun i => Nat.le_zero.1 ((component_le _ i).trans h1.symm.le)
  have h3 : lift (u - v) = 0 := funext fun i => Int.natAbs_eq_zero.1 (h2 i)
  have h4 := wrap_lift (u - v)
  rw [h3, map_zero] at h4
  exact (sub_eq_zero.1 h4.symm)

/-- The chart about `y` reads off the point that was moved. -/
lemma lift_slide (hN : m.val ≤ N.val) (y : Site N) (v : Site m) : lift (slide y v - y) = lift v := by
  unfold slide
  rw [add_sub_cancel_left, lift_eq_iff]
  exact ⟨rfl, fun i => by have := lift_centers v i; omega⟩

lemma slide_centre (hN : m.val ≤ N.val) (y : Site N) (v : Site m) : separation (slide y v) y = pdist v := by
  unfold separation pdist; rw [lift_slide hN]

/-- Every point near the image of a point of the window is itself an image. -/
lemma slide_back (y : Site N) {v : Site m} {z : Site N} {k : ℕ} (hz : separation z (slide y v) ≤ k)
    (h : 2 * (pdist v + k) < m.val) :
    ∃ u : Site m, slide y u = z ∧ pdist (u - v) ≤ k := by
  let d := z - slide y v
  have h1 : ∀ i, (lift d i).natAbs ≤ k := fun i => (component_le d i).trans hz
  have h2 : pdist (wrap m (lift d)) ≤ k := pdist_wrap h1 (by omega)
  refine ⟨v + wrap m (lift d), ?_, by rwa [add_sub_cancel_left]⟩
  rw [slide_plus y (by omega), lift_wrap fun i => by have := h1 i; omega, wrap_lift]
  change slide y v + (z - slide y v) = z; abel

/-! ## Fields -/

section fields
variable {G : Gauge}

/-- The field on the window at `y`, read on the torus `m`. -/
def fold {X : Type*} (m : Side) (y : Site N) (U : Edge (Site N) → X) : Edge (Site m) → X := fun e => U (slide y e.1, e.2)

lemma fold_same (y : Site m) (U : Config G m) : fold m y U = pull 1 y U := by
  rw [pull_one]; funext e; unfold fold translate; rw [slide_same]

lemma read_fold (y : Site N) (U : Config G N) (d : Step) {x : Site m} (h : 2 * (pdist x + 1) < m.val) :
    d.read (fold m y U) x = d.read U (slide y x) := by
  rcases d with ⟨i, b | b⟩
  · rfl
  · change (fold m y U (x - step i, i))⁻¹ = (U (slide y x - step i, i))⁻¹
    unfold fold; rw [slide_unstep y h]

lemma pdist_plus (x : Site m) (d : Step) : pdist (x + d.vec) ≤ pdist x + 1 :=
  (pdist_triangle _ _).trans (Nat.add_le_add_left (pdist_vec d) _)

lemma travel_fold (y : Site N) (U : Config G N) : ∀ (w : Walk) (x : Site m), 2 * (pdist x + w.length + 1) < m.val →
    travel (fold m y U) x w = travel U (slide y x) w
  | [], _, _ => rfl
  | d :: w, x, h => by
    have h1 := pdist_plus x d
    rw [List.length_cons] at h
    rw [travel, travel, read_fold y U d (by omega), travel_fold y U w _ (by omega), slide_vec y (by omega)]

lemma visits_slide (y : Site N) : ∀ (w : Walk) (x : Site m), 2 * (pdist x + w.length + 1) < m.val →
    visits (slide y x) w = (visits x w).map (slide y)
  | [], _, _ => rfl
  | d :: w, x, h => by
    have h1 := pdist_plus x d
    rw [List.length_cons] at h
    rw [visits, visits, List.map_cons, ← visits_slide y w _ (by omega), slide_vec y (by omega)]

lemma visits_near : ∀ (w : Walk) (x v : Site m), v ∈ visits x w → separation v x ≤ w.length
  | [], x, v, h => by rw [visits, List.mem_singleton] at h; rw [h, separation_self]; exact Nat.zero_le _
  | d :: w, x, v, h => by
    rw [visits, List.mem_cons] at h
    rcases h with rfl | h
    · rw [separation_self]; exact Nat.zero_le _
    · have h1 := visits_near w _ v h
      have h2 := separation_triangle v (x + d.vec) x
      have h3 : separation (x + d.vec) x ≤ 1 := by unfold separation; rw [add_sub_cancel_left]; exact pdist_vec d
      rw [List.length_cons]; omega

lemma touched_near {p : Face (Per m)} {v : Site m} (h : v ∈ touched p) : separation v p.1 ≤ 4 :=
  visits_near _ _ _ (List.mem_toFinset.1 h)

lemma pdist_near {u v : Site m} {k : ℕ} (h : separation u v ≤ k) : pdist u ≤ pdist v + k := by
  have := pdist_triangle (u - v) v
  rw [sub_add_cancel] at this; unfold separation at h; omega

lemma touched_slide (y : Site N) {p : Face (Per m)} (h : 2 * (pdist p.1 + 5) < m.val) :
    touched ((slide y p.1, p.2) : Face (Per N)) = (touched p).image (slide y) := by
  unfold touched
  rw [visits_slide y _ _ (by simpa [square] using h)]
  ext z; simp

lemma face_fold (y : Site N) (U : Config G N) {p : Face (Per m)} (h : 2 * (pdist p.1 + 5) < m.val) :
    faceValue (fold m y U) p = faceValue U ((slide y p.1, p.2) : Face (Per N)) :=
  travel_fold y U _ _ (by simpa [square] using h)

/-- Large plaquettes in the window. -/
lemma flags_fold (hN : m.val ≤ N.val) (t : ℝ) (y : Site N) (U : Config G N) {v : Site m}
    (h : 2 * (2 * pdist v + 20) < m.val) : v ∈ flags t (fold m y U) ↔ slide y v ∈ flags t U := by
  rw [flags_spec, flags_spec]
  constructor
  · rintro ⟨p, h1, h2⟩
    have h3 := pdist_near (by rw [separation_comm]; exact touched_near h1 : separation p.1 v ≤ 4)
    rw [face_fold y U (by omega)] at h2
    exact ⟨(slide y p.1, p.2), by rw [touched_slide y (by omega)]; exact mem_image_of_mem _ h1, h2⟩
  · rintro ⟨⟨z, q⟩, h1, h2⟩
    have h3 : separation z (slide y v) ≤ 4 := by rw [separation_comm]; exact touched_near h1
    obtain ⟨x, rfl, h4⟩ := slide_back y h3 (by omega)
    have h5 := pdist_near (u := x) (v := v) h4
    refine ⟨(x, q), ?_, ?_⟩
    · rw [touched_slide (p := (x, q)) y (by simpa using (by omega : 2 * (pdist x + 5) < m.val))] at h1
      obtain ⟨u, hu, h6⟩ := mem_image.1 h1
      have h7 := pdist_near (touched_near hu)
      exact slide_inj hN y (by simp only at h7; omega) h6 ▸ hu
    · rwa [face_fold y U (p := (x, q)) (by simpa using (by omega : 2 * (pdist x + 5) < m.val))]
end fields

/-! ## Cover numbers -/

/-- Fold the circle onto the window: the identity up to `r`, back to `0` at `2 r`. -/
def tent (r : ℕ) (t : ℤ) : ℤ :=
  if t.natAbs ≤ r then t else if 0 < t then max 0 (2 * r - t) else min 0 (-2 * r - t)

lemma tent_le (r : ℕ) (t : ℤ) : (tent r t).natAbs ≤ r := by unfold tent; split_ifs <;> omega

lemma tent_lip {r M : ℕ} (hr : 4 * r ≤ M) {a b d j : ℤ} (ha : -(M : ℤ) < 2 * a ∧ 2 * a ≤ M)
    (hb : -(M : ℤ) < 2 * b ∧ 2 * b ≤ M) (hj : j = -1 ∨ j = 0 ∨ j = 1) (hd : d = a - b + j * M) :
    (tent r a - tent r b).natAbs ≤ d.natAbs := by
  unfold tent
  rcases hj with rfl | rfl | rfl <;> subst hd <;> split_ifs <;> omega

/-- The retraction of the torus onto the window. -/
def fence (r : ℕ) (v : Site m) : Site m := wrap m fun i => tent r (lift v i)

lemma lift_fence {r : ℕ} (hr : 4 * r < m.val) (v : Site m) : lift (fence r v) = fun i => tent r (lift v i) :=
  lift_wrap fun i => by have := tent_le r (lift v i); omega

lemma fence_near {r : ℕ} (hr : 4 * r < m.val) (v : Site m) : pdist (fence r v) ≤ r := by
  unfold pdist; rw [lift_fence hr]; exact Finset.sup_le fun i _ => tent_le r _

lemma fence_self {r : ℕ} {v : Site m} (h : pdist v ≤ r) : fence r v = v := by
  have : (fun i => tent r (lift v i)) = lift v := funext fun i => by
    unfold tent; rw [if_pos ((component_le v i).trans h)]
  unfold fence; rw [this, wrap_lift]

lemma fence_lip {r : ℕ} (hr : 4 * r < m.val) (u v : Site m) : separation (fence r u) (fence r v) ≤ separation u v := by
  have h1 := fence_near hr u
  have h2 := fence_near hr v
  have e : lift (fence r u - fence r v) = lift (fence r u) - lift (fence r v) := by
    rw [sub_eq_add_neg, lift_plus (by rw [pdist_neg]; omega), lift_minus _ (by omega), sub_eq_add_neg]
  unfold separation
  conv_lhs => unfold pdist
  rw [e, lift_fence hr, lift_fence hr]
  refine Finset.sup_le fun i _ => ?_
  refine le_trans ?_ (component_le (u - v) i)
  have hu := lift_centers u i
  have hv := lift_centers v i
  have hd := lift_centers (u - v) i
  have h3 : ((lift (u - v) i : ℤ) : ZMod m.val) = ((lift u i - lift v i : ℤ) : ZMod m.val) := by
    have a1 := congr_fun (wrap_lift (u - v)) i
    have a2 := congr_fun (wrap_lift u) i
    have a3 := congr_fun (wrap_lift v) i
    change ((lift (u - v) i : ℤ) : ZMod m.val) = u i - v i at a1
    change ((lift u i : ℤ) : ZMod m.val) = u i at a2
    change ((lift v i : ℤ) : ZMod m.val) = v i at a3
    rw [a1, Int.cast_sub, a2, a3]
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h3.symm
  have hm : 0 < (m.val : ℤ) := by exact_mod_cast m.property
  have hj1 : j < 2 := by by_contra h0; push Not at h0; nlinarith
  have hj2 : -2 < j := by by_contra h0; push Not at h0; nlinarith
  exact tent_lip (j := j) hr.le hu hv (by omega) (by linarith [mul_comm (m.val : ℤ) j])

lemma ball_conn (M : ℕ) {A : Support N} {z x : Site N} (hA : ∀ y, separation z y ≤ M → y ∈ A) (hx : separation z x ≤ M) :
    Relation.ReflTransGen (Corona.Touch A 1) z x := by
  have h1 := Corona.line_path (F := Corona.line z x) (D := A) 1 M (fun i hi => hA _ (by
    have := Corona.line_dist z x 0 i (Nat.zero_le _)
    rw [Corona.line_home] at this; omega)) fun i _ => (Corona.line_dist z x i (i + 1) (by omega)).trans (by omega)
  rwa [Corona.line_home, Corona.line_end z x hx] at h1

/-- **A support in the window is covered by no more balls after the move.** -/
theorem coverNumber_slide (hN : m.val ≤ N.val) {r : ℕ} (hr : 4 * r < m.val) (M : ℕ) (y : Site N) {P : Support m}
    (hP : ∀ v ∈ P, pdist v ≤ r) : coverNumber M (P.image (slide y)) ≤ coverNumber M P := by
  obtain ⟨D, ⟨h1, h2⟩, h3⟩ := coverNumber_realized M P
  let ρ : Site m → Site N := fun v => slide y (fence r v)
  have lip : ∀ u v, separation (ρ u) (ρ v) ≤ separation u v := fun u v => by
    have a1 := fence_near hr u
    have a2 := fence_near hr v
    exact (slide_far hN y (by omega)).trans_le (fence_lip hr u v)
  have hA : ∀ u ∈ halo M D, ρ u ∈ halo M (D.image ρ) := fun u hu => by
    obtain ⟨z, hz, h4⟩ := halo_spec.1 hu
    exact halo_spec.2 ⟨ρ z, mem_image_of_mem _ hz, (lip z u).trans h4⟩
  have c : covers M (P.image (slide y)) (D.image ρ) := by
    constructor
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
      have := hA v (h1 hv)
      rwa [show ρ v = slide y v by change slide y (fence r v) = _; rw [fence_self (hP v hv)]] at this
    · have star : ∀ x ∈ halo M (D.image ρ), ∃ z ∈ D,
          Relation.ReflTransGen (Corona.Touch (halo M (D.image ρ)) 1) (ρ z) x := fun x hx => by
        obtain ⟨w, hw, h4⟩ := halo_spec.1 hx
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        exact ⟨z, hz, ball_conn M (fun y hy => halo_spec.2 ⟨_, hw, hy⟩) h4⟩
      intro a ha b hb
      obtain ⟨z, hz, h4⟩ := star a ha
      obtain ⟨w, hw, h5⟩ := star b hb
      have h6 := h2 z (halo_subset M D hz) w (halo_subset M D hw)
      have h7 : Relation.ReflTransGen (Corona.Touch (halo M (D.image ρ)) 1) (ρ z) (ρ w) := by
        refine Relation.ReflTransGen.lift ρ (p := Corona.Touch (halo M (D.image ρ)) 1) ?_ _ _ h6
        exact fun u v h => ⟨hA u h.1, hA v h.2.1, (lip u v).trans h.2.2⟩
      exact (Corona.sym h4).trans (h7.trans h5)
  unfold coverNumber
  refine (Nat.find_min' (covers_some M _) ⟨_, c, rfl⟩).trans ?_
  rw [show Nat.find (covers_some M P) = coverNumber M P from rfl, ← h3]
  exact card_image_le

end YangMills.Locality.Source
#print axioms YangMills.Locality.Source.coverNumber_slide
