import CopyVertices

/-! # Lifting labels to a cover

A label below whose support lies in the ball about the image of `x` is the image of exactly one label with
support in the ball about `x`. For paths this uses that a path is connected: a lift that starts near `x` and whose
image stays near the image of `x` cannot leave the ball. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter Footprint
open YM.PhysicalNext.Repeat.Deck.Mint Itinerary
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

section stay
variable {c C N : Side} {M : ℕ} (hC : C.val = c.val * M) {n : ℕ} {x : Site C}
local notation "π" => splitter (divides hC)

/-- A site that is not far from `x` and whose image is near the image of `x` is near `x`. -/
lemma stay {w : Site C} {m : ℕ} (h1 : separation x w ≤ m) (hm : 2 * m < c.val)
    (h2 : π w ∈ neighbors n (π x)) : w ∈ neighbors n x := by
  rw [neighbors_mem] at h2 ⊢
  rwa [teaches (divides hC) x w (by omega)]

variable (ρ : Site N → Site C) (hρ : ∀ (v : Site N) (d : Step), separation (ρ v) (ρ (v + d.vec)) ≤ 2)
  (hn : 2 * (n + 2) < c.val)
include hρ hn

lemma walk_stay : ∀ (w : Walk) (v : Site N), ρ v ∈ neighbors n x →
    (∀ z ∈ visits v w, π (ρ z) ∈ neighbors n (π x)) →
      (∀ z ∈ visits v w, ρ z ∈ neighbors n x) ∧ ρ (stop v w) ∈ neighbors n x
  | [], v, h0, _ => ⟨fun z hz => by rw [visits, List.mem_singleton] at hz; exact hz ▸ h0, h0⟩
  | d :: w, v, h0, h1 => by
    have hv : v + d.vec ∈ visits (v + d.vec) w := by cases w <;> simp [visits]
    have h2 : ρ (v + d.vec) ∈ neighbors n x :=
      stay hC ((separation_triangle x (ρ v) _).trans (Nat.add_le_add ((neighbors_mem ..).1 h0) (hρ v d))) hn
        (h1 _ (by rw [visits]; exact List.mem_cons_of_mem _ hv))
    obtain ⟨h3, h4⟩ := walk_stay w (v + d.vec) h2 fun z hz => h1 z (by rw [visits]; exact List.mem_cons_of_mem _ hz)
    refine ⟨fun z hz => ?_, h4⟩
    rw [visits, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h0
    · exact h3 z hz

omit hρ hn in
lemma visits_shift (v₀ : Site N) : ∀ (w : Walk) (y : Cover),
    (visits y w).map (fun v => wrap N v + v₀) = visits (wrap N y + v₀) w
  | [], y => by simp [visits]
  | d :: w, y => by
    rw [visits, visits, List.map_cons, visits_shift v₀ w, map_add, wrap_vec]
    rw [show wrap N y + d.vec + v₀ = wrap N y + v₀ + d.vec by abel]

omit hρ hn in
lemma stop_shift (v₀ : Site N) : ∀ (w : Walk) (y : Cover), wrap N (stop y w) + v₀ = stop (wrap N y + v₀) w
  | [], y => rfl
  | d :: w, y => by
    rw [stop, stop, stop_shift v₀ w, map_add, wrap_vec]
    rw [show wrap N y + d.vec + v₀ = wrap N y + v₀ + d.vec by abel]

/-- The paths of a letter stay near. -/
lemma bundle_stay {d : ℕ} (v : Site N) (A : Fin d → Slot) (h0 : ρ v ∈ neighbors n x)
    (h1 : ∀ z ∈ Paths.bundle v A, π (ρ z) ∈ neighbors n (π x)) : ∀ z ∈ Paths.bundle v A, ρ z ∈ neighbors n x := by
  intro z hz
  unfold Paths.bundle at hz h1
  rcases mem_insert.mp hz with rfl | hz
  · exact h0
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hz
  have h2 : ∀ u ∈ (A i).stencil, π (ρ (wrap N u + v)) ∈ neighbors n (π x) := fun u hu =>
    h1 _ (mem_insert_of_mem (mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem (fun u => wrap N u + v) hu⟩))
  obtain ⟨u, hu, rfl⟩ := mem_image.mp (show z ∈ (A i).stencil.image (fun u => wrap N u + v) from hi)
  have e0 : wrap N (0 : Cover) + v = v := by rw [map_zero, zero_add]
  have k1 : ∀ z ∈ visits v (A i).walk, π (ρ z) ∈ neighbors n (π x) := fun z hz => by
    rw [← e0, ← visits_shift] at hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact h2 u (mem_union_left _ (List.mem_toFinset.mpr hu))
  obtain ⟨k2, k3⟩ := walk_stay hC ρ hρ hn (A i).walk v h0 k1
  have e1 : wrap N (A i).offset + v = stop v (A i).walk := by
    unfold Slot.offset; rw [stop_shift, e0]
  rw [← e1] at k3
  have k4 : ∀ z ∈ visits (wrap N (A i).offset + v) (square (A i).plaq.val.1 (A i).plaq.val.2),
      π (ρ z) ∈ neighbors n (π x) := fun z hz => by
    rw [← visits_shift] at hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    exact h2 u (mem_union_right _ (List.mem_toFinset.mpr hu))
  rcases mem_union.mp hu with hu | hu
  · refine k2 _ ?_
    have e2 := visits_shift v (A i).walk 0
    rw [e0] at e2
    rw [← e2]; exact List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu, rfl⟩
  · refine (walk_stay hC ρ hρ hn _ _ k3 k4).1 _ ?_
    rw [← visits_shift]; exact List.mem_map.mpr ⟨u, List.mem_toFinset.mp hu, rfl⟩

end stay

lemma vec_step {N : Side} (v : Site N) (d : Step) : separation v (v + d.vec) ≤ 1 := by
  rw [separation_comm, separation, add_comm v, add_sub_cancel_right, Step.vec]
  split
  · rw [pdist_neg]; exact pdist_step _
  · exact pdist_step _

section distances
variable {c f : Side} (q : Ratio c f) {l B : ℕ} {J : Support f}

/-- A site of an enlarged support is close to the support. -/
lemma enlargement_near {z : Site c} (hz : z ∈ enlargement q l B J) :
    ∃ v ∈ J, separation (q.parent v) z ≤ l * B := by
  obtain ⟨y, hy, h1⟩ := halo_spec.mp hz
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  exact ⟨v, hv, h1⟩

lemma inspected_near {z : Site f} (hz : z ∈ RG.inspected J) : ∃ v ∈ J, separation v z ≤ 4 := by
  unfold RG.inspected at hz
  rcases mem_union.mp hz with hz | hz
  · exact ⟨z, hz, by rw [separation_self]; omega⟩
  obtain ⟨p, -, hp⟩ := mem_biUnion.mp hz
  split at hp
  · simp at hp
  · rename_i h0
    obtain ⟨v, hv, h1⟩ := not_disjoint_iff.mp h0
    refine ⟨v, hv, (separation_triangle v p.1 z).trans ?_⟩
    have h2 := Work.E01.sep_touched p v h1
    have h3 := Work.E01.sep_touched p z hp
    rw [separation_comm] at h2; omega

lemma mem_enlargement {v : Site f} (hv : v ∈ J) : q.parent v ∈ enlargement q l B J :=
  halo_subset _ _ (mem_image_of_mem _ hv)

lemma mem_inspected {v : Site f} (hv : v ∈ J) : v ∈ RG.inspected J := mem_union_left _ hv
end distances

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {n : ℕ} {x : Site C}

/-- The coarse site of a fine site, turned by `s`. -/
abbrev seat (H : F.val = C.val * P.L.val) (s : Signed) (v : Site F) : Site C := s.act ((decreed H).parent v)

lemma seat_step (s : Signed) (v : Site F) (d : Step) : separation (seat H s v) (seat H s (v + d.vec)) ≤ 2 := by
  rw [separation_signed]
  exact (Work.E04.parent_separation _ _ _).trans (Nat.add_le_add_right (vec_step v d) 1)

lemma seat_cut (s : Signed) (v : Site F) :
    (L).low.cut (seat H s v) = s.act ((decreed h).parent ((L).high.cut v)) := by
  rw [show (decreed h).parent ((L).high.cut v) = (L).low.cut ((decreed H).parent v) from (L).position v]
  exact (usual (divides hC) s _).symm

lemma affine_zero (s : Signed) {c : Side} (z : Site c) : affine s 0 z = s.act z := by
  rw [Lattice.affine, add_zero]

/-- If the sites of `J` are near, then so is the enlarged support, provided that its image is. -/
lemma enlarge_stay (s : Signed) {l B : ℕ} {J : Support F} (hbig : 2 * (n + l * B + 5) < c.val)
    (hJ : ∀ v ∈ J, seat H s v ∈ neighbors n x)
    (him : ((enlargement (decreed H) l B (RG.inspected J)).image (affine s 0)).image (L).low.cut ⊆
      neighbors n ((L).low.cut x)) :
    (enlargement (decreed H) l B (RG.inspected J)).image (affine s 0) ⊆ neighbors n x := by
  intro z hz
  refine stay hC (m := n + l * B + 5) ?_ hbig (him (mem_image_of_mem _ hz))
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨v, hv, h1⟩ := enlargement_near _ hy
  obtain ⟨w, hw, h2⟩ := inspected_near hv
  have h3 := (neighbors_mem ..).1 (hJ w hw)
  have h4 := (Work.E04.parent_separation (decreed H) w v).trans (Nat.add_le_add_right h2 1)
  have h5 := separation_triangle ((decreed H).parent w) ((decreed H).parent v) y
  have h6 := separation_triangle x (seat H s w) (affine s 0 y)
  rw [affine_zero, separation_signed] at h6
  rw [affine_zero]; omega

/-- The support of a path letter near `x`, lifted from below. -/
lemma atom_lift {D l B : ℕ} (hbig : 2 * (n + l * B + 5) < c.val) (hf : 4 < f.val) (A : ℕ → Atom G D) (i : Raw.Trans f)
    (hi : Raw.atomFoot (decreed h) l B A i ⊆ neighbors n ((L).low.cut x)) :
    ∃ i', turn_down (L) i' = i ∧ Raw.atomFoot (decreed H) l B A i' ⊆ neighbors n x := by
  obtain ⟨s, v, k⟩ := i
  have mem : ∀ {c f : Side} (q : Ratio c f) (i : Raw.Trans f), ∀ z ∈ (A i.2.2).footprint i.2.1,
      i.1.act (q.parent z) ∈ Raw.atomFoot q l B A i := fun q i z hz => by
    rw [← affine_zero]; exact mem_image_of_mem _ (mem_enlargement _ (mem_inspected hz))
  have base : ∀ {f : Side} (v : Site f), v ∈ (A k).footprint v := fun v => by
    rw [Paths.atom_foot]; exact mem_insert_self _ _
  obtain ⟨⟨s', v'⟩, h1, h2⟩ := (fonts (hC := hC) _ _ _ (Deck.footing (h := h) (H := H) hC he)).esc x (s, v)
  obtain ⟨rfl, rfl⟩ : s' = s ∧ (L).high.cut v' = v := Prod.ext_iff.mp h1
  refine ⟨(s', v', k), rfl, ?_⟩
  have hp := projectionA (h := h) (H := H) hC he l B A (s', v', k) hf
  have h0 : seat H s' v' ∈ neighbors n x := by
    rw [neighbors_mem]; exact h2.trans_le ((neighbors_mem ..).1 (hi (mem _ _ _ (base _))))
  have him : (Raw.atomFoot (decreed H) l B A (s', v', k)).image (L).low.cut ⊆ neighbors n ((L).low.cut x) := by
    rw [← hp]; exact hi
  refine enlarge_stay s' hbig ?_ him
  rw [Paths.atom_foot]
  refine bundle_stay hC (seat H s') (seat_step s') (by omega) v' _ h0 fun z hz => him ?_
  exact mem_image_of_mem _ (mem (decreed H) (s', v', k) z (by rw [Paths.atom_foot]; exact hz))

/-- The support of a pair letter near `x`, lifted from below. -/
lemma both_lift {l B : ℕ} (hbig : 2 * (n + l * B + B + 5) < c.val) (T : PathData G) (i : Raw.Pairs f)
    (hi : Raw.bothFoot (decreed h) l B T i ⊆ neighbors n ((L).low.cut x))
    (hp : ∀ i', Raw.bothFoot (decreed h) l B T (pairDown (L).high.cut i') =
      (Raw.bothFoot (decreed H) l B T i').image (L).low.cut) :
    ∃ i', pairDown (L).high.cut i' = i ∧ Raw.bothFoot (decreed H) l B T i' ⊆ neighbors n x := by
  obtain ⟨s, r, v, k⟩ := i
  have mem : ∀ {c f : Side} (q : Ratio c f) (i : Raw.Pairs f), ∀ z ∈ Raw.pairFoot B T (i.2.2.1, i.2.1) i.2.2.2,
      i.1.act (q.parent z) ∈ Raw.bothFoot q l B T i := fun q i z hz => by
    rw [← affine_zero]; exact mem_image_of_mem _ (mem_enlargement _ hz)
  obtain ⟨⟨s', v'⟩, h1, h2⟩ := (fonts (hC := hC) _ _ _ (Deck.footing (h := h) (H := H) hC he)).esc x (s, v)
  obtain ⟨rfl, rfl⟩ : s' = s ∧ (L).high.cut v' = v := Prod.ext_iff.mp h1
  refine ⟨(s', r, v', k), rfl, ?_⟩
  have h0 : seat H s' v' ∈ neighbors n x := by
    rw [neighbors_mem]
    exact h2.trans_le ((neighbors_mem ..).1 (hi (mem _ (s', r, (L).high.cut v', k) _
      (mem_union_right _ (mem_insert_self _ _)))))
  have him : (Raw.bothFoot (decreed H) l B T (s', r, v', k)).image (L).low.cut ⊆ neighbors n ((L).low.cut x) := by
    rw [← hp]; exact hi
  have hb := bundle_stay hC (seat H s') (seat_step s') (by omega) v' (Paths.duplex T r k) h0 fun z hz =>
    him (mem_image_of_mem _ (mem (decreed H) (s', r, v', k) z (mem_union_right _ hz)))
  intro z hz
  refine stay hC (m := n + l * B + B + 5) ?_ hbig (him (mem_image_of_mem _ hz))
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨w, hw, h3⟩ := enlargement_near _ hy
  have h4 : separation x (seat H s' w) ≤ n + B + 1 := by
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨w₀, hw₀, h5⟩ := halo_spec.mp hw
      rw [mem_singleton.mp hw₀] at h5
      have h6 := separation_triangle x (seat H s' v') (seat H s' w)
      rw [separation_signed] at h6
      have h7 := Work.E04.parent_separation (decreed H) v' w
      have h8 := (neighbors_mem ..).1 h0
      change separation v' w ≤ B at h5; omega
    · have := (neighbors_mem ..).1 (hb w hw); omega
  have h6 := separation_triangle x (seat H s' w) (affine s' 0 y)
  rw [affine_zero, separation_signed] at h6
  rw [affine_zero]; dsimp only; omega

/-- The same for a pair of coarse paths. -/
lemma low_lift {l B : ℕ} (hbig : 2 * (n + l * B + B + 5) < c.val) (T : PathData G) (i : Raw.Pairs c)
    (hi : Raw.bothFoot (Raw.atOne c) l B T i ⊆ neighbors n ((L).low.cut x))
    (hp : ∀ i', Raw.bothFoot (Raw.atOne c) l B T (pairDown (L).low.cut i') =
      (Raw.bothFoot (Raw.atOne C) l B T i').image (L).low.cut) :
    ∃ i', pairDown (L).low.cut i' = i ∧ Raw.bothFoot (Raw.atOne C) l B T i' ⊆ neighbors n x := by
  obtain ⟨s, r, v, k⟩ := i
  have mem : ∀ {c : Side} (i : Raw.Pairs c), ∀ z ∈ Raw.pairFoot B T (i.2.2.1, i.2.1) i.2.2.2,
      i.1.act z ∈ Raw.bothFoot (Raw.atOne c) l B T i := fun i z hz => by
    rw [← affine_zero]; refine mem_image_of_mem _ ?_
    have := mem_enlargement (Raw.atOne _) (l := l) (B := B) hz
    rwa [Raw.parent_one] at this
  obtain ⟨⟨s', v'⟩, h1, h2⟩ := (fonts (hC := hC) _ _ _ (onfloor (h := h) (H := H) hC he)).esc x (s, v)
  obtain ⟨rfl, rfl⟩ : s' = s ∧ (L).low.cut v' = v := Prod.ext_iff.mp h1
  refine ⟨(s', r, v', k), rfl, ?_⟩
  have h0 : s'.act v' ∈ neighbors n x := by
    rw [neighbors_mem]
    exact h2.trans_le ((neighbors_mem ..).1 (hi (mem (s', r, (L).low.cut v', k) _
      (mem_union_right _ (mem_insert_self _ _)))))
  have him : (Raw.bothFoot (Raw.atOne C) l B T (s', r, v', k)).image (L).low.cut ⊆ neighbors n ((L).low.cut x) := by
    rw [← hp]; exact hi
  have hb := bundle_stay hC (fun v => s'.act v) (fun v d => by rw [separation_signed]; exact (vec_step v d).trans (by omega))
    (by omega) v' (Paths.duplex T r k) h0 fun z hz =>
      him (mem_image_of_mem _ (mem (s', r, v', k) z (mem_union_right _ hz)))
  intro z hz
  refine stay hC (m := n + l * B + B + 5) ?_ hbig (him (mem_image_of_mem _ hz))
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨w, hw, h3⟩ := enlargement_near _ hy
  rw [Raw.parent_one] at h3
  have h4 : separation x (s'.act w) ≤ n + B := by
    rcases mem_union.mp hw with hw | hw
    · obtain ⟨w₀, hw₀, h5⟩ := halo_spec.mp hw
      rw [mem_singleton.mp hw₀] at h5
      have h6 := separation_triangle x (s'.act v') (s'.act w)
      rw [separation_signed] at h6
      have h8 := (neighbors_mem ..).1 h0
      change separation v' w ≤ B at h5; omega
    · have := (neighbors_mem ..).1 (hb w hw); omega
  have h6 := separation_triangle x (s'.act w) (affine s' 0 y)
  rw [affine_zero, separation_signed] at h6
  rw [affine_zero]; dsimp only; omega

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.atom_lift
#print axioms YangMills.Locality.Source.both_lift
#print axioms YangMills.Locality.Source.low_lift
