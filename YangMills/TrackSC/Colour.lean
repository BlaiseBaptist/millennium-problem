import YangMills.TrackC.Box

/-!
# Track SC (5): a second colour of links

Track C's `pat` freezes one link in each plaquette. `patB` selects another one: away from the seam
every plaquette contains exactly one link of colour B, and it is not frozen. (The 96 plaquettes of
the parity cell are checked by `decide`. The pattern was found by an exhaustive search; the use of
such colourings is known from the preprints of Rajabu and of da Silva Junior.)

`plaq_unique`: two different links lie in at most one common plaquette away from the seam.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function
open YangMillsMassGap.G5A YangMillsMassGap.G5B

namespace YangMills.TrackSC

open Dob Dob.Wilson Dob.Geom YangMills.TrackC

/-- Direction of the B-link at a site of the given parity class. -/
def patB (q : Fin 4 → Bool) : Fin 4 :=
  match q 0, q 1, q 2, q 3 with
  | false, false, false, false => 1
  | false, false, false, true => 2
  | false, false, true, false => 0
  | false, false, true, true => 2
  | false, true, false, false => 1
  | false, true, false, true => 0
  | false, true, true, false => 3
  | false, true, true, true => 3
  | true, false, false, false => 3
  | true, false, false, true => 3
  | true, false, true, false => 0
  | true, false, true, true => 1
  | true, true, false, false => 2
  | true, true, false, true => 0
  | true, true, true, false => 2
  | true, true, true, true => 1

theorem patB_ne : ∀ q, pat q ≠ patB q := by decide

/-- Exactly one B-link in every plaquette. -/
theorem patB_plaq : ∀ (q : Fin 4 → Bool) (μ ν : Fin 4), μ ≠ ν →
    (patB q = μ ∧ patB (update q μ (!q μ)) ≠ ν ∧ patB (update q ν (!q ν)) ≠ μ ∧ patB q ≠ ν) ∨
    (patB q ≠ μ ∧ patB (update q μ (!q μ)) = ν ∧ patB (update q ν (!q ν)) ≠ μ ∧ patB q ≠ ν) ∨
    (patB q ≠ μ ∧ patB (update q μ (!q μ)) ≠ ν ∧ patB (update q ν (!q ν)) = μ ∧ patB q ≠ ν) ∨
    (patB q ≠ μ ∧ patB (update q μ (!q μ)) ≠ ν ∧ patB (update q ν (!q ν)) ≠ μ ∧ patB q = ν) := by
  decide

variable {Site : Type*} [Lattice4D Site] (C : Coord Site)

/-- Links of colour B. -/
def IsB (ℓ : Link Site) : Prop := patB (C.par ℓ.site) = ℓ.dir

/-- The plaquette does not touch the seam. -/
def NW (p : Plaquette Site) : Prop := ∀ μ, C.c μ p.site + 1 < C.sz μ

theorem not_isB_of_frozen {ℓ : Link Site} (h : C.Frozen ℓ) : ¬ IsB C ℓ := fun hb =>
  patB_ne _ (h.1.trans hb.symm)

variable [DecidableEq Site]

theorem exists_unique_B {p : Plaquette Site} (h : NW C p) :
    ∃ b ∈ plaqSupp p, IsB C b ∧ ∀ b' ∈ plaqSupp p, IsB C b' → b' = b := by
  have hne : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have e1 : IsB C ⟨p.site, p.dir1⟩ ↔ patB (C.par p.site) = p.dir1 := Iff.rfl
  have e2 : IsB C ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
      ↔ patB (update (C.par p.site) p.dir1 (!C.par p.site p.dir1)) = p.dir2 := by
    unfold IsB; rw [C.par_shift (h _)]
  have e3 : IsB C ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
      ↔ patB (update (C.par p.site) p.dir2 (!C.par p.site p.dir2)) = p.dir1 := by
    unfold IsB; rw [C.par_shift (h _)]
  have e4 : IsB C ⟨p.site, p.dir2⟩ ↔ patB (C.par p.site) = p.dir2 := Iff.rfl
  have key := patB_plaq (C.par p.site) p.dir1 p.dir2 hne
  rw [← e1, ← e2, ← e3, ← e4] at key
  simp only [Ne] at key
  rw [← e1, ← e2, ← e3, ← e4] at key
  rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · refine ⟨_, by simp [plaqSupp], h1, fun b' hb' hB => ?_⟩
    rw [mem_plaqSupp] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    exacts [rfl, absurd hB h2, absurd hB h3, absurd hB h4]
  · refine ⟨_, by simp [plaqSupp], h2, fun b' hb' hB => ?_⟩
    rw [mem_plaqSupp] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    exacts [absurd hB h1, rfl, absurd hB h3, absurd hB h4]
  · refine ⟨_, by simp [plaqSupp], h3, fun b' hb' hB => ?_⟩
    rw [mem_plaqSupp] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    exacts [absurd hB h1, absurd hB h2, rfl, absurd hB h4]
  · refine ⟨_, by simp [plaqSupp], h4, fun b' hb' hB => ?_⟩
    rw [mem_plaqSupp] at hb'
    rcases hb' with rfl | rfl | rfl | rfl
    exacts [absurd hB h1, absurd hB h2, absurd hB h3, rfl]

omit [DecidableEq Site] in
theorem shift_ne' {x : Site} {μ : Fin 4} (h : C.c μ x + 1 < C.sz μ) : Lattice4D.shift x μ ≠ x := by
  intro e
  have := C.step μ x h
  rw [e] at this; omega

/-- Two sites joined by a step in direction `κ`. -/
def Joined (x y : Site) (κ : Fin 4) : Prop :=
  (y = Lattice4D.shift x κ ∧ C.c κ x + 1 < C.sz κ) ∨ (x = Lattice4D.shift y κ ∧ C.c κ y + 1 < C.sz κ)

omit [DecidableEq Site] in
theorem Joined.eq {x y : Site} {κ κ' : Fin 4} (h : Joined C x y κ) (h' : Joined C x y κ') :
    κ = κ' := by
  by_contra hc
  rcases h with ⟨h, w⟩ | ⟨h, w⟩ <;> rcases h' with ⟨h', w'⟩ | ⟨h', w'⟩
  all_goals
    have k1 := congrArg (C.c κ) h
    have k2 := congrArg (C.c κ) h'
    rw [C.step κ _ w] at k1
    rw [C.other κ κ' _ hc] at k2
    omega

theorem dirs_of_mem {p : Plaquette Site} (h : NW C p) {i j : Link Site} (hij : i ≠ j)
    (hi : i ∈ plaqSupp p) (hj : j ∈ plaqSupp p) :
    (i.dir = p.dir1 ∧ j.dir = p.dir2) ∨ (i.dir = p.dir2 ∧ j.dir = p.dir1) ∨
    (i.dir = p.dir1 ∧ j.dir = p.dir1 ∧ Joined C i.site j.site p.dir2) ∨
    (i.dir = p.dir2 ∧ j.dir = p.dir2 ∧ Joined C i.site j.site p.dir1) := by
  rw [mem_plaqSupp] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hij
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, h _⟩⟩))
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨rfl, h _⟩⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, h _⟩⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, h _⟩⟩))

/-- Two different links lie in at most one plaquette. -/
theorem plaq_unique {p p' : Plaquette Site} (h : NW C p) (h' : NW C p') {i j : Link Site}
    (hij : i ≠ j) (hi : i ∈ plaqSupp p) (hj : j ∈ plaqSupp p) (hi' : i ∈ plaqSupp p')
    (hj' : j ∈ plaqSupp p') : p = p' := by
  obtain ⟨s, μ, ν, hlt⟩ := p
  obtain ⟨s', μ', ν', hlt'⟩ := p'
  rw [mem_plaqSupp] at hi hj hi' hj'
  unfold NW at h h'
  dsimp only at *
  have hn : μ ≠ ν := hlt.ne
  have hn' : μ' ≠ ν' := hlt'.ne
  have a1 := C.step μ s (h μ)
  have a2 := C.step ν s (h ν)
  have a3 := C.other μ ν s hn
  have a4 := C.other ν μ s hn.symm
  have b1 := C.step μ' s' (h' μ')
  have b2 := C.step ν' s' (h' ν')
  have b3 := C.other μ' ν' s' hn'
  have b4 := C.other ν' μ' s' hn'.symm
  have iμ := C.inj μ
  have iν := C.inj ν
  -- the directions agree
  have hd : μ = μ' ∧ ν = ν' := by
    have d1 := dirs_of_mem C (p := ⟨s, μ, ν, hlt⟩) h hij (mem_plaqSupp.2 hi) (mem_plaqSupp.2 hj)
    have d2 := dirs_of_mem C (p := ⟨s', μ', ν', hlt'⟩) h' hij (mem_plaqSupp.2 hi') (mem_plaqSupp.2 hj')
    dsimp only at d1 d2
    rcases d1 with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ <;>
      rcases d2 with ⟨u', v'⟩ | ⟨u', v'⟩ | ⟨u', v', w'⟩ | ⟨u', v', w'⟩
    all_goals
      rw [u] at u'; rw [v] at v'
      first
      | exact ⟨u', v'⟩
      | exact ⟨v', u'⟩
      | exact ⟨u', w.eq C w'⟩
      | exact ⟨w.eq C w', u'⟩
      | (exfalso; have := w.eq C w'; omega)
      | (exfalso; omega)
  obtain ⟨rfl, rfl⟩ := hd
  have hs : s = s' := by
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | (simp only [Link.mk.injEq] at hi' hj'
         rcases hi' with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
           rcases hj' with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨g1, g2⟩ <;>
           first
           | exact e1
           | exact g1
           | exact iμ e1
           | exact iν e1
           | exact iμ g1
           | exact iν g1
           | (exfalso
              first
              | exact hn e2
              | exact hn e2.symm
              | exact hn g2
              | exact hn g2.symm
              | (have k2 := congrArg (C.c ν) e1
                 have k3 := congrArg (C.c ν) g1
                 omega)
              | (have k2 := congrArg (C.c μ) e1
                 have k3 := congrArg (C.c μ) g1
                 omega)))
  subst hs; rfl

end YangMills.TrackSC
