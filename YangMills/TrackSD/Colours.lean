import YangMills.TrackSC.Invar

/-!
# Track SD (9): four colours of links

`pat` (frozen), `patB`, `patC`, `patD` colour the links so that every plaquette away from the seam has
one link of each colour (`Good4`). `lk C f p` is the link of colour `f` in `p`.

`common_le_two`: two different C-links have at most two common B-neighbours, in the sense used in
`Tri.Ok.mult`. Links near `i` are described by their displacement from `i`, and the statement is then
finite; it is checked by the kernel.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackSD

open TrackD TrackSC Dob Dob.Wilson Dob.Geom YangMills.TrackC

/-- Third colour. -/
def patC (q : Fin 4 → Bool) : Fin 4 :=
  match q 0, q 1, q 2, q 3 with
  | false, false, false, false => 2
  | false, false, false, true => 0
  | false, false, true, false => 2
  | false, false, true, true => 1
  | false, true, false, false => 3
  | false, true, false, true => 3
  | false, true, true, false => 0
  | false, true, true, true => 1
  | true, false, false, false => 1
  | true, false, false, true => 0
  | true, false, true, false => 3
  | true, false, true, true => 3
  | true, true, false, false => 1
  | true, true, false, true => 2
  | true, true, true, false => 0
  | true, true, true, true => 2

/-- Fourth colour. -/
def patD (q : Fin 4 → Bool) : Fin 4 :=
  match q 0, q 1, q 2, q 3 with
  | false, false, false, false => 3
  | false, false, false, true => 3
  | false, false, true, false => 1
  | false, false, true, true => 0
  | false, true, false, false => 0
  | false, true, false, true => 2
  | false, true, true, false => 1
  | false, true, true, true => 2
  | true, false, false, false => 2
  | true, false, false, true => 1
  | true, false, true, false => 2
  | true, false, true, true => 0
  | true, true, false, false => 0
  | true, true, false, true => 1
  | true, true, true, false => 3
  | true, true, true, true => 3

/-- Exactly one link of the colour in every plaquette. -/
def Good4 (f : (Fin 4 → Bool) → Fin 4) : Prop := ∀ (q : Fin 4 → Bool) (μ ν : Fin 4), μ ≠ ν →
    (f q = μ ∧ f (update q μ (!q μ)) ≠ ν ∧ f (update q ν (!q ν)) ≠ μ ∧ f q ≠ ν) ∨
    (f q ≠ μ ∧ f (update q μ (!q μ)) = ν ∧ f (update q ν (!q ν)) ≠ μ ∧ f q ≠ ν) ∨
    (f q ≠ μ ∧ f (update q μ (!q μ)) ≠ ν ∧ f (update q ν (!q ν)) = μ ∧ f q ≠ ν) ∨
    (f q ≠ μ ∧ f (update q μ (!q μ)) ≠ ν ∧ f (update q ν (!q ν)) ≠ μ ∧ f q = ν)

theorem good_A : Good4 pat := by unfold Good4; decide
theorem good_B : Good4 patB := patB_plaq
theorem good_C : Good4 patC := by unfold Good4; decide
theorem good_D : Good4 patD := by unfold Good4; decide

theorem ne_AB : ∀ q, pat q ≠ patB q := patB_ne
theorem ne_AC : ∀ q, pat q ≠ patC q := by decide
theorem ne_AD : ∀ q, pat q ≠ patD q := by decide
theorem ne_BC : ∀ q, patB q ≠ patC q := by decide
theorem ne_BD : ∀ q, patB q ≠ patD q := by decide
theorem ne_CD : ∀ q, patC q ≠ patD q := by decide

/-! ### The finite model -/

/-- A link near a reference site: displacement and direction. -/
abbrev ML := (Fin 4 → ℤ) × Fin 4

/-- Unit step. -/
def stp (d : Fin 4 → ℤ) (μ : Fin 4) (k : ℤ) : Fin 4 → ℤ := fun κ => if κ = μ then d κ + k else d κ

/-- Parity class at a displacement. -/
def mpar (q : Fin 4 → Bool) (d : Fin 4 → ℤ) : Fin 4 → Bool := fun κ => xor (q κ) (decide (d κ % 2 = 1))

/-- The four links of the plaquette through `m` of type `t`. -/
def mlist (m : ML) (t : Fin 4 × Bool) : List ML :=
  let y := if t.2 then stp m.1 t.1 (-1) else m.1
  [(y, m.2), (stp y t.1 1, m.2), (y, t.1), (stp y m.2 1, t.1)]

/-- The link of colour `f` among them. -/
def mnb (f : (Fin 4 → Bool) → Fin 4) (q : Fin 4 → Bool) (m : ML) (t : Fin 4 × Bool) : ML :=
  ((mlist m t).find? fun l => decide (f (mpar q l.1) = l.2)).getD m

/-- Two steps: to the `g`-link, then to the `f`-link. -/
def m2 (f g : (Fin 4 → Bool) → Fin 4) (q : Fin 4 → Bool) (t t' : Fin 4 × Bool) : ML :=
  mnb f q (mnb g q (0, f q) t) t'

/-- The finite statement. -/
def TwoCommon (f g : (Fin 4 → Bool) → Fin 4) : Prop :=
  ∀ q : Fin 4 → Bool, ∀ t t' : Fin 4 × Bool, m2 f g q t t' ≠ (0, f q) →
    (Finset.univ.filter fun t1 : Fin 4 × Bool => t1.1 ≠ f q ∧
      ∃ t2 : Fin 4 × Bool, m2 f g q t1 t2 = m2 f g q t t').card ≤ 2

instance (f g : (Fin 4 → Bool) → Fin 4) : Decidable (TwoCommon f g) := by
  unfold TwoCommon; infer_instance

set_option maxRecDepth 100000 in
theorem two_CB : TwoCommon patC patB := by decide +kernel

set_option maxRecDepth 100000 in
theorem two_DB : TwoCommon patD patB := by decide +kernel

/-! ### Links of a colour in a plaquette -/

variable {Site : Type*} [Lattice4D Site] [DecidableEq Site] (C : Coord Site)

/-- The link has colour `f`. -/
def IsK (f : (Fin 4 → Bool) → Fin 4) (ℓ : Link Site) : Prop := f (C.par ℓ.site) = ℓ.dir

theorem IsK.ne {f g : (Fin 4 → Bool) → Fin 4} (h : ∀ q, f q ≠ g q) {ℓ ℓ' : Link Site}
    (h1 : IsK C f ℓ) (h2 : IsK C g ℓ') : ℓ ≠ ℓ' := by
  rintro rfl; exact h _ (Eq.trans h1 (Eq.symm h2))

theorem exists_unique_K {f : (Fin 4 → Bool) → Fin 4} (hf : Good4 f) {p : Plaquette Site}
    (h : NW C p) : ∃ b ∈ plaqSupp p, IsK C f b ∧ ∀ b' ∈ plaqSupp p, IsK C f b' → b' = b := by
  have hne : p.dir1 ≠ p.dir2 := p.h_lt.ne
  have e1 : IsK C f ⟨p.site, p.dir1⟩ ↔ f (C.par p.site) = p.dir1 := Iff.rfl
  have e2 : IsK C f ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩
      ↔ f (update (C.par p.site) p.dir1 (!C.par p.site p.dir1)) = p.dir2 := by
    unfold IsK; rw [C.par_shift (h _)]
  have e3 : IsK C f ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩
      ↔ f (update (C.par p.site) p.dir2 (!C.par p.site p.dir2)) = p.dir1 := by
    unfold IsK; rw [C.par_shift (h _)]
  have e4 : IsK C f ⟨p.site, p.dir2⟩ ↔ f (C.par p.site) = p.dir2 := Iff.rfl
  have key := hf (C.par p.site) p.dir1 p.dir2 hne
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

open Classical in
/-- The link of colour `f` in `p`. -/
noncomputable def lk (f : (Fin 4 → Bool) → Fin 4) (p : Plaquette Site) : Link Site :=
  if h : ∃ b ∈ plaqSupp p, IsK C f b then h.choose else ⟨p.site, p.dir1⟩

theorem lk_spec {f : (Fin 4 → Bool) → Fin 4} (hf : Good4 f) {p : Plaquette Site} (h : NW C p) :
    lk C f p ∈ plaqSupp p ∧ IsK C f (lk C f p) ∧ ∀ b ∈ plaqSupp p, IsK C f b → b = lk C f p := by
  obtain ⟨b, hb, hB, hu⟩ := exists_unique_K C hf h
  have hex : ∃ b ∈ plaqSupp p, IsK C f b := ⟨b, hb, hB⟩
  have e : lk C f p = hex.choose := by unfold lk; rw [dif_pos hex]
  have hs := hex.choose_spec
  rw [e]
  exact ⟨hs.1, hs.2, fun b' hb' hB' => (hu b' hb' hB').trans (hu _ hs.1 hs.2).symm⟩

/-! ### Transfer to the model -/

/-- The site `x` has displacement `d` from `x₀`. -/
def Dis (x₀ x : Site) (d : Fin 4 → ℤ) : Prop := ∀ κ, (C.c κ x : ℤ) = C.c κ x₀ + d κ

/-- The link `ℓ` is represented by `m`. -/
def Rep (x₀ : Site) (ℓ : Link Site) (m : ML) : Prop := Dis C x₀ ℓ.site m.1 ∧ ℓ.dir = m.2

theorem Dis.shift {x₀ x : Site} {d : Fin 4 → ℤ} (h : Dis C x₀ x d) {μ : Fin 4}
    (hs : C.c μ x + 1 < C.sz μ) : Dis C x₀ (Lattice4D.shift x μ) (stp d μ 1) := by
  intro κ
  have := h κ
  unfold stp
  split_ifs with hk
  · subst hk; rw [C.step _ _ hs]; push_cast; linarith
  · rw [C.other _ _ _ hk]; exact this

theorem Dis.back {x₀ x : Site} {d : Fin 4 → ℤ} {μ : Fin 4} (h : Dis C x₀ (Lattice4D.shift x μ) d)
    (hs : C.c μ x + 1 < C.sz μ) : Dis C x₀ x (stp d μ (-1)) := by
  intro κ
  have := h κ
  unfold stp
  split_ifs with hk
  · subst hk; rw [C.step _ _ hs] at this; push_cast at this; linarith
  · rwa [C.other _ _ _ hk] at this

theorem Dis.par {x₀ x : Site} {d : Fin 4 → ℤ} (h : Dis C x₀ x d) :
    C.par x = mpar (C.par x₀) d := by
  funext κ
  have h1 := h κ
  have e : ∀ n : ℕ, n.bodd = decide (n % 2 = 1) := fun n => by
    rw [Nat.mod_two_of_bodd]; cases n.bodd <;> simp
  unfold mpar
  change (C.c κ x).bodd = xor (C.c κ x₀).bodd _
  rw [e, e, Bool.eq_iff_iff]
  by_cases a : C.c κ x₀ % 2 = 1 <;> by_cases b : d κ % 2 = 1 <;> simp [a, b] <;> omega

/-- Type of the plaquette `p` seen from its link `ℓ`. -/
def tp (p : Plaquette Site) (ℓ : Link Site) : Fin 4 × Bool :=
  if ℓ.dir = p.dir1 then (p.dir2, decide (C.c p.dir2 ℓ.site ≠ C.c p.dir2 p.site))
  else (p.dir1, decide (C.c p.dir1 ℓ.site ≠ C.c p.dir1 p.site))

theorem mlist_rep {x₀ : Site} {p : Plaquette Site} (h : NW C p) {ℓ : Link Site}
    (hl : ℓ ∈ plaqSupp p) {m : ML} (hm : Rep C x₀ ℓ m) :
    (∀ m' ∈ mlist m (tp C p ℓ), ∃ ℓ' ∈ plaqSupp p, Rep C x₀ ℓ' m') ∧
      ∀ ℓ' ∈ plaqSupp p, ∃ m' ∈ mlist m (tp C p ℓ), Rep C x₀ ℓ' m' := by
  have hne : p.dir1 ≠ p.dir2 := p.h_lt.ne
  obtain ⟨d, μ⟩ := m
  obtain ⟨h1, h2⟩ := hm
  dsimp only at h1 h2
  have c1 := C.step p.dir1 p.site (h _)
  have c2 := C.step p.dir2 p.site (h _)
  have key : ∀ (y : Fin 4 → ℤ), Dis C x₀ p.site y → ∀ L : List ML,
      (L = [(y, p.dir1), (stp y p.dir2 1, p.dir1), (y, p.dir2), (stp y p.dir1 1, p.dir2)] ∨
        L = [(y, p.dir2), (stp y p.dir1 1, p.dir2), (y, p.dir1), (stp y p.dir2 1, p.dir1)]) →
      (∀ m' ∈ L, ∃ ℓ' ∈ plaqSupp p, Rep C x₀ ℓ' m') ∧ ∀ ℓ' ∈ plaqSupp p, ∃ m' ∈ L, Rep C x₀ ℓ' m' := by
    intro y hy L hL
    have r1 : Rep C x₀ ⟨p.site, p.dir1⟩ (y, p.dir1) := ⟨hy, rfl⟩
    have r2 : Rep C x₀ ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ (stp y p.dir1 1, p.dir2) :=
      ⟨hy.shift C (h _), rfl⟩
    have r3 : Rep C x₀ ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ (stp y p.dir2 1, p.dir1) :=
      ⟨hy.shift C (h _), rfl⟩
    have r4 : Rep C x₀ ⟨p.site, p.dir2⟩ (y, p.dir2) := ⟨hy, rfl⟩
    constructor
    · intro m' hm'
      rcases hL with rfl | rfl <;>
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with rfl | rfl | rfl | rfl
          all_goals first
            | exact ⟨_, by simp [plaqSupp], r1⟩
            | exact ⟨_, by simp [plaqSupp], r2⟩
            | exact ⟨_, by simp [plaqSupp], r3⟩
            | exact ⟨_, by simp [plaqSupp], r4⟩
    · intro ℓ' hl'
      rw [mem_plaqSupp] at hl'
      rcases hL with rfl | rfl <;>
        · rcases hl' with rfl | rfl | rfl | rfl
          exacts [⟨_, by simp, r1⟩, ⟨_, by simp, r2⟩, ⟨_, by simp, r3⟩, ⟨_, by simp, r4⟩]
  rw [mem_plaqSupp] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> subst h2
  · exact key d h1 _ (Or.inl (by simp [tp, mlist]))
  · refine key _ (h1.back C (h _)) _ (Or.inr ?_)
    simp [tp, mlist, hne.symm, c1]
  · refine key _ (h1.back C (h _)) _ (Or.inl ?_)
    simp [tp, mlist, c2]
  · exact key d h1 _ (Or.inr (by simp [tp, mlist, hne.symm]))

theorem mnb_rep {f : (Fin 4 → Bool) → Fin 4} (hf : Good4 f) {x₀ : Site} {p : Plaquette Site}
    (h : NW C p) {ℓ : Link Site} (hl : ℓ ∈ plaqSupp p) {m : ML} (hm : Rep C x₀ ℓ m) :
    Rep C x₀ (lk C f p) (mnb f (C.par x₀) m (tp C p ℓ)) := by
  obtain ⟨a, b⟩ := mlist_rep C h hl hm
  obtain ⟨s1, s2, s3⟩ := lk_spec C hf h
  have col : ∀ ℓ' m', Rep C x₀ ℓ' m' → (f (mpar (C.par x₀) m'.1) = m'.2 ↔ IsK C f ℓ') := by
    intro ℓ' m' hr
    unfold IsK; rw [hr.1.par C, hr.2]
  unfold mnb
  rcases hfd : (mlist m (tp C p ℓ)).find? fun l => decide (f (mpar (C.par x₀) l.1) = l.2) with _ | m'
  · obtain ⟨m', hm', hr⟩ := b _ s1
    have := List.find?_eq_none.1 hfd m' hm'
    exact absurd ((col _ _ hr).2 s2) (by simpa using this)
  · have h1 := List.mem_of_find?_eq_some hfd
    have h2 := List.find?_some hfd
    obtain ⟨ℓ', hl', hr⟩ := a m' h1
    rw [hfd, Option.getD_some, ← s3 ℓ' hl' ((col _ _ hr).1 (by simpa using h2))]
    exact hr

/-- Coordinates separate sites. -/
def Sep : Prop := ∀ x y : Site, (∀ κ, C.c κ x = C.c κ y) → x = y

variable {C}

theorem tp_inj (hC : Sep C) {p p' : Plaquette Site} (h : NW C p) (h' : NW C p') {ℓ : Link Site}
    (hl : ℓ ∈ plaqSupp p) (hl' : ℓ ∈ plaqSupp p') (e : tp C p ℓ = tp C p' ℓ) : p = p' := by
  have r : Rep C ℓ.site ℓ (0, ℓ.dir) := ⟨fun κ => by simp, rfl⟩
  obtain ⟨a, b⟩ := mlist_rep C h hl r
  obtain ⟨a', b'⟩ := mlist_rep C h' hl' r
  rw [← e] at a' b'
  -- every link of `p` is a link of `p'`
  have sub : ∀ ℓ' ∈ plaqSupp p, ℓ' ∈ plaqSupp p' := by
    intro ℓ' h1
    obtain ⟨m, hm, hr⟩ := b ℓ' h1
    obtain ⟨ℓ'', h2, hr'⟩ := a' m hm
    have : ℓ' = ℓ'' := by
      obtain ⟨x, μ⟩ := ℓ'
      obtain ⟨y, ν⟩ := ℓ''
      have e1 : x = y := hC _ _ fun κ => by
        have := hr.1 κ; have := hr'.1 κ; dsimp only at *; omega
      have e2 : μ = ν := hr.2.trans hr'.2.symm
      rw [e1, e2]
    rwa [this]
  have hne : p.dir1 ≠ p.dir2 := p.h_lt.ne
  exact plaq_unique C h h' (i := ⟨p.site, p.dir1⟩) (j := ⟨p.site, p.dir2⟩)
    (fun e => hne (congrArg Link.dir e)) (by simp [plaqSupp]) (by simp [plaqSupp])
    (sub _ (by simp [plaqSupp])) (sub _ (by simp [plaqSupp]))

/-- **At most two common neighbours.** -/
theorem common_le_two {f g : (Fin 4 → Bool) → Fin 4} (hf : Good4 f) (hg : Good4 g)
    (h2 : TwoCommon f g) (hC : Sep C) {i o : Link Site} (hi : IsK C f i) (hio : i ≠ o)
    (X : Finset (Plaquette Site)) (hX : ∀ p ∈ X, NW C p ∧ i ∈ plaqSupp p ∧
      ∃ p', NW C p' ∧ lk C g p' = lk C g p ∧ lk C f p' = o) : X.card ≤ 2 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨p0, h0⟩
  · simp
  have r : Rep C i.site i (0, f (C.par i.site)) := ⟨fun κ => by simp, hi.symm⟩
  have key : ∀ p ∈ X, ∃ t2, Rep C i.site o (m2 f g (C.par i.site) (tp C p i) t2) := by
    intro p hp
    obtain ⟨n, hm, p', n', e1, e2⟩ := hX p hp
    have r1 := mnb_rep C hg n hm r
    rw [← e1] at r1
    have r2 := mnb_rep C hf n' (lk_spec C hg n').1 r1
    rw [e2] at r2
    exact ⟨_, r2⟩
  have uni : ∀ m m' : ML, Rep C i.site o m → Rep C i.site o m' → m = m' := by
    rintro ⟨d, μ⟩ ⟨d', μ'⟩ ⟨a1, a2⟩ ⟨b1, b2⟩
    have e1 : d = d' := funext fun κ => by have := a1 κ; have := b1 κ; dsimp only at *; omega
    have e2 : μ = μ' := a2.symm.trans b2
    rw [e1, e2]
  obtain ⟨t0, r0⟩ := key p0 h0
  have hne : m2 f g (C.par i.site) (tp C p0 i) t0 ≠ (0, f (C.par i.site)) := by
    intro e
    rw [e] at r0
    apply hio
    obtain ⟨x, μ⟩ := i
    obtain ⟨y, ν⟩ := o
    have e1 : x = y := hC _ _ fun κ => by have := r0.1 κ; simp at this; omega
    have e2 : μ = ν := r.2.trans r0.2.symm
    rw [e1, e2]
  refine le_trans (Finset.card_le_card_of_injOn (fun p => tp C p i) (fun p hp => ?_)
    fun p hp p' hp' e => ?_) (h2 (C.par i.site) (tp C p0 i) t0 hne)
  · obtain ⟨t2, hr⟩ := key p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨?_, t2, uni _ _ hr r0⟩
    have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
    have him := (hX p hp).2.1
    have : i.dir = f (C.par i.site) := hi.symm
    rw [← this]
    rw [mem_plaqSupp] at him
    unfold tp
    rcases him with h | h | h | h <;> rw [h] <;> simp [hd, hd.symm]
  · exact tp_inj hC (hX p hp).1 (hX p' hp').1 (hX p hp).2.1 (hX p' hp').2.1 e

end YangMills.TrackSD
