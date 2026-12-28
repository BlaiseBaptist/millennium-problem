import YangMills.TrackE.FlatCount

/-!
# Track BF.1: a frustrated flux forces a long loop

Everything happens in the three directions `0, 1, 2`. The cube at `x` spans these directions; its six
faces are `pl i x` and `pl i (x + e_i)`, where `pl i x` is the plaquette at `x` normal to `i`. So a
plaquette is an edge between two cubes, and a set of plaquettes meeting every cube evenly is an even
subgraph.

`exists_loop`: if a ℤ₂-valued function `φ` on plaquettes is even at every cube and has odd sum over
the `(0,1)` plane at `x₂ = x₃ = 0`, its support contains a closed trail through that plane with at
least `N 2` distinct plaquettes.
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackE (back qshift_back)
open scoped Classical

namespace YangMills.TrackBF

variable {N : Fin 4 → ℕ}

theorem two_z : ∀ a : ZMod 2, a + a = 0 := by decide
theorem z_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- The plaquette at `x` normal to `i` inside the directions `0, 1, 2`. -/
def pl (i : Fin 3) (x : QTorus N) : Plaquette (QTorus N) :=
  match i with
  | 0 => ⟨x, 1, 2, by decide⟩
  | 1 => ⟨x, 0, 2, by decide⟩
  | 2 => ⟨x, 0, 1, by decide⟩

theorem pl_inj {i j : Fin 3} {x y : QTorus N} : pl i x = pl j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    fin_cases i <;> fin_cases j <;> simp [pl] at h ⊢ <;> exact h
  · rintro ⟨rfl, rfl⟩; rfl

theorem back_qshift (x : QTorus N) (μ : Fin 4) : back (qshift x μ) μ = x := by
  funext ν; simp [qshift, back]

/-- Shift as an equivalence. -/
def sh (N : Fin 4 → ℕ) (μ : Fin 4) : QTorus N ≃ QTorus N :=
  ⟨fun x => qshift x μ, fun x => back x μ, fun x => back_qshift x μ, fun x => qshift_back x μ⟩

/-- Sum of `k` over the faces of the cube at `x`. -/
def cube (k : Plaquette (QTorus N) → ZMod 2) (x : QTorus N) : ZMod 2 :=
  ∑ i : Fin 3, (k (pl i x) + k (pl i (qshift x i.castSucc)))

theorem cube_add (k k' : Plaquette (QTorus N) → ZMod 2) (x : QTorus N) :
    cube (k + k') x = cube k x + cube k' x := by
  simp only [cube, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Indicator of one plaquette. -/
def del (p : Plaquette (QTorus N)) : Plaquette (QTorus N) → ZMod 2 := fun q => if q = p then 1 else 0

/-- Indicator of a finite set of plaquettes. -/
def ind (T : Finset (Plaquette (QTorus N))) : Plaquette (QTorus N) → ZMod 2 :=
  fun q => if q ∈ T then 1 else 0

theorem cube_del (j : Fin 3) (y z : QTorus N) :
    cube (del (pl j y)) z =
      (if z = y then 1 else 0) + if qshift z j.castSucc = y then 1 else 0 := by
  unfold cube del
  rw [Finset.sum_eq_single j]
  · simp [pl_inj]
  · intro i _ hi; simp [pl_inj, hi]
  · intro h; exact absurd (Finset.mem_univ j) h

/-! ## Trails -/

/-- A move: a normal direction and a side. -/
abbrev Mv := Fin 3 × Bool

def face (x : QTorus N) (m : Mv) : Plaquette (QTorus N) :=
  if m.2 then pl m.1 (qshift x m.1.castSucc) else pl m.1 x

def nxt (x : QTorus N) (m : Mv) : QTorus N :=
  if m.2 then qshift x m.1.castSucc else back x m.1.castSucc

theorem cube_face (x : QTorus N) (m : Mv) (z : QTorus N) :
    cube (del (face x m)) z = (if z = x then 1 else 0) + if z = nxt x m then 1 else 0 := by
  obtain ⟨i, b⟩ := m
  cases b
  · simp only [face, nxt, Bool.false_eq_true, if_false, cube_del]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h, back_qshift]
    · rw [h, qshift_back]
  · simp only [face, nxt, if_true, cube_del]
    rw [add_comm]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
    exact (sh N _).injective h

/-- Plaquettes crossed from `x` along the moves `l`. -/
def path (x : QTorus N) : List Mv → List (Plaquette (QTorus N))
  | [] => []
  | m :: l => face x m :: path (nxt x m) l

/-- End point. -/
def fin (x : QTorus N) : List Mv → QTorus N
  | [] => x
  | m :: l => fin (nxt x m) l

theorem path_snoc (m : Mv) : ∀ (l : List Mv) (x : QTorus N),
    path x (l ++ [m]) = path x l ++ [face (fin x l) m]
  | [], _ => rfl
  | a :: l, x => by simp [path, fin, path_snoc m l]

theorem length_path : ∀ (l : List Mv) (x : QTorus N), (path x l).length = l.length
  | [], _ => rfl
  | a :: l, x => by simp [path, length_path l]

theorem ind_insert {T : Finset (Plaquette (QTorus N))} {p : Plaquette (QTorus N)} (h : p ∉ T) :
    ind (insert p T) = del p + ind T := by
  funext q
  simp only [ind, del, Pi.add_apply, Finset.mem_insert]
  by_cases hq : q = p
  · subst hq; simp [h]
  · simp [hq]

theorem cube_path (z : QTorus N) : ∀ (l : List Mv) (x : QTorus N), (path x l).Nodup →
    cube (ind (path x l).toFinset) z = (if z = x then 1 else 0) + if z = fin x l then 1 else 0
  | [], x, _ => by rw [fin, two_z]; simp [path, cube, ind]
  | m :: l, x, h => by
    rw [path, List.nodup_cons] at h
    rw [path, List.toFinset_cons, ind_insert (by simpa using h.1), cube_add, cube_face,
      cube_path z l _ h.2, fin]
    linear_combination two_z (if z = nxt x m then 1 else 0)

/-- An open trail inside an even set extends. -/
theorem extend {M : Finset (Plaquette (QTorus N))} (hM : ∀ x, cube (ind M) x = 0) {x : QTorus N}
    {l : List Mv} (hn : (path x l).Nodup) (hs : ∀ p ∈ path x l, p ∈ M) (ho : fin x l ≠ x) :
    ∃ m, face (fin x l) m ∈ M ∧ face (fin x l) m ∉ path x l := by
  by_contra hc
  push Not at hc
  have h1 := cube_path (fin x l) l x hn
  rw [if_neg ho, if_pos rfl, zero_add] at h1
  have e : ∀ m, ind (path x l).toFinset (face (fin x l) m) = ind M (face (fin x l) m) := fun m => by
    unfold ind
    refine if_congr ⟨fun h => hs _ (by simpa using h), fun h => by simpa using hc m h⟩ rfl rfl
  have h2 : cube (ind (path x l).toFinset) (fin x l) = cube (ind M) (fin x l) := by
    unfold cube
    refine Finset.sum_congr rfl fun i _ => ?_
    have a := e (i, false)
    have b := e (i, true)
    simp only [face, Bool.false_eq_true, if_false, if_true] at a b
    rw [a, b]
  rw [h2, hM] at h1
  exact zero_ne_one h1

/-- A closed trail inside an even set, starting with any prescribed face. -/
theorem closed_trail {M : Finset (Plaquette (QTorus N))} (hM : ∀ x, cube (ind M) x = 0)
    (y : QTorus N) (m : Mv) (hy : face y m ∈ M) :
    ∃ l : List Mv, l ≠ [] ∧ (path y l).Nodup ∧ (∀ p ∈ path y l, p ∈ M) ∧ fin y l = y := by
  have key : ∀ k : ℕ, ∃ l : List Mv, l ≠ [] ∧ (path y l).Nodup ∧ (∀ p ∈ path y l, p ∈ M) ∧
      (fin y l = y ∨ k ≤ l.length) := by
    intro k
    induction k with
    | zero => exact ⟨[m], by simp, by simp [path], by simpa [path] using hy, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨l, h0, h1, h2, h3⟩ := ih
      by_cases hc : fin y l = y
      · exact ⟨l, h0, h1, h2, Or.inl hc⟩
      · obtain ⟨a, ha, hb⟩ := extend hM h1 h2 hc
        refine ⟨l ++ [a], by simp, ?_, ?_, Or.inr ?_⟩
        · rw [path_snoc]
          exact h1.append (by simp) (by simpa using hb)
        · intro p hp
          rw [path_snoc, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact h2 p hp
          · exact ha
        · simp only [List.length_append, List.length_singleton]
          have := h3.resolve_left hc
          omega
  obtain ⟨l, h0, h1, h2, h3⟩ := key (M.card + 1)
  refine ⟨l, h0, h1, h2, h3.resolve_right fun h => ?_⟩
  have : (path y l).toFinset.card ≤ M.card :=
    Finset.card_le_card fun p hp => h2 p (by simpa using hp)
  rw [List.toFinset_card_of_nodup h1, length_path] at this
  omega

/-! ## Flux through the `(0,1)` planes -/

variable [∀ μ, NeZero (N μ)]

/-- Indicator of the plane `x₂ = c`, `x₃ = 0`. -/
def pln (c : ZMod (N 2)) (y : QTorus N) : ZMod 2 := if y 2 = c ∧ y 3 = 0 then 1 else 0

/-- Sum of `k` over the `(0,1)` plaquettes of the plane `x₂ = c`, `x₃ = 0`. -/
def flux (k : Plaquette (QTorus N) → ZMod 2) (c : ZMod (N 2)) : ZMod 2 :=
  ∑ y, pln c y * k (pl 2 y)

theorem flux_add (k k' : Plaquette (QTorus N) → ZMod 2) (c : ZMod (N 2)) :
    flux (k + k') c = flux k c + flux k' c := by
  simp only [flux, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem sum_sh (μ : Fin 4) (f : QTorus N → ZMod 2) : ∑ y, f (qshift y μ) = ∑ y, f y :=
  Equiv.sum_comp (sh N μ) f

omit [∀ μ, NeZero (N μ)] in
theorem pln_side {μ : Fin 4} (h2 : (2 : Fin 4) ≠ μ) (h3 : (3 : Fin 4) ≠ μ) (c : ZMod (N 2))
    (y : QTorus N) : pln c (qshift y μ) = pln c y := by
  simp [pln, qshift, h2, h3]

theorem sum_side {μ : Fin 4} (h2 : (2 : Fin 4) ≠ μ) (h3 : (3 : Fin 4) ≠ μ) (c : ZMod (N 2))
    (f : QTorus N → ZMod 2) : ∑ y, pln c y * (f y + f (qshift y μ)) = 0 := by
  simp only [mul_add, Finset.sum_add_distrib]
  have := sum_sh μ fun y => pln c y * f y
  simp only [pln_side h2 h3] at this
  rw [this, two_z]

theorem flux_succ {k : Plaquette (QTorus N) → ZMod 2} (hk : ∀ x, cube k x = 0) (c : ZMod (N 2)) :
    flux k (c + 1) = flux k c := by
  have h : ∑ y, pln c y * cube k y = 0 := by simp [hk]
  have hsplit : ∀ y : QTorus N, pln c y * cube k y =
      pln c y * (k (pl 0 y) + k (pl 0 (qshift y (0 : Fin 3).castSucc))) +
      pln c y * (k (pl 1 y) + k (pl 1 (qshift y (1 : Fin 3).castSucc))) +
      pln c y * (k (pl 2 y) + k (pl 2 (qshift y (2 : Fin 3).castSucc))) := fun y => by
    rw [cube, Fin.sum_univ_three]; ring
  simp only [hsplit] at h
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h
  have h0 := sum_side (μ := (0 : Fin 3).castSucc) (by decide) (by decide) c fun y => k (pl 0 y)
  have h1 := sum_side (μ := (1 : Fin 3).castSucc) (by decide) (by decide) c fun y => k (pl 1 y)
  rw [h0, h1, add_zero, zero_add] at h
  simp only [mul_add, Finset.sum_add_distrib] at h
  have h2 := sum_sh (2 : Fin 4) fun y : QTorus N => pln (c + 1) y * k (pl 2 y)
  have e : ∀ y : QTorus N, pln (c + 1) (qshift y 2) = pln c y := fun y => by simp [pln, qshift]
  simp only [e] at h2
  have h3 : flux k c + flux k (c + 1) = 0 := by
    unfold flux; rw [← h2]; exact h
  linear_combination h3 - two_z (flux k c)

theorem flux_const {k : Plaquette (QTorus N) → ZMod 2} (hk : ∀ x, cube k x = 0) (c : ZMod (N 2)) :
    flux k c = flux k 0 := by
  have : ∀ n : ℕ, flux k (n : ZMod (N 2)) = flux k 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, flux_succ hk, ih]
  rw [← ZMod.natCast_zmod_val c, this]

theorem exists_of_flux {M : Finset (Plaquette (QTorus N))} {c : ZMod (N 2)}
    (h : flux (ind M) c = 1) : ∃ y : QTorus N, y 2 = c ∧ y 3 = 0 ∧ pl 2 y ∈ M := by
  by_contra hc
  push Not at hc
  have : flux (ind M) c = 0 := Finset.sum_eq_zero fun y _ => by
    unfold pln ind
    by_cases h1 : y 2 = c ∧ y 3 = 0
    · rw [if_neg (hc y h1.1 h1.2), mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [this] at h
  exact zero_ne_one h

/-- **A frustrated flux contains a long closed trail.** -/
theorem exists_loop {φ : Plaquette (QTorus N) → ZMod 2} (h0 : ∀ x, cube φ x = 0)
    (h1 : flux φ 0 = 1) : ∃ (y : QTorus N) (l : List Mv), y 2 = 0 ∧ y 3 = 0 ∧ (path y l).Nodup ∧
      (∀ p ∈ path y l, φ p = 1) ∧ N 2 ≤ l.length := by
  let good : Finset (Plaquette (QTorus N)) → Prop := fun M =>
    (∀ p ∈ M, φ p = 1) ∧ (∀ x, cube (ind M) x = 0) ∧ flux (ind M) 0 = 1
  have hex : ∃ M, good M := by
    have e : ind (Finset.univ.filter fun p => φ p = 1) = φ := by
      funext p
      rcases z_cases (φ p) with h | h <;> simp [ind, h]
    exact ⟨Finset.univ.filter fun p => φ p = 1, by simp, by rw [e]; exact h0, by rw [e]; exact h1⟩
  obtain ⟨M, hM, hmin⟩ : ∃ M, good M ∧ ∀ T, good T → M.card ≤ T.card := by
    have hne : (Finset.univ.filter good).Nonempty := by
      obtain ⟨M, hM⟩ := hex; exact ⟨M, by simp [hM]⟩
    obtain ⟨M, h, h'⟩ := Finset.exists_min_image _ Finset.card hne
    exact ⟨M, (Finset.mem_filter.1 h).2, fun T hT => h' T (by simp [hT])⟩
  obtain ⟨hφ, hc, hf⟩ := hM
  obtain ⟨y, y2, y3, hy⟩ := exists_of_flux hf
  obtain ⟨l, l0, l1, l2, l3⟩ := closed_trail hc y (2, false) (by simpa [face] using hy)
  refine ⟨y, l, y2, y3, l1, fun p hp => hφ p (l2 p hp), ?_⟩
  set T := (path y l).toFinset with hT
  have hTM : T ⊆ M := fun p hp => l2 p (by simpa [hT] using hp)
  have cT : ∀ x, cube (ind T) x = 0 := fun x => by rw [hT, cube_path x l y l1, l3, two_z]
  have hcard : T.card = l.length := by rw [hT, List.toFinset_card_of_nodup l1, length_path]
  have hpos : 0 < T.card := by rw [hcard]; exact List.length_pos_iff.2 l0
  have hsd : ind (M \ T) = ind M + ind T := by
    funext p
    simp only [ind, Pi.add_apply, Finset.mem_sdiff]
    by_cases a : p ∈ T
    · simp [a, hTM a, two_z]
    · simp [a]
  have fT : flux (ind T) 0 = 1 := by
    rcases z_cases (flux (ind T) 0) with h | h
    · exfalso
      have := hmin (M \ T) ⟨fun p hp => hφ p (Finset.mem_sdiff.1 hp).1,
        fun x => by rw [hsd, cube_add, hc, cT, add_zero], by rw [hsd, flux_add, hf, h, add_zero]⟩
      rw [Finset.card_sdiff_of_subset hTM] at this
      have := Finset.card_le_card hTM
      omega
    · exact h
  have hlev : ∀ c : ZMod (N 2), ∃ y : QTorus N, y 2 = c ∧ y 3 = 0 ∧ pl 2 y ∈ T := fun c =>
    exists_of_flux (by rw [flux_const cT, fT])
  choose g g1 _ g3 using hlev
  rw [← hcard, ← ZMod.card (N 2), ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun c => pl 2 (g c)) (fun c _ => g3 c) fun c _ c' _ h => ?_
  rw [← g1 c, ← g1 c', (pl_inj.1 h).2]

end YangMills.TrackBF

#print axioms YangMills.TrackBF.exists_loop
