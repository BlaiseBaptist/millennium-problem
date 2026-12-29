import MassGap.FluxReachFlux

/-! # Connected sets of bad cubes are short

* `diam_lt_of_good`: in an allowed configuration every connected part of the bad cubes extends over less than `d` steps,
  not only inside one window;
* `diam_le_of_sparse`: in the core the parts are much shorter;
* `short_walls`: a connected set of cubes that avoids all good walls of a grid stays inside one block or runs along bad
  walls, and in the core it is short. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset
open YangMills.LocalBox

variable {l : ℕ+}

/-! ## Chains -/

theorem cdist_self (a : ZMod l.val) : cdist a a = 0 := by simp [cdist]

theorem cdist_add_le (a b : ZMod l.val) (m : ℕ) : cdist (a + (m : ZMod l.val)) b ≤ cdist a b + m := by
  have h : cdist (a + (m : ZMod l.val)) a ≤ m := cdist_le_of_eq (m := (m : ℤ)) (by simp)
  have := cdist_triangle (a + (m : ZMod l.val)) a b; omega

theorem add_cast' (t : ZMod l.val) (r : ℕ) : t + (r : ZMod l.val) = (((t.val + r : ℕ) : ℤ) : ZMod l.val) := by
  push_cast; rw [ZMod.natCast_zmod_val]

theorem add_cast₂ (t : ZMod l.val) (r m : ℕ) : t + (r : ZMod l.val) + (m : ZMod l.val) = t + ((r + m : ℕ) : ZMod l.val) := by
  push_cast; ring

theorem touch_cdist {c c' : Cube l} (h : Touch c c') (a : Axis) : cdist (c.1 a) (c'.1 a) ≤ 1 := by
  have e : ∀ (z : Site l) (k : Axis), ∃ m : ℕ, m ≤ 1 ∧ (z + Pi.single k 1 : Site l) a = z a + (m : ZMod l.val) := fun z k => by
    by_cases hk : a = k
    · subst hk; exact ⟨1, le_rfl, by simp⟩
    · exact ⟨0, zero_le_one, by simp [hk]⟩
  have key : ∀ (z : Site l) (y y' : Site l) (k k' : Axis), (y = z ∨ y = z + Pi.single k 1) → (y' = z ∨ y' = z + Pi.single k' 1) →
      ∃ m m' : ℕ, m ≤ 1 ∧ m' ≤ 1 ∧ y a = z a + (m : ZMod l.val) ∧ y' a = z a + (m' : ZMod l.val) := by
    intro z y y' k k' hy hy'
    obtain ⟨m, hm, h1⟩ := e z k
    obtain ⟨m', hm', h2⟩ := e z k'
    rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact ⟨0, 0, by simp⟩
    · exact ⟨0, m', by simp, hm', by simp, h2⟩
    · exact ⟨m, 0, hm, by simp, h1, by simp⟩
    · exact ⟨m, m', hm, hm', h1, h2⟩
  obtain ⟨z, h1, h2⟩ := h
  obtain ⟨m, m', hm, hm', e1, e2⟩ := key z _ _ _ _ h1 h2
  rw [e1, e2]
  exact (cdist_le_of_eq (m := (m : ℤ) - m') (by push_cast; ring)).trans (by omega)

theorem exists_chain {B : Set (Cube l)} {c c' : Cube l} (hc : c ∈ B) (h : Conn B c c') :
    ∃ (m : ℕ) (f : ℕ → Cube l), f 0 = c ∧ f m = c' ∧ (∀ i, i ≤ m → f i ∈ B) ∧ ∀ i, i < m → Touch (f i) (f (i + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => c, rfl, rfl, fun _ _ => hc, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | @tail b e _ h' ih =>
    obtain ⟨m, f, f0, fm, fB, fT⟩ := ih
    refine ⟨m + 1, fun i => if i ≤ m then f i else e, by simp [f0], by simp, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only; split_ifs with h
      · exact fB i h
      · exact h'.2.1
    · dsimp only
      rw [if_pos (by omega : i ≤ m)]
      split_ifs with h
      · exact fT i (by omega)
      · obtain rfl : i = m := by omega
        rw [fm]; exact h'.2.2

/-- Up to the first exit from a window, a chain takes all distances in one coordinate. -/
theorem first_exit {f : ℕ → Cube l} {m t : ℕ} (_ : 0 < t) (hf : ∀ i, i < m → Touch (f i) (f (i + 1))) {a : Axis}
    (h : t ≤ cdist ((f m).1 a) ((f 0).1 a)) : ∃ (b : Axis) (s : ℕ → ℕ), ∀ j < t, s j ≤ m ∧
      cdist ((f (s j)).1 b) ((f 0).1 b) = j ∧ ∀ a, cdist ((f (s j)).1 a) ((f 0).1 a) < t := by
  classical
  have hex : ∃ n, ∃ b, t ≤ cdist ((f n).1 b) ((f 0).1 b) := ⟨m, a, h⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := Nat.find_spec hex
  rw [← hn] at hb
  have hnm : n ≤ m := hn ▸ Nat.find_min' hex ⟨a, h⟩
  have hlt : ∀ i < n, ∀ b, cdist ((f i).1 b) ((f 0).1 b) < t := fun i hi b => by
    have := Nat.find_min hex (hn ▸ hi : i < Nat.find hex)
    push Not at this; exact this b
  have key : ∀ j < t, ∃ i < n, cdist ((f i).1 b) ((f 0).1 b) = j := by
    intro j hj
    have hex' : ∃ i, j < cdist ((f i).1 b) ((f 0).1 b) := ⟨n, by omega⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Nat.find hex' := ⟨_, rfl⟩
    have h1 := Nat.find_spec hex'
    rw [← hi] at h1
    have hin : i ≤ n := hi ▸ Nat.find_min' hex' (by omega)
    have hi0 : i ≠ 0 := fun h => by rw [h, cdist_self] at h1; omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have h2 := Nat.find_min hex' (hi ▸ Nat.lt_succ_self k : k < Nat.find hex')
    have h3 := touch_cdist (hf k (by omega)) b
    have h4 := cdist_triangle ((f (k + 1)).1 b) ((f k).1 b) ((f 0).1 b)
    rw [cdist_comm] at h3
    exact ⟨k, by omega, by omega⟩
  choose! s hs1 hs2 using key
  exact ⟨b, s, fun j hj => ⟨(hs1 j hj).le.trans hnm, hs2 j hj, hlt _ (hs1 j hj)⟩⟩

/-- A connected set that extends far has many cubes in a window. -/
theorem many_cubes {B : Set (Cube l)} {c c' : Cube l} (hc : c ∈ B) (h : Conn B c c') {t : ℕ} (ht : 0 < t) {a : Axis}
    (hd : t ≤ cdist (c'.1 a) (c.1 a)) : ∃ A : Finset (Cube l), (∀ e ∈ A, Conn B c e ∧ ∀ a, cdist (e.1 a) (c.1 a) < t) ∧ t ≤ #A := by
  classical
  obtain ⟨m, f, f0, fm, fB, fT⟩ := exists_chain hc h
  obtain ⟨b, s, hs⟩ := first_exit ht fT (a := a) (by rw [fm, f0]; exact hd)
  have hcon : ∀ i ≤ m, Conn B c (f i) := fun i => by
    induction i with
    | zero => intro _; rw [f0]; exact .refl
    | succ i ih => exact fun hi => (ih (by omega)).tail ⟨fB i (by omega), fB (i + 1) hi, fT i (by omega)⟩
  refine ⟨(range t).image fun j => f (s j), fun e he => ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_image.1 he
    obtain ⟨h1, -, h3⟩ := hs j (mem_range.1 hj)
    rw [f0] at h3; exact ⟨hcon _ h1, h3⟩
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    have h1 := (hs i (mem_range.1 hi)).2.1
    have h2 := (hs j (mem_range.1 hj)).2.1
    rw [← h1, ← h2]
    exact congrArg (fun c : Cube l => cdist (c.1 b) ((f 0).1 b)) hij

theorem diam_le_card {B : Set (Cube l)} {K : Finset (Cube l)} (hK : K ∈ parts B) : diam K ≤ #K := by
  classical
  refine Finset.sup_le fun q hq => ?_
  obtain ⟨h1, h2⟩ := mem_product.1 hq
  have h2 := (mem_product.1 h2).1
  obtain ⟨hb, he⟩ := part_eq hK h2
  rcases Nat.eq_zero_or_pos (cdist (q.1.1 q.2.2) (q.2.1.1 q.2.2)) with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  · rw [← he] at h1
    obtain ⟨A, hA, hc⟩ := many_cubes hb (mem_part'.1 h1) h0 le_rfl
    refine hc.trans (card_le_card fun e h => ?_)
    rw [← he]; exact mem_part'.2 (hA e h).1

/-! ## Allowed configurations -/

section Window
variable {g : GaugeGroup} {P D : ℕ+}

theorem cell_two {x : Site (P * D)} {a : Axis} {t : ZMod (P * D : ℕ+).val} {r : ℕ} (hr : r ≤ D) (h : x a = t + (r : ZMod (P * D : ℕ+).val)) :
    cellOf P D x a = ((t.val / (D : ℕ) : ℕ) : ZMod P.val) ∨ cellOf P D x a = ((t.val / (D : ℕ) : ℕ) : ZMod P.val) + 1 := by
  have hD : 0 < (D : ℕ) := D.pos
  have h1 : x a = (((t.val + r : ℕ) : ℤ) : ZMod (P * D : ℕ+).val) := by
    rw [h]; exact add_cast' t r
  rw [cell_intCast x a h1]
  have h2 := Nat.div_add_mod t.val D
  have h3 := Nat.mod_lt t.val hD
  obtain ⟨q, hq⟩ : ∃ q, q = t.val / (D : ℕ) := ⟨_, rfl⟩
  rw [← hq] at h2 ⊢
  have h4 : (((t.val + r : ℕ) : ℤ) / ((D : ℕ) : ℤ)) = (((t.val + r) / (D : ℕ) : ℕ) : ℤ) := by push_cast; rfl
  rw [h4, Int.cast_natCast]
  have h5 : (t.val + r) / (D : ℕ) = q ∨ (t.val + r) / (D : ℕ) = q + 1 := by
    have h6 : q ≤ (t.val + r) / (D : ℕ) := by rw [Nat.le_div_iff_mul_le hD, mul_comm]; omega
    have h7 : (t.val + r) / (D : ℕ) < q + 2 := by
      have : (q + 2) * (D : ℕ) = D * q + 2 * D := by ring
      exact (Nat.div_lt_iff_lt_mul hD).2 (by omega)
    omega
  rcases h5 with h5 | h5 <;> rw [h5]
  · exact Or.inl rfl
  · right; push_cast; rfl

/-- Corners of the faces of a cube are at most three steps up. -/
theorem corner_offset {c : Cube l} {p : Site l × Directions} (hp : p ∈ faces c) {x : Site l} (hx : x ∈ corners p) (a : Axis) :
    ∃ m : ℕ, m ≤ 3 ∧ x a = c.1 a + (m : ZMod l.val) := by
  have e : ∀ (z : Site l) (k : Axis), ∃ m : ℕ, m ≤ 1 ∧ (z + Pi.single k 1 : Site l) a = z a + (m : ZMod l.val) := fun z k => by
    by_cases hk : a = k
    · subst hk; exact ⟨1, le_rfl, by simp⟩
    · exact ⟨0, zero_le_one, by simp [hk]⟩
  have h1 : ∃ m : ℕ, m ≤ 1 ∧ p.1 a = c.1 a + (m : ZMod l.val) := by
    obtain ⟨-, -, h | ⟨k, -, -, -, h⟩⟩ := hp
    · exact ⟨0, zero_le_one, by rw [h]; simp⟩
    · rw [h]; exact e _ k
  obtain ⟨m, hm, h1⟩ := h1
  simp only [corners, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨m, by omega, h1⟩
  · obtain ⟨m', hm', h2⟩ := e p.1 p.2.val.1
    exact ⟨m + m', by omega, by rw [h2, h1]; push_cast; ring⟩
  · obtain ⟨m', hm', h2⟩ := e p.1 p.2.val.2
    exact ⟨m + m', by omega, by rw [h2, h1]; push_cast; ring⟩

/-- Points at pairwise distance at most `d` lie in an interval of length `d`. -/
theorem exists_arc {J : Type} (s : Finset J) (hs : s.Nonempty) (v : J → ZMod l.val) {d : ℕ} (hd : 3 * d < l.val)
    (h : ∀ i ∈ s, ∀ j ∈ s, cdist (v i) (v j) ≤ d) : ∃ t, ∀ i ∈ s, ∃ r : ℕ, r ≤ d ∧ v i = t + (r : ZMod l.val) := by
  obtain ⟨j0, hj0⟩ := hs
  let o : J → ℤ := fun i => (v i - v j0).valMinAbs
  obtain ⟨j1, hj1, hmin⟩ := exists_min_image s o ⟨j0, hj0⟩
  have ho : ∀ i, ((o i : ℤ) : ZMod l.val) = v i - v j0 := fun i => ZMod.coe_valMinAbs _
  refine ⟨v j1, fun i hi => ⟨(o i - o j1).toNat, ?_, ?_⟩⟩
  · have h1 : (o i).natAbs ≤ d := h i hi j0 hj0
    have h2 : (o j1).natAbs ≤ d := h j1 hj1 j0 hj0
    obtain ⟨w, hw⟩ : ∃ w, w = (v i - v j1).valMinAbs := ⟨_, rfl⟩
    have h3 : w.natAbs ≤ d := hw ▸ h i hi j1 hj1
    have h4 : ((o i - o j1 - w : ℤ) : ZMod l.val) = 0 := by
      push_cast; rw [ho, ho, hw, ZMod.coe_valMinAbs]; ring
    have h5 : o i - o j1 - w = 0 :=
      Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h4) (by rw [abs_lt]; omega)
    omega
  · have h1 := hmin i hi
    have h2 : (((o i - o j1).toNat : ℕ) : ℤ) = o i - o j1 := Int.toNat_of_nonneg (by omega)
    have h3 := congrArg (Int.cast (R := ZMod l.val)) h2
    rw [Int.cast_natCast] at h3
    rw [h3]; push_cast; rw [ho, ho]; ring

/-- **The rule bounds every connected part of the bad cubes.** -/
theorem diam_lt_of_good {κ : Cover g} {d : ℕ} (hd : 0 < d) (hdD : d + 3 ≤ D) (hP : 3 ≤ P.val) {U : Configuration g (P * D)}
    (hU : U ∈ (lineRule κ P D d).good) {K : Finset (Cube (P * D))} (hK : K ∈ parts {c | U ∉ clean κ c}) : diam K < d := by
  classical
  by_contra hcon
  have hcon' : ∃ c ∈ K, ∃ c' ∈ K, ∃ a, d ≤ cdist (c.1 a) (c'.1 a) := by
    by_contra h; push Not at h; exact hcon (diam_lt hd h)
  obtain ⟨c, hc, c', hc', a, ha⟩ := hcon'
  obtain ⟨hcB, he⟩ := part_eq hK hc
  rw [← he] at hc'
  obtain ⟨m, f, f0, fm, fB, fT⟩ := exists_chain hcB (mem_part'.1 hc')
  have hex : ∃ n, ∃ i ≤ n, ∃ a, d ≤ cdist ((f i).1 a) ((f n).1 a) := ⟨m, 0, Nat.zero_le _, a, by rw [f0, fm]; exact ha⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨i0, hi0, a0, ha0⟩ := Nat.find_spec hex
  rw [← hn] at hi0 ha0
  have hnm : n ≤ m := hn ▸ Nat.find_min' hex ⟨0, Nat.zero_le _, a, by rw [f0, fm]; exact ha⟩
  have hlt : ∀ j < n, ∀ i ≤ j, ∀ a, cdist ((f i).1 a) ((f j).1 a) < d := fun j hj i hi a => by
    have := Nat.find_min hex (hn ▸ hj : j < Nat.find hex)
    push Not at this; exact this i hi a
  have hall : ∀ j ≤ n, ∀ i ≤ j, ∀ a, cdist ((f i).1 a) ((f j).1 a) ≤ d := fun j hj i hi a => by
    rcases hj.lt_or_eq with h | rfl
    · exact (hlt j h i hi a).le
    · rcases hi.lt_or_eq with h | rfl
      · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        have h1 := hlt k (by omega) i (by omega) a
        have h2 := touch_cdist (fT k (by omega)) a
        have := cdist_triangle ((f i).1 a) ((f k).1 a) ((f (k + 1)).1 a); omega
      · rw [cdist_self]; omega
  have hall' : ∀ i ∈ range (n + 1), ∀ j ∈ range (n + 1), ∀ a, cdist ((f i).1 a) ((f j).1 a) ≤ d := fun i hi j hj a => by
    rcases le_total i j with h | h
    · exact hall j (by simpa [Nat.lt_succ_iff] using hj) i h a
    · rw [cdist_comm]; exact hall i (by simpa [Nat.lt_succ_iff] using hi) j h a
  have h3d : 3 * d < (P * D : ℕ+).val := by
    show 3 * d < (P : ℕ) * (D : ℕ)
    have hP' : 3 ≤ (P : ℕ) := hP
    nlinarith
  choose t ht using fun a => exists_arc (l := P * D) (range (n + 1)) ⟨0, by simp⟩ (fun i => (f i).1 a) h3d
    fun i hi j hj => hall' i hi j hj a
  let b : Site P := fun a => (((t a).val / (D : ℕ) : ℕ) : ZMod P.val)
  have hA : LongIn d b ((range (n + 1)).image f) := by
    refine ⟨fun e he p hp x hx => ?_, fun e he e' he' => ?_, f i0, mem_image_of_mem _ (mem_range.2 (by omega)), f n,
      mem_image_of_mem _ (mem_range.2 (by omega)), a0, ha0⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      simp only [window, mem_filter, mem_univ, true_and]
      intro a
      obtain ⟨r, hr, h1⟩ := ht a i hi
      obtain ⟨m', hm', h2⟩ := corner_offset hp hx a
      exact cell_two (r := r + m') (by omega) (by rw [h2, h1]; exact add_cast₂ _ _ _)
    · have con : ∀ i ≤ n, Relation.ReflTransGen
          (fun x y => x ∈ (range (n + 1)).image f ∧ y ∈ (range (n + 1)).image f ∧ Touch x y) (f 0) (f i) := fun i => by
        induction i with
        | zero => exact fun _ => .refl
        | succ i ih => exact fun hi => (ih (by omega)).tail ⟨mem_image_of_mem _ (mem_range.2 (by omega)),
            mem_image_of_mem _ (mem_range.2 (by omega)), fT i (by omega)⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      obtain ⟨j, hj, rfl⟩ := mem_image.1 he'
      have h1 : Conn (((range (n + 1)).image f : Finset (Cube (P * D))) : Set (Cube (P * D))) (f 0) (f i) :=
        con i (by simpa [Nat.lt_succ_iff] using hi)
      exact Relation.ReflTransGen.trans h1.symm (con j (by simpa [Nat.lt_succ_iff] using hj))
  obtain ⟨e, he, hcl⟩ := hU b _ hA
  obtain ⟨i, hi, rfl⟩ := mem_image.1 he
  exact fB i (by have := mem_range.1 hi; omega) hcl

end Window

/-! ## The core -/

/-- Few cubes of `B` in each window of `2 L + 1` steps. -/
def Few (c L : ℕ) (B : Set (Cube l)) : Prop :=
  ∀ (x : Site l) (A : Finset (Cube l)), (∀ e ∈ A, ∀ a, cdist (e.1 a) (x a) ≤ L) → (∀ e ∈ A, e ∈ B) → c * #A ≤ L

theorem diam_le_of_few {c L : ℕ} (hc : 8 ≤ c) {B : Set (Cube l)} (hB : Few c L B) {K : Finset (Cube l)} (hK : K ∈ parts B) :
    diam K ≤ L / 8 := by
  refine Nat.lt_succ_iff.1 (diam_lt (Nat.succ_pos _) fun e he e' he' a => ?_)
  by_contra h
  obtain ⟨hb, hp⟩ := part_eq hK he'
  rw [← hp] at he
  obtain ⟨A, hA, hcard⟩ := many_cubes hb (mem_part'.1 he) (Nat.succ_pos (L / 8)) (not_lt.1 h)
  have h1 := hB e'.1 A (fun x hx a => by have := (hA x hx).2 a; omega) fun x hx => (hA x hx).1.mem hb
  have : 8 * (L / 8 + 1) ≤ c * #A := Nat.mul_le_mul hc hcard
  omega

theorem card_near (c : ZMod l.val) (r : ℕ) : #(univ.filter fun x : ZMod l.val => cdist x c ≤ r) ≤ 2 * r + 1 := by
  have h : #(univ.filter fun x : ZMod l.val => cdist x c ≤ r) ≤ #(Finset.Icc (-(r : ℤ)) r) :=
    card_le_card_of_injOn (fun x => (x - c).valMinAbs) (fun x hx => by
      have h1 : (x - c).valMinAbs.natAbs ≤ r := (mem_filter.1 hx).2
      simp only [coe_Icc, Set.mem_Icc]; omega) fun x _ y _ h => sub_left_injective (ZMod.injective_valMinAbs h)
  refine h.trans (le_of_eq ?_)
  rw [Int.card_Icc]; omega

/-- **A chain that stays near the bad cubes is short.** -/
theorem chain_short {c L H : ℕ} (hL : 4 * H + 8 ≤ L) (hc : 8 * H + 24 ≤ c) {B : Set (Cube l)} (hB : Few c L B)
    {m : ℕ} {f : ℕ → Cube l} (hf : ∀ i, i < m → Touch (f i) (f (i + 1)))
    (hn : ∀ i, i ≤ m → ∃ K ∈ parts B, ∀ a, cdist ((f i).1 a) (ctr K a) ≤ diam K + H) (a : Axis) :
    cdist ((f m).1 a) ((f 0).1 a) < L / 2 := by
  classical
  by_contra hcon
  obtain ⟨b, s, hs⟩ := first_exit (by omega : 0 < L / 2) hf (not_lt.1 hcon)
  choose! K hK hKd using hn
  have hdiam : ∀ {K}, K ∈ parts B → diam K ≤ L / 8 := fun hK => diam_le_of_few (by omega) hB hK
  let S := (range (L / 2)).image fun j => K (s j)
  have hS : ∀ k ∈ S, ∃ j < L / 2, K (s j) = k := fun k hk => by
    obtain ⟨j, hj, h⟩ := mem_image.1 hk; exact ⟨j, mem_range.1 hj, h⟩
  have hSp : ∀ k ∈ S, k ∈ parts B := fun k hk => by
    obtain ⟨j, hj, rfl⟩ := hS k hk; exact hK _ (hs j hj).1
  -- few values for each part
  have h1 : L / 2 ≤ ∑ k ∈ S, (2 * (diam k + H) + 1) := by
    calc L / 2 = #(range (L / 2)) := (card_range _).symm
      _ = ∑ k ∈ S, #((range (L / 2)).filter fun j => K (s j) = k) :=
        card_eq_sum_card_fiberwise fun j hj => mem_coe.2 (mem_image_of_mem _ hj)
      _ ≤ _ := sum_le_sum fun k _ => by
        refine le_trans ?_ (card_near (ctr k b) (diam k + H))
        refine card_le_card_of_injOn (fun j => (f (s j)).1 b) (fun j hj => ?_) fun j hj j' hj' h => ?_
        · obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 hj)
          have := hKd (s j) (hs j (mem_range.1 h1)).1 b
          rw [h2] at this
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)
        · have h1 := (hs j (mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1)).2.1
          have h2 := (hs j' (mem_range.1 (mem_filter.1 (mem_coe.1 hj')).1)).2.1
          rw [← h1, ← h2]
          exact congrArg (fun x => cdist x ((f 0).1 b)) h
  have h2 : ∑ k ∈ S, (2 * (diam k + H) + 1) ≤ (2 * H + 3) * ∑ k ∈ S, #k := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have h3 := diam_le_card (hSp k hk)
    have h4 : 1 ≤ #k := by
      obtain ⟨e, -, rfl⟩ := mem_parts.1 (hSp k hk)
      exact card_pos.2 ⟨e, mem_part'.2 .refl⟩
    nlinarith
  have h3 : ∑ k ∈ S, #k = #(S.biUnion id) := (card_biUnion fun k hk k' hk' hne => by
    refine disjoint_left.2 fun e he he' => hne ?_
    rw [← (part_eq (hSp k hk) he).2, ← (part_eq (hSp k' hk') he').2]).symm
  have h4 := hB (f 0).1 (S.biUnion id) (fun e he a => by
    obtain ⟨k, hk, hek⟩ := mem_biUnion.1 he
    obtain ⟨j, hj, rfl⟩ := hS k hk
    have hek : e ∈ K (s j) := hek
    have hp := hSp _ hk
    have hne : (K (s j)).Nonempty := ⟨e, hek⟩
    have hctr : ctr (K (s j)) = hne.choose.1 := dif_pos hne
    have e1 := le_diam hek hne.choose_spec a
    rw [← hctr] at e1
    have e2 := hKd (s j) (hs j hj).1 a
    have e3 := (hs j hj).2.2 a
    have e4 := hdiam hp
    have e5 := cdist_triangle (e.1 a) (ctr (K (s j)) a) ((f 0).1 a)
    have e6 := cdist_triangle (ctr (K (s j)) a) ((f (s j)).1 a) ((f 0).1 a)
    have e7 := cdist_comm (ctr (K (s j)) a) ((f (s j)).1 a)
    omega) fun e he => by
      obtain ⟨k, hk, hek⟩ := mem_biUnion.1 he
      exact (part_eq (hSp k hk) hek).1
  rw [← h3] at h4
  have h5 : 4 * ((2 * H + 3) * ∑ k ∈ S, #k) ≤ c * ∑ k ∈ S, #k := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-! ## Walls -/

section Walls
variable {M : ℕ} (g : Grid l M)

/-- The cube lies in a wall whose plaquettes are small. -/
def GoodWall (w : Site l × Axis → W) (η : ℝ) (c : Cube l) : Prop :=
  g.cut (c.1 c.2) ∧ GoodBox w (g.cor c.1) η (co3 c.2) (g.sides (g.cor c.1))

theorem pt_cdist (z : Site l) (i j : Ix) (a : Axis) : cdist (pt z i a) (pt z j a) ≤ max (i a) (j a) := by
  refine (cdist_le_of_eq (m := (i a : ℤ) - (j a : ℤ)) (by simp only [pt]; push_cast; ring)).trans (by omega)

theorem co_le (x : Site l) (a : Axis) : g.co x a ≤ 2 * M := (g.co_lt x a).le.trans (g.len_le _)

/-- **Connected sets that avoid the good walls are short.** -/
theorem short_walls {c L d : ℕ} (hM : 0 < M) (hL : 4 * (6 * M + 1) + 8 ≤ L) (hc : 8 * (6 * M + 1) + 24 ≤ c)
    (hd : L / 2 ≤ d) (hd' : 2 * M < d) {B : Set (Cube l)} (hB : Few c L B) {w : Site l × Axis → W} {η : ℝ}
    (hp : ∀ p : Site l × Directions, ¬ nu (coverPlaq w p) ≤ η → ∃ K ∈ parts B, ∀ a, cdist (p.1 a) (ctr K a) ≤ diam K + 1) :
    Short d {e | ¬ GoodWall g w η e} := by
  classical
  -- the cube is near a bad cube
  let Near : Cube l → Prop := fun e => ∃ K ∈ parts B, ∀ a, cdist (e.1 a) (ctr K a) ≤ diam K + (6 * M + 1)
  -- the cube lies inside the block `z`, all walls of which are good
  let Inn : Site l → Cube l → Prop := fun z e => g.cor e.1 = z ∧ ¬ g.cut (e.1 e.2) ∧ (∀ a, g.cut (z a)) ∧
    ∀ k, ∀ z', (z' = z ∨ z' = pt z (Pi.single k (g.sides z k))) → GoodBox w z' η (co3 k) (g.sides z')
  have bad : ∀ (e : Cube l) (z' : Site l) (I : Finset Axis), ¬ GoodBox w z' η I (g.sides z') →
      (∀ a, cdist (e.1 a) (z' a) ≤ 4 * M) → Near e := by
    intro e z' I h1 h2
    unfold GoodBox at h1
    push Not at h1
    obtain ⟨i, hi, a, b, hab, -, -, -, -, h3⟩ := h1
    obtain ⟨K, hK, hKd⟩ := hp _ (not_le.2 h3)
    refine ⟨K, hK, fun a => ?_⟩
    have e1 := hKd a
    have e2 := h2 a
    have e3 := pt_cdist z' 0 i a
    have e4 : i a ≤ 2 * M := (hi a).1.trans (g.len_le _)
    have e5 : pt z' 0 a = z' a := by simp [pt]
    rw [e5] at e3
    simp only [Pi.zero_apply] at e3
    have e6 := cdist_triangle (e.1 a) (z' a) (ctr K a)
    have e7 := cdist_triangle (z' a) (pt z' i a) (ctr K a)
    simp only at e1
    omega
  have dcor : ∀ (x : Site l) a, cdist (x a) (g.cor x a) ≤ 2 * M := fun x a => by
    have := pt_cdist (g.cor x) (g.co x) 0 a
    rw [g.pt_co] at this
    have e5 : pt (g.cor x) 0 a = g.cor x a := by simp [pt]
    rw [e5] at this
    simp only [Pi.zero_apply] at this
    have := co_le g x a; omega
  have dich : ∀ e, ¬ GoodWall g w η e → Near e ∨ Inn (g.cor e.1) e := by
    intro e he
    by_cases h1 : g.cut (e.1 e.2)
    · left
      have : ¬ GoodBox w (g.cor e.1) η (co3 e.2) (g.sides (g.cor e.1)) := fun h => he ⟨h1, h⟩
      exact bad e _ _ this fun a => (dcor e.1 a).trans (by omega)
    · by_cases h2 : ∀ k, ∀ z', (z' = g.cor e.1 ∨ z' = pt (g.cor e.1) (Pi.single k (g.sides (g.cor e.1) k))) →
          GoodBox w z' η (co3 k) (g.sides z')
      · exact Or.inr ⟨rfl, h1, g.cut_cor e.1, h2⟩
      · left
        push Not at h2
        obtain ⟨k, z', hz', h3⟩ := h2
        refine bad e z' _ h3 fun a => ?_
        rcases hz' with rfl | rfl
        · exact (dcor e.1 a).trans (by omega)
        · have e1 := dcor e.1 a
          have e2 := pt_cdist (g.cor e.1) 0 (Pi.single k (g.sides (g.cor e.1) k)) a
          have e5 : pt (g.cor e.1) 0 a = g.cor e.1 a := by simp [pt]
          rw [e5] at e2
          have e3 : (Pi.single k (g.sides (g.cor e.1) k) : Ix) a ≤ 2 * M := by
            by_cases h : a = k
            · subst h; simp only [Pi.single_eq_same]; exact g.len_le _
            · simp [h]
          have e4 := cdist_triangle (e.1 a) (g.cor e.1 a) (pt (g.cor e.1) (Pi.single k (g.sides (g.cor e.1) k)) a)
          simp only [Pi.zero_apply] at e2
          omega
  -- a step from the inside of a good block stays inside
  have stay : ∀ z e e', Inn z e → Touch e e' → ¬ GoodWall g w η e' → Inn z e' := by
    rintro z e e' ⟨hz, hcut, hzc, hgood⟩ ⟨y, hy, hy'⟩ he'
    obtain ⟨hyc, hyz⟩ : g.cor y = z ∧ True := by
      refine ⟨?_, trivial⟩
      rcases hy with hy | hy
      · rw [← hy]; exact hz
      · funext a
        have e1 := congrFun (g.pt_co e.1) a
        rw [hz] at e1
        by_cases ha : a = e.2
        · subst ha
          have h0 : g.co e.1 e.2 ≠ 0 := fun h => hcut (by
            rw [← e1, pt, h]; simpa using hzc e.2)
          obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hlt := g.co_lt e.1 e.2
          rw [hz] at hlt
          refine (g.co_eq (hzc e.2) (by omega : i < g.len (z e.2)) ?_).1
          have e2 : e.1 e.2 = y e.2 + 1 := by rw [hy]; simp
          rw [pt, hi, e2] at e1
          push_cast at e1
          exact (add_right_cancel (b := (1 : ZMod l.val)) (by rw [← e1]; ring))
        · have e2 : e.1 a = y a := by rw [hy]; simp [ha]
          have hlt := g.co_lt e.1 a
          rw [hz] at hlt
          exact (g.co_eq (hzc a) hlt (by rw [← e2]; exact e1.symm)).1
    have yp := g.pt_co y
    rw [hyc] at yp
    have ylt := fun a => g.co_lt y a
    rw [hyc] at ylt
    rcases hy' with hy' | hy'
    · by_cases hc' : g.cut (e'.1 e'.2)
      · exact absurd ⟨hc', by rw [hy', hyc]; exact hgood e'.2 z (Or.inl rfl)⟩ he'
      · exact ⟨by rw [hy', hyc], hc', hzc, hgood⟩
    · obtain ⟨k, hk⟩ : ∃ k, k = e'.2 := ⟨_, rfl⟩
      rw [← hk] at hy'
      have hoth : ∀ a, a ≠ k → e'.1 a = y a := fun a ha => by rw [hy']; simp [ha]
      have hya : ∀ a, y a = z a + (g.co y a : ZMod l.val) := fun a => (congrFun yp a).symm
      have hkk : e'.1 k = z k + ((g.co y k + 1 : ℕ) : ZMod l.val) := by
        calc e'.1 k = y k + 1 := by rw [hy']; simp
          _ = z k + (g.co y k : ZMod l.val) + 1 := congrArg (· + 1) (hya k)
          _ = _ := by push_cast; ring
      rcases Nat.lt_or_ge (g.co y k + 1) (g.len (z k)) with h1 | h1
      · have hcc : ¬ g.cut (e'.1 e'.2) := by rw [← hk, hkk]; exact g.inner _ (hzc k) _ (Nat.succ_pos _) h1
        refine ⟨funext fun a => ?_, hcc, hzc, hgood⟩
        by_cases ha : a = k
        · subst ha; exact (g.co_eq (hzc a) h1 hkk).1
        · exact (g.co_eq (hzc a) (ylt a) ((hoth a ha).trans (hya a))).1
      · have h2 : g.co y k + 1 = g.len (z k) := le_antisymm (ylt k) h1
        rw [h2] at hkk
        have hcc : g.cut (e'.1 e'.2) := by rw [← hk, hkk]; exact g.next _ (hzc k)
        have hcor : g.cor e'.1 = pt z (Pi.single k (g.sides z k)) := funext fun a => by
          by_cases ha : a = k
          · subst ha
            have : e'.1 a = e'.1 a + ((0 : ℕ) : ZMod l.val) := by simp
            have hc2 : g.cut (e'.1 a) := by rw [hk]; exact hcc
            rw [(g.co_eq (z := e'.1) hc2 (hM.trans_le (g.le_len _ hc2)) this).1, hkk]
            simp [pt, Grid.sides]
          · rw [(g.co_eq (hzc a) (ylt a) ((hoth a ha).trans (hya a))).1]; simp [pt, ha]
        exact absurd ⟨hcc, by rw [hcor, ← hk]; exact hgood k _ (Or.inr rfl)⟩ he'
  intro e e' hcon a
  by_cases he : ¬ GoodWall g w η e
  swap
  · cases Relation.ReflTransGen.cases_head hcon with
    | inl h => rw [h, cdist_self]; omega
    | inr h => obtain ⟨_, h1, _⟩ := h; exact absurd h1.1 he
  have he' : ¬ GoodWall g w η e' := hcon.mem he
  by_cases hin : ∃ z, Inn z e
  · obtain ⟨z, hz⟩ := hin
    have hz' : Inn z e' := by
      have key : ∀ b, Conn {e | ¬ GoodWall g w η e} e b → Inn z b := fun b hb => by
        induction hb with
        | refl => exact hz
        | tail _ h' ih => exact stay z _ _ ih h'.2.2 h'.2.1
      exact key e' hcon
    have h1 := pt_cdist z (g.co e.1) (g.co e'.1) a
    have e1 := g.pt_co e.1
    have e2 := g.pt_co e'.1
    rw [hz.1] at e1; rw [hz'.1] at e2
    rw [e1, e2] at h1
    have := co_le g e.1 a; have := co_le g e'.1 a; omega
  · obtain ⟨m, f, f0, fm, fB, fT⟩ := exists_chain (B := {e | ¬ GoodWall g w η e}) he hcon
    have hnear : ∀ i ≤ m, Near (f i) := fun i hi => by
      rcases dich _ (fB i hi) with h | h
      · exact h
      · exfalso
        have back : ∀ j ≤ i, Inn (g.cor (f i).1) (f (i - j)) := fun j => by
          induction j with
          | zero => exact fun _ => h
          | succ j ih =>
            intro hj
            have h1 := fT (i - (j + 1)) (by omega)
            rw [show i - (j + 1) + 1 = i - j by omega] at h1
            obtain ⟨y, y1, y2⟩ := h1
            exact stay _ _ _ (ih (by omega)) ⟨y, y2, y1⟩ (fB _ (by omega))
        have := back i le_rfl
        rw [Nat.sub_self, f0] at this
        exact hin ⟨_, this⟩
    have := chain_short hL hc hB fT hnear a
    rw [fm, f0, cdist_comm] at this
    omega

end Walls

end YangMills.FluxReach

#print axioms YangMills.FluxReach.diam_lt_of_good
#print axioms YangMills.FluxReach.short_walls
