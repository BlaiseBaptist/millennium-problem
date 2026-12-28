import YangMills.TrackSD.Colours

/-!
# Track BK (7): the finite certificate

The B- and C-links form a graph of degree 6. Pairs of links are put in 8 classes by the number of walks
of length 1, 2, 3 between them: `1` equal, `2` neighbours, `3, 4` one or two common neighbours,
`5, 6, 7` one, two or four walks of length 3, `0` everything else. `tT`, `tX` give a value to each class,
in units of `10⁻⁶`. `cert` checks the inequalities of the supersolution at every link near the base link,
for the 16 parities and the two colours of the base link. The kernel does the arithmetic.
-/

set_option autoImplicit false

open Function

namespace YangMills.TrackBK

open TrackSC TrackSD

/-- The two colours: `true` for B, `false` for C. -/
def co (c : Bool) : (Fin 4 → Bool) → Fin 4 := if c then patB else patC

/-- The link at the origin. -/
def bs (q : Fin 4 → Bool) (c : Bool) : ML := (0, co c q)

/-- The types of the plaquettes at a link with direction `μ`. -/
def ty (μ : Fin 4) : List (Fin 4 × Bool) :=
  match μ with
  | 0 => [(1, false), (1, true), (2, false), (2, true), (3, false), (3, true)]
  | 1 => [(0, false), (0, true), (2, false), (2, true), (3, false), (3, true)]
  | 2 => [(0, false), (0, true), (1, false), (1, true), (3, false), (3, true)]
  | 3 => [(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)]

/-- Neighbours of the link `m` of colour `c`. -/
def nb (q : Fin 4 → Bool) (c : Bool) (m : ML) : List ML := (ty m.2).map (mnb (co !c) q m)

/-- One coordinate in `0, …, 6`. -/
def dg (z : ℤ) : ℕ := (z + 3).toNat

/-- Inside the box of radius 3. -/
def ib (m : ML) : Bool := (dg (m.1 0) < 7 && dg (m.1 1) < 7 && dg (m.1 2) < 7 && dg (m.1 3) < 7) &&
  (decide (-3 ≤ m.1 0) && decide (-3 ≤ m.1 1) && decide (-3 ≤ m.1 2) && decide (-3 ≤ m.1 3))

/-- Number of a link in the box. -/
def cd (a b c d : ℕ) (μ : Fin 4) : ℕ := a + 7 * b + 49 * c + 343 * d + 2401 * μ.val

def cdm (m : ML) : ℕ := cd (dg (m.1 0)) (dg (m.1 1)) (dg (m.1 2)) (dg (m.1 3)) m.2

/-- Ends of walks, coded in base 16. -/
def enc (L : List ML) : ℕ := L.foldl (fun a m => a + 16 ^ cdm m) 0

def l1 (q : Fin 4 → Bool) (c : Bool) : List ML := nb q c (bs q c)
def l2 (q : Fin 4 → Bool) (c : Bool) : List ML := (l1 q c).flatMap (nb q !c)
def l3 (q : Fin 4 → Bool) (c : Bool) : List ML := (l2 q c).flatMap (nb q c)

/-- Digit `k`. -/
def dgt (w k : ℕ) : ℕ := (w >>> (4 * k)) % 16

/-- The class of the link number `k`. -/
def clk (w1 w2 w3 k : ℕ) : ℕ :=
  match dgt w1 k with
  | _ + 1 => 2
  | 0 => match dgt w2 k with
    | 1 => 3
    | _ + 2 => 4
    | 0 => match dgt w3 k with
      | 0 => 0
      | 1 => 5
      | 2 => 6
      | _ + 3 => 7

/-- The class of a link, given the walks from the base link number `z`. -/
def clw (w1 w2 w3 z : ℕ) (m : ML) : ℕ :=
  if ib m then (if cdm m = z then 1 else clk w1 w2 w3 (cdm m)) else 0

/-- Values for the means, times `10⁶`. -/
def tT (k : ℕ) : ℕ := match k with
  | 0 => 11801 | 1 => 1000000 | 2 => 164436 | 3 => 35008 | 4 => 55841 | 5 => 12927 | 6 => 16118 | _ => 22500
/-- Values for the covariances, times `10⁶`. -/
def tX (k : ℕ) : ℕ := match k with
  | 0 => 297131 | 1 => 1436644 | 2 => 961210 | 3 => 468745 | 4 => 612727 | 5 => 304141 | 6 => 336052
  | _ => 399872

/-- The inequalities at one link. -/
def ineq (k A B : ℕ) : Bool :=
  Nat.ble (11 * A) (80 * tT k) &&
  Nat.ble (348028125 * A + 138875000 * B) (1000000000 * tX k) &&
  Nat.ble (72692000 * A + 138875000 * B) (930000000 * tX k) &&
  (!(Nat.beq k 2) || Nat.ble (348028125 * A + 138875000 * B)
    (510000 * 1000000000 + 252500000 * 1000000 + 138875000 * 1436644))

/-- The check at a link `m` of colour `c'`. -/
def chm (q : Fin 4 → Bool) (w1 w2 w3 z : ℕ) (c' : Bool) (m : ML) : Bool :=
  Nat.beq (clw w1 w2 w3 z m) 1 ||
    (let K := (nb q c' m).map (clw w1 w2 w3 z)
     ineq (clw w1 w2 w3 z m) (K.map tT).sum (K.map tX).sum)

/-- Evaluate the argument first. -/
def force (n : ℕ) (f : ℕ → Bool) : Bool :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem force_eq (n : ℕ) (f : ℕ → Bool) : force n f = f n := by cases n <;> rfl

/-- The link with coordinates `a - 3, …`. -/
def dec4 (a b c d : ℕ) (μ : Fin 4) : ML :=
  (fun κ => match κ with
    | 0 => (a : ℤ) - 3 | 1 => (b : ℤ) - 3 | 2 => (c : ℤ) - 3 | 3 => (d : ℤ) - 3, μ)

def r7 : List ℕ := [0, 1, 2, 3, 4, 5, 6]
def r4 : List (Fin 4) := [0, 1, 2, 3]

/-- All links with a class other than `0`: their neighbours pass the check. -/
def chw (q : Fin 4 → Bool) (z w1 w2 w3 : ℕ) : Bool :=
  r4.all fun μ => r7.all fun d => r7.all fun c => r7.all fun b => r7.all fun a =>
    let k := cd a b c d μ
    (Nat.beq (clk w1 w2 w3 k) 0 && !(Nat.beq k z)) ||
      (let m := dec4 a b c d μ
       let c' := decide (patB (mpar q m.1) = μ)
       (nb q c' m).all (chm q w1 w2 w3 z !c'))

/-- The check for one base link. -/
def chb (q : Fin 4 → Bool) (c : Bool) : Bool :=
  force (enc (l1 q c)) fun w1 => force (enc (l2 q c)) fun w2 => force (enc (l3 q c)) fun w3 =>
    ((nb q c (bs q c)).all fun m => Nat.beq (clw w1 w2 w3 (cdm (bs q c)) m) 2) &&
      chw q (cdm (bs q c)) w1 w2 w3

/-- The class of a link relative to the base link. -/
def cls (q : Fin 4 → Bool) (c : Bool) (m : ML) : ℕ :=
  clw (enc (l1 q c)) (enc (l2 q c)) (enc (l3 q c)) (cdm (bs q c)) m

theorem chb_split {q : Fin 4 → Bool} {c : Bool} (h : chb q c = true) :
    (∀ m ∈ nb q c (bs q c), cls q c m = 2) ∧
      chw q (cdm (bs q c)) (enc (l1 q c)) (enc (l2 q c)) (enc (l3 q c)) = true := by
  unfold chb at h
  rw [force_eq, force_eq, force_eq, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun m hm => Nat.eq_of_beq_eq_true (h.1 m hm), h.2⟩

theorem ib_iff {m : ML} (h : ib m = true) : ∀ κ, -3 ≤ m.1 κ ∧ m.1 κ ≤ 3 := by
  unfold ib dg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, ⟨⟨b0, b1⟩, b2⟩, b3⟩ := h
  intro κ
  fin_cases κ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem dec4_cd {m : ML} (h : ib m = true) :
    dec4 (dg (m.1 0)) (dg (m.1 1)) (dg (m.1 2)) (dg (m.1 3)) m.2 = m := by
  have := ib_iff h
  refine Prod.ext (funext fun κ => ?_) rfl
  have := this κ
  unfold dec4 dg
  fin_cases κ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;> omega

theorem dgt5 {a b c d e a' b' c' d' e' : ℕ} (ha : a < 7) (hb : b < 7) (hc : c < 7) (hd : d < 7)
    (ha' : a' < 7) (hb' : b' < 7) (hc' : c' < 7) (hd' : d' < 7)
    (h : a + 7 * b + 49 * c + 343 * d + 2401 * e = a' + 7 * b' + 49 * c' + 343 * d' + 2401 * e') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  have h1 : a = a' := by omega
  subst h1
  have h2 : b = b' := by omega
  subst h2
  have h3 : c = c' := by omega
  subst h3
  have h4 : d = d' := by omega
  subst h4
  exact ⟨rfl, rfl, rfl, rfl, by omega⟩

theorem dg_lt {z : ℤ} (h : -3 ≤ z ∧ z ≤ 3) : dg z < 7 := by unfold dg; omega
theorem dg_inj {z z' : ℤ} (h : -3 ≤ z ∧ z ≤ 3) (h' : -3 ≤ z' ∧ z' ≤ 3) (e : dg z = dg z') : z = z' := by
  unfold dg at e; omega

theorem cdm_inj {m m' : ML} (h : ib m = true) (h' : ib m' = true) (e : cdm m = cdm m') : m = m' := by
  have a := ib_iff h
  have b := ib_iff h'
  obtain ⟨e0, e1, e2, e3, e4⟩ := dgt5 (dg_lt (a 0)) (dg_lt (a 1)) (dg_lt (a 2)) (dg_lt (a 3))
    (dg_lt (b 0)) (dg_lt (b 1)) (dg_lt (b 2)) (dg_lt (b 3)) e
  refine Prod.ext (funext fun κ => ?_) (Fin.ext e4)
  fin_cases κ
  · exact dg_inj (a 0) (b 0) e0
  · exact dg_inj (a 1) (b 1) e1
  · exact dg_inj (a 2) (b 2) e2
  · exact dg_inj (a 3) (b 3) e3

theorem ib_bs (q : Fin 4 → Bool) (c : Bool) : ib (bs q c) = true := by
  unfold ib bs dg; simp

theorem cls_bs (q : Fin 4 → Bool) (c : Bool) : cls q c (bs q c) = 1 := by
  unfold cls clw; rw [if_pos (ib_bs q c), if_pos rfl]

theorem clk_ne_one (w1 w2 w3 k : ℕ) : clk w1 w2 w3 k ≠ 1 := by
  unfold clk; repeat' split
  all_goals decide

theorem eq_bs {q : Fin 4 → Bool} {c : Bool} {m : ML} (h : cls q c m = 1) : m = bs q c := by
  unfold cls clw at h
  by_cases h1 : ib m = true
  · rw [if_pos h1] at h
    by_cases h2 : cdm m = cdm (bs q c)
    · exact cdm_inj h1 (ib_bs q c) h2
    · rw [if_neg h2] at h; exact absurd h (clk_ne_one _ _ _ _)
  · rw [if_neg h1] at h; exact absurd h (by decide)

theorem dg_mem {z : ℤ} (h : -3 ≤ z ∧ z ≤ 3) : dg z ∈ r7 := by
  unfold dg r7
  have : (z + 3).toNat < 7 := by omega
  interval_cases (z + 3).toNat <;> simp

/-- **What the certificate says.** -/
theorem ineq_near {q : Fin 4 → Bool} {c : Bool} (h : chb q c = true) {m : ML} (hm : cls q c m ≠ 0)
    {c' : Bool} (hc' : c' = decide (patB (mpar q m.1) = m.2)) {m' : ML} (hm' : m' ∈ nb q c' m)
    (hne : m' ≠ bs q c) :
    ineq (cls q c m') ((nb q (!c') m').map fun n => tT (cls q c n)).sum
      ((nb q (!c') m').map fun n => tX (cls q c n)).sum = true := by
  have h2 := (chb_split h).2
  have hib : ib m = true := by
    by_contra hc; apply hm; unfold cls clw; rw [if_neg hc]
  have hb := ib_iff hib
  unfold chw at h2
  simp only [List.all_eq_true] at h2
  have h3 := h2 m.2 (by unfold r4; generalize m.2 = μ; revert μ; decide) _ (dg_mem (hb 3)) _
    (dg_mem (hb 2)) _ (dg_mem (hb 1)) _ (dg_mem (hb 0))
  rw [dec4_cd hib, ← hc', Bool.or_eq_true] at h3
  rcases h3 with h3 | h3
  · exfalso
    rw [Bool.and_eq_true] at h3
    have e1 := Nat.eq_of_beq_eq_true h3.1
    have e2 : cdm m ≠ cdm (bs q c) := fun e => by
      have h4 := h3.2
      rw [show cd (dg (m.1 0)) (dg (m.1 1)) (dg (m.1 2)) (dg (m.1 3)) m.2 = cdm m from rfl, e] at h4
      simp at h4
    apply hm
    unfold cls clw
    rw [if_pos hib, if_neg e2]; exact e1
  · rw [List.all_eq_true] at h3
    have h4 := h3 m' hm'
    unfold chm at h4
    rw [Bool.or_eq_true] at h4
    rcases h4 with h4 | h4
    · exact absurd (eq_bs (Nat.eq_of_beq_eq_true h4)) hne
    · dsimp only at h4
      rw [List.map_map, List.map_map] at h4
      exact h4

/-- Far away nothing is close. -/
theorem ineq_far (k : ℕ) {A B : ℕ} (hA : A ≤ 6 * tT 0) (hB : B ≤ 6 * tX 0) : ineq k A B = true := by
  have h1 : tT 0 ≤ tT k ∧ tX 0 ≤ tX k := by
    rcases Nat.lt_or_ge k 7 with hk | hk
    · interval_cases k <;> decide
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 7 := ⟨k - 7, by omega⟩
      exact ⟨(by decide : tT 0 ≤ 22500), (by decide : tX 0 ≤ 399872)⟩
  have h2 : tT 0 = 11801 := rfl
  have h3 : tX 0 = 297131 := rfl
  unfold ineq
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inr ?_⟩ <;> omega

theorem ineq_mono {k A B A' B' : ℕ} (hA : A ≤ A') (hB : B ≤ B') (h : ineq k A' B' = true) :
    ineq k A B = true := by
  unfold ineq at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at *
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h4.imp id fun h4 => ?_⟩ <;> omega

end YangMills.TrackBK
