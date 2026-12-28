import YangMills.TrackMM.TabD
import YangMills.TrackBK.GridL
import YangMills.TrackBK.Cert

/-!
# Track MM (10): one table for all base links

A base link has one of 16 parities and one of two colours. A signed permutation `xi, mu` of the axes takes each
of the 32 cases to the first one. `offs_ok` (kernel) says that the neighbours of a link go to the neighbours in
the table.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackMM

open TrackSC TrackSD TrackBK

/-- Where the axis `κ` of the table comes from, for a base link of direction `b`. -/
def ax (b κ : Fin 4) : Fin 4 := match b, κ with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 3 | 2, 1 => 2 | 2, 2 => 0 | 2, 3 => 1
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => 1
/-- The inverse. -/
def ia (b μ : Fin 4) : Fin 4 := match b, μ with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 3
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 1 | 2, 3 => 0
  | 3, 0 => 2 | 3, 1 => 3 | 3, 2 => 0 | 3, 3 => 1
/-- Whether the axis of the base link is reflected; `b'` is the direction of the other colour at the same site. -/
def fl (b b' : Fin 4) : Bool := match b, b' with
  | 2, 1 => true | 1, 3 => true | 3, 1 => true | 0, 3 => true | _, _ => false

theorem ia_one : ∀ b μ : Fin 4, (ia b μ).val = 1 → μ = b := by decide
theorem ia_self : ∀ b : Fin 4, (ia b b).val = 1 := by decide
theorem ax_cov : ∀ b κ : Fin 4, κ = ax b 0 ∨ κ = ax b 1 ∨ κ = ax b 2 ∨ κ = ax b 3 := by decide

theorem ci_dig {n0 n1 n2 n3 : ℕ} (h0 : n0 < 32) (h1 : n1 < 32) (h2 : n2 < 32) (h3 : n3 < 32) (u : ℕ) :
    ci (n0 + 32 * n1 + 1024 * n2 + 32768 * n3 + 1048576 * u)
      = n0 % 2 + 2 * (n1 % 2) + 4 * (n2 % 2) + 8 * (n3 % 2) + 16 * u := by
  have e1 : (n0 + 32 * n1 + 1024 * n2 + 32768 * n3 + 1048576 * u) / 32 = n1 + 32 * n2 + 1024 * n3 + 32768 * u := by omega
  have e2 : (n0 + 32 * n1 + 1024 * n2 + 32768 * n3 + 1048576 * u) / 1024 = n2 + 32 * n3 + 1024 * u := by omega
  have e3 : (n0 + 32 * n1 + 1024 * n2 + 32768 * n3 + 1048576 * u) / 32768 = n3 + 32 * u := by omega
  have e4 : (n0 + 32 * n1 + 1024 * n2 + 32768 * n3 + 1048576 * u) / 1048576 = u := by omega
  unfold ci; rw [e1, e2, e3, e4]; omega

/-- The new coordinates. -/
def xi (b b' : Fin 4) (m : ML) (κ : Fin 4) : ℤ :=
  if κ = 1 ∧ fl b b' = true then 1 - m.1 (ax b 1) - (if m.2 = b then 1 else 0) else m.1 (ax b κ)

/-- The number of the image. -/
def kz (b b' : Fin 4) (m : ML) : ℤ := (xi b b' m 0 + 16) + 32 * (xi b b' m 1 + 16) + 1024 * (xi b b' m 2 + 16)
  + 32768 * (xi b b' m 3 + 16) + 1048576 * ((ia b m.2).val : ℤ)

/-- Parities of the image, from the parities `r` of the link. -/
def pz (b b' : Fin 4) (r : Fin 4 → Bool) (μ : Fin 4) (κ : Fin 4) : ℕ :=
  (xi b b' (fun κ => if r κ then 1 else 0, μ) κ % 2).toNat

def cz (b b' : Fin 4) (r : Fin 4 → Bool) (μ : Fin 4) : ℕ := pz b b' r μ 0 + 2 * pz b b' r μ 1
  + 4 * pz b b' r μ 2 + 8 * pz b b' r μ 3 + 16 * (ia b μ).val

/-- The finite statement: the steps to the neighbours, for a base link `(q, c)` and a link of colour `c'` at a
site of parity `p`. -/
def symb (q : Fin 4 → Bool) (c : Bool) (p : Fin 4 → Bool) (c' : Bool) : Bool :=
  let b := co c q
  let b' := co (!c) q
  let μ := co c' p
  decide (((ty μ).map fun t => kz b b' (mnb (co !c') p (0, μ) t) - kz b b' (0, μ)).Perm
    ((offs.getD (cz b b' (fun κ => xor (q κ) (p κ)) μ) []).map fun o : ℕ => (o : ℤ) - 16777216)) &&
  (ty μ).all fun t => [0, 1, 2, 3].all fun κ => decide (-1 ≤ xi b b' (mnb (co !c') p (0, μ) t) κ - xi b b' (0, μ) κ)
    && decide (xi b b' (mnb (co !c') p (0, μ) t) κ - xi b b' (0, μ) κ ≤ 1)

set_option maxRecDepth 100000

theorem symb_0 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 false false a2 a3) false (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_1 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 false false a2 a3) true (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_2 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 false true a2 a3) false (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_3 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 false true a2 a3) true (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_4 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 true false a2 a3) false (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_5 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 true false a2 a3) true (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_6 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 true true a2 a3) false (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel
theorem symb_7 : ∀ a2 a3 b0 b1 b2 b3 c' : Bool, symb (q4 true true a2 a3) true (q4 b0 b1 b2 b3) c' = true := by
  decide +kernel

theorem symb_all (a0 a1 a2 a3 c b0 b1 b2 b3 c' : Bool) : symb (q4 a0 a1 a2 a3) c (q4 b0 b1 b2 b3) c' = true := by
  cases a0 <;> cases a1 <;> cases c
  · exact symb_0 _ _ _ _ _ _ _
  · exact symb_1 _ _ _ _ _ _ _
  · exact symb_2 _ _ _ _ _ _ _
  · exact symb_3 _ _ _ _ _ _ _
  · exact symb_4 _ _ _ _ _ _ _
  · exact symb_5 _ _ _ _ _ _ _
  · exact symb_6 _ _ _ _ _ _ _
  · exact symb_7 _ _ _ _ _ _ _

theorem symb_ok (q : Fin 4 → Bool) (c : Bool) (p : Fin 4 → Bool) (c' : Bool) : symb q c p c' = true := by
  rw [q4_eq q, q4_eq p]; exact symb_all _ _ _ _ _ _ _ _ _ _

/-! ### Translations -/

theorem mpar_add (q : Fin 4 → Bool) (x d : Fin 4 → ℤ) : mpar q (x + d) = mpar (mpar q x) d := by
  funext κ
  unfold mpar
  rw [Pi.add_apply, Bool.xor_assoc]
  congr 1
  rcases Int.emod_two_eq_zero_or_one (x κ) with h1 | h1 <;> rcases Int.emod_two_eq_zero_or_one (d κ) with h2 | h2 <;>
    simp [h1, h2, Int.add_emod]

/-- Translation of a link. -/
def sft (x : Fin 4 → ℤ) (m : ML) : ML := (x + m.1, m.2)

theorem stp_add (x d : Fin 4 → ℤ) (μ : Fin 4) (k : ℤ) : stp (x + d) μ k = x + stp d μ k := by
  funext κ; unfold stp; rw [Pi.add_apply, Pi.add_apply]; split_ifs <;> ring

theorem mlist_add (x : Fin 4 → ℤ) (m : ML) (t : Fin 4 × Bool) : mlist (sft x m) t = (mlist m t).map (sft x) := by
  unfold mlist sft
  split_ifs <;> simp [stp_add]

theorem mnb_add (f : (Fin 4 → Bool) → Fin 4) (q : Fin 4 → Bool) (x : Fin 4 → ℤ) (m : ML) (t : Fin 4 × Bool) :
    mnb f q (sft x m) t = sft x (mnb f (mpar q x) m t) := by
  unfold mnb
  rw [mlist_add, List.find?_map]
  have : ((fun l : ML => decide (f (mpar q l.1) = l.2)) ∘ sft x) = fun l : ML => decide (f (mpar (mpar q x) l.1) = l.2) := by
    funext l; simp only [Function.comp, sft, mpar_add]
  rw [this]
  cases (mlist m t).find? _ <;> rfl

theorem mnb_at (f : (Fin 4 → Bool) → Fin 4) (q : Fin 4 → Bool) (m : ML) (t : Fin 4 × Bool) :
    mnb f q m t = sft m.1 (mnb f (mpar q m.1) (0, m.2) t) := by
  rw [← mnb_add]; congr 1; unfold sft; simp

theorem xi_add (b b' : Fin 4) (x : Fin 4 → ℤ) (n : ML) (μ κ : Fin 4) :
    xi b b' (sft x n) κ - xi b b' (x, μ) κ = xi b b' n κ - xi b b' (0, μ) κ := by
  unfold xi sft
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> ring

theorem kz_add (b b' : Fin 4) (x : Fin 4 → ℤ) (n : ML) (μ : Fin 4) :
    kz b b' (sft x n) - kz b b' (x, μ) = kz b b' n - kz b b' (0, μ) := by
  have h0 := xi_add b b' x n μ 0; have h1 := xi_add b b' x n μ 1
  have h2 := xi_add b b' x n μ 2; have h3 := xi_add b b' x n μ 3
  have h4 : (sft x n).2 = n.2 := rfl
  unfold kz; rw [h4]; linarith

/-! ### Links in the box -/

/-- In the box. -/
def gd (b b' : Fin 4) (m : ML) : Prop := ∀ κ, 0 ≤ xi b b' m κ + 16 ∧ xi b b' m κ + 16 < 32

theorem xi_par (b b' : Fin 4) (m : ML) (κ : Fin 4) :
    xi b b' m κ % 2 = xi b b' (fun κ => if decide (m.1 κ % 2 = 1) then 1 else 0, m.2) κ % 2 := by
  unfold xi
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem kz_dig {b b' : Fin 4} {m : ML} (h : gd b b' m) : (kz b b' m).toNat = (xi b b' m 0 + 16).toNat
    + 32 * (xi b b' m 1 + 16).toNat + 1024 * (xi b b' m 2 + 16).toNat + 32768 * (xi b b' m 3 + 16).toNat
    + 1048576 * (ia b m.2).val := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold kz
  clear h
  revert h0 h1 h2 h3
  generalize xi b b' m 0 = a0
  generalize xi b b' m 1 = a1
  generalize xi b b' m 2 = a2
  generalize xi b b' m 3 = a3
  generalize (ia b m.2).val = u
  intros; omega

theorem mod_dig {a : ℤ} (h : 0 ≤ a + 16) : (a + 16).toNat % 2 = (a % 2).toNat := by omega

theorem ci_kz {q : Fin 4 → Bool} {b b' : Fin 4} {m : ML} (h : gd b b' m) :
    ci (kz b b' m).toNat = cz b b' (fun κ => xor (q κ) (mpar q m.1 κ)) m.2 := by
  have e : (fun κ => xor (q κ) (mpar q m.1 κ)) = fun κ => decide (m.1 κ % 2 = 1) := by
    funext κ; unfold mpar; rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have lt : ∀ κ, (xi b b' m κ + 16).toNat < 32 := fun κ => by have := h κ; omega
  have p : ∀ κ, (xi b b' m κ + 16).toNat % 2 = pz b b' (fun κ => decide (m.1 κ % 2 = 1)) m.2 κ := fun κ => by
    rw [mod_dig (h κ).1, xi_par]; rfl
  rw [e, kz_dig h, ci_dig (lt 0) (lt 1) (lt 2) (lt 3), p, p, p, p]; rfl

theorem kz_nn {b b' : Fin 4} {m : ML} (h : gd b b' m) : 0 ≤ kz b b' m := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold kz; omega

theorem inb_iff {b b' : Fin 4} {m : ML} (h : gd b b' m) (hi : inb (kz b b' m).toNat = true ∧
    inb ((kz b b' m).toNat / 32) = true ∧ inb ((kz b b' m).toNat / 1024) = true ∧
    inb ((kz b b' m).toNat / 32768) = true) (κ : Fin 4) : 1 ≤ xi b b' m κ + 16 ∧ xi b b' m κ + 16 ≤ 30 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  unfold inb at hi
  simp only [Bool.and_eq_true, Nat.ble_eq] at hi
  unfold kz at hi
  generalize e0 : xi b b' m 0 = a0 at *
  generalize e1 : xi b b' m 1 = a1 at *
  generalize e2 : xi b b' m 2 = a2 at *
  generalize e3 : xi b b' m 3 = a3 at *
  generalize (ia b m.2).val = u at *
  fin_cases κ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e0, e1, e2, e3] <;> omega

/-- The base link has the number `bk`, and no other link has. -/
theorem kz_base {b b' : Fin 4} {m : ML} (h : gd b b' m) : kz b b' m = 1589776 ↔ m = (0, b) := by
  constructor
  · intro e
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    unfold kz at e
    have hu : (ia b m.2).val = 1 := by omega
    have x0 : xi b b' m 0 = 0 := by omega
    have x1 : xi b b' m 1 = 0 := by omega
    have x2 : xi b b' m 2 = 0 := by omega
    have x3 : xi b b' m 3 = 0 := by omega
    have hm : m.2 = b := ia_one _ _ hu
    unfold xi at x0 x1 x2 x3
    rw [if_neg (by simp)] at x0 x2 x3
    rw [hm] at x1
    have x1' : m.1 (ax b 1) = 0 := by split_ifs at x1 <;> first | omega | simp_all
    refine Prod.ext (funext fun κ => ?_) hm
    have : κ = ax b 0 ∨ κ = ax b 1 ∨ κ = ax b 2 ∨ κ = ax b 3 := ax_cov b κ
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  · rintro rfl
    have hu : (ia b b).val = 1 := ia_self b
    unfold kz xi
    simp [hu]

/-- **Neighbours go to neighbours.** -/
theorem nb_keys {q : Fin 4 → Bool} {c c' : Bool} {m : ML} (hm : m.2 = co c' (mpar q m.1))
    (h : gd (co c q) (co (!c) q) m) (hi : ∀ κ, 1 ≤ xi (co c q) (co (!c) q) m κ + 16 ∧ xi (co c q) (co (!c) q) m κ + 16 ≤ 30) :
    (∀ n ∈ nb q c' m, gd (co c q) (co (!c) q) n) ∧
    ((nb q c' m).map fun n => (kz (co c q) (co (!c) q) n).toNat).Perm (nks (kz (co c q) (co (!c) q) m).toNat) := by
  have key := symb_ok q c (mpar q m.1) c'
  unfold symb at key
  dsimp only at key
  rw [Bool.and_eq_true, decide_eq_true_eq] at key
  set b := co c q with hb
  set b' := co (!c) q with hb'
  rw [← hm] at key
  obtain ⟨k1, k2⟩ := key
  have e : ∀ t, mnb (co !c') q m t = sft m.1 (mnb (co !c') (mpar q m.1) (0, m.2) t) := mnb_at _ _ _
  constructor
  · intro n hn κ
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hn
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 k2 t ht) κ (by revert κ; decide)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    have h2 := xi_add b b' m.1 (mnb (co !c') (mpar q m.1) (0, m.2) t) m.2 κ
    rw [← e] at h2
    have h3 := hi κ
    rw [show xi b b' m κ = xi b b' (m.1, m.2) κ from rfl] at h3
    omega
  · have k3 := k1.map fun z : ℤ => (kz b b' m + z).toNat
    rw [List.map_map, List.map_map] at k3
    unfold nks nb
    rw [ci_kz (q := q) h, List.map_map]
    have l1 : (ty m.2).map ((fun n => (kz b b' n).toNat) ∘ mnb (co !c') q m)
        = (ty m.2).map ((fun z : ℤ => (kz b b' m + z).toNat) ∘ fun t => kz b b' (mnb (co !c') (mpar q m.1) (0, m.2) t)
          - kz b b' (0, m.2)) := by
      refine List.map_congr_left fun t _ => ?_
      have h2 := kz_add b b' m.1 (mnb (co !c') (mpar q m.1) (0, m.2) t) m.2
      simp only [Function.comp]
      rw [← h2, ← e, show kz b b' (m.1, m.2) = kz b b' m from rfl]
      congr 1; ring
    have l2 : ∀ L : List ℕ, L.map (fun o => (kz b b' m).toNat + o - 16777216)
        = L.map ((fun z : ℤ => (kz b b' m + z).toNat) ∘ fun o : ℕ => (o : ℤ) - 16777216) := by
      intro L
      refine List.map_congr_left fun o _ => ?_
      have := kz_nn h
      simp only [Function.comp]; omega
    rw [l1, l2]; exact k3

end YangMills.TrackMM
