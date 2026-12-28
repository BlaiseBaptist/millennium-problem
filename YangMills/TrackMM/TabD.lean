import Mathlib.Tactic

/-!
# Track MM (5): the finite check

A search tree `BT` stores, for every link near the base link, a value `T · 2^32 + X` (units `10⁻⁹`) under the
number `key` of its displacement. `rowchk` is the check at one entry: the six neighbours are found by adding
the offsets `offs`, and the inequalities of the supersolution are compared in whole numbers.
The kernel does the arithmetic. The numbers come from `num/cert.py`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackMM

/-- Search trees. -/
inductive BT where
  | e : BT
  | n : BT → ℕ → ℕ → BT → BT

/-- The value at `k`, or `0`. -/
def BT.find (k : ℕ) (t : BT) : ℕ :=
  BT.rec (motive := fun _ => ℕ) 0
    (fun _ k' v _ fl fr => cond (Nat.blt k k') fl (cond (Nat.beq k k') v fr)) t

/-- A condition at every entry. -/
def BT.all (p : ℕ → ℕ → Bool) (t : BT) : Bool :=
  BT.rec (motive := fun _ => Bool) true (fun _ k v _ al ar => and (p k v) (and al ar)) t

/-- Evaluate a number first. -/
def frc (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (f 0) (fun k _ => f (k + 1)) n

theorem frc_eq (n : ℕ) (f : ℕ → Bool) : frc n f = f n := by cases n <;> rfl

/-- Evaluate the numbers of a list first. -/
def frcL : List ℕ → (List ℕ → Bool) → Bool
  | [], f => f []
  | a :: l, f => frc a fun a' => frcL l fun l' => f (a' :: l')

theorem frcL_eq (l : List ℕ) : ∀ f : List ℕ → Bool, frcL l f = f l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons a l ih => intro f; rw [frcL, frc_eq, ih]

/-- Far value, base value, number of the base link. -/
def FAR : ℕ := 6498916958125822
def V1 : ℕ := 4294967297735979467
def bk : ℕ := 1589776

def vt (v : ℕ) : ℕ := Nat.shiftRight v 32
def vx (v : ℕ) : ℕ := Nat.mod v 4294967296

/-- Offsets of the neighbours, plus `2^24`, by parities and direction. -/
def offs : List (List ℕ) := [[],
  [],
  [],
  [],
  [16777184, 16777248, 18873344, 18874368, 19890177, 19922945],
  [16777184, 16777248, 18873345, 18874369, 19890176, 19922944],
  [16777184, 16777248, 18873345, 18874369, 19890176, 19922944],
  [16777184, 16777248, 18873344, 18874368, 19890177, 19922945],
  [16777184, 16777248, 18873344, 18874368, 19890177, 19922945],
  [16777184, 16777248, 18873345, 18874369, 19890176, 19922944],
  [16777184, 16777248, 18873345, 18874369, 19890176, 19922944],
  [16777184, 16777248, 18873344, 18874368, 19890177, 19922945],
  [],
  [],
  [],
  [],
  [16777215, 16777217, 17824768, 17825792, 18841632, 18874400],
  [16777215, 16777217, 17824800, 17825824, 18841600, 18874368],
  [16777215, 16777217, 17824800, 17825824, 18841600, 18874368],
  [16777215, 16777217, 17824768, 17825792, 18841632, 18874400],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [16777215, 16777217, 17824768, 17825792, 18841632, 18874400],
  [16777215, 16777217, 17824800, 17825824, 18841600, 18874368],
  [16777215, 16777217, 17824800, 17825824, 18841600, 18874368],
  [16777215, 16777217, 17824768, 17825792, 18841632, 18874400],
  [14681087, 14681088, 15728608, 15728640, 16744448, 16809984],
  [],
  [],
  [14681087, 14681088, 15728608, 15728640, 16744448, 16809984],
  [14680063, 14680064, 15729632, 15729664, 16744448, 16809984],
  [],
  [],
  [14680063, 14680064, 15729632, 15729664, 16744448, 16809984],
  [14680063, 14680064, 15729632, 15729664, 16744448, 16809984],
  [],
  [],
  [14680063, 14680064, 15729632, 15729664, 16744448, 16809984],
  [14681087, 14681088, 15728608, 15728640, 16744448, 16809984],
  [],
  [],
  [14681087, 14681088, 15728608, 15728640, 16744448, 16809984],
  [],
  [13664255, 13664256, 14680032, 14680064, 16776192, 16778240],
  [13664255, 13664256, 14680032, 14680064, 16776192, 16778240],
  [],
  [],
  [13631487, 13631488, 14712800, 14712832, 16776192, 16778240],
  [13631487, 13631488, 14712800, 14712832, 16776192, 16778240],
  [],
  [],
  [13631487, 13631488, 14712800, 14712832, 16776192, 16778240],
  [13631487, 13631488, 14712800, 14712832, 16776192, 16778240],
  [],
  [],
  [13664255, 13664256, 14680032, 14680064, 16776192, 16778240],
  [13664255, 13664256, 14680032, 14680064, 16776192, 16778240],
  []]

/-- Parities and direction of a key. -/
def ci (k : ℕ) : ℕ := k % 2 + 2 * ((k / 32) % 2) + 4 * ((k / 1024) % 2) + 8 * ((k / 32768) % 2) + 16 * (k / 1048576)

/-- Coordinates away from the edge of the box. -/
def inb (a : ℕ) : Bool := Nat.ble 1 (a % 32) && Nat.ble (a % 32) 30

/-- The numbers of the neighbours. -/
def nks (k : ℕ) : List ℕ := (offs.getD (ci k) []).map fun o => k + o - 16777216

/-- Absent links have the far value. -/
def fv (v : ℕ) : ℕ := cond (Nat.beq v 0) FAR v

/-- Sum over the neighbours other than the base link. -/
def sm' (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: l => cond (Nat.beq w V1) (sm' f l) (f w + sm' f l)
/-- Number of neighbours equal to the base link. -/
def nb1 : List ℕ → ℕ
  | [] => 0
  | w :: l => cond (Nat.beq w V1) (1 + nb1 l) (nb1 l)

/-- The check for one edge: the values derived for the edge are positive. -/
def edgechk (v w : ℕ) : Bool :=
  Nat.beq w V1 || (Nat.ble (100 * vt v) (1843 * vt w) &&
    Nat.ble (1100865653888070000 * vx v + 2569374792078107711 * vt v + 1)
      (6873533364949562500 * vx w + 236223808410699800 * vt w))

/-- Means. -/
def chA (v : ℕ) (L : List ℕ) : Bool :=
  Nat.ble (4 * (sm' (fun w => 1843 * vt w) L + nb1 L * 1827000000000))
    (45675 * vt v + sm' (fun _ => 400 * vt v) L)
/-- Covariances. -/
def chB (v : ℕ) (L : List ℕ) : Bool :=
  Nat.ble (2000 * (sm' (fun w => 1650473244210000 * vx w + 3852136120057133 * vt w) L
      + nb1 L * 6614662381258235677618218))
    (20430647081842200000 * vx v + 2000 * sm' (fun _ => 89823932766400 * vx v + 354158633299400 * vt v) L)
/-- Neighbours of the base link. -/
def chD (v : ℕ) (L : List ℕ) : Bool :=
  Nat.beq (nb1 L) 0 || (Nat.ble (vt v) 193212518 && (Nat.ble (vx v) 1138753591 &&
    (Nat.ble (2000 * (sm' (fun w => 1650473244210000 * vx w + 3852136120057133 * vt w) L
        + 1216640434528512000000000))
      (12469405247680361397958800000 + 2000 * sm' (fun _ => 89823932766400 * vx v + 354158633299400 * vt v) L) &&
    Nat.ble (4 * sm' (fun w => 1843 * vt w) L) (1516946452875 + sm' (fun _ => 400 * vt v) L))))

/-- Everything at one link. -/
def chk (v : ℕ) (L : List ℕ) : Bool := L.all (edgechk v) && (chA v L && (chB v L && chD v L))

/-- The check at one entry. -/
def rowchk (t : BT) (k v : ℕ) : Bool :=
  (inb k && (inb (k / 32) && (inb (k / 1024) && inb (k / 32768)))) &&
  frcL ((nks k).map fun j => t.find j) fun R =>
    (Nat.beq v FAR || R.all fun r => !(Nat.beq r 0)) &&
    cond (Nat.beq k bk) (Nat.beq v V1) (!(Nat.beq v V1) && frcL (R.map fv) fun L => chk v L)

end YangMills.TrackMM
