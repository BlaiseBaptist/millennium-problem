import YangMills.TrackBK.Grid

/-!
# Track BK (8): the kernel checks the certificate

16 parities and two colours of the base link, one theorem each, so that the kernel frees its cache in
between. No `native_decide`.
-/

namespace YangMills.TrackBK

/-- A parity class. -/
def q4 (a b c d : Bool) : Fin 4 → Bool := fun κ => match κ with
  | 0 => a | 1 => b | 2 => c | 3 => d

theorem q4_eq (q : Fin 4 → Bool) : q = q4 (q 0) (q 1) (q 2) (q 3) := by
  funext κ; fin_cases κ <;> rfl

set_option maxRecDepth 100000

theorem cert_00000 : chb (q4 false false false false) false = true := by decide +kernel
theorem cert_00001 : chb (q4 false false false false) true = true := by decide +kernel
theorem cert_00010 : chb (q4 false false false true) false = true := by decide +kernel
theorem cert_00011 : chb (q4 false false false true) true = true := by decide +kernel
theorem cert_00100 : chb (q4 false false true false) false = true := by decide +kernel
theorem cert_00101 : chb (q4 false false true false) true = true := by decide +kernel
theorem cert_00110 : chb (q4 false false true true) false = true := by decide +kernel
theorem cert_00111 : chb (q4 false false true true) true = true := by decide +kernel
theorem cert_01000 : chb (q4 false true false false) false = true := by decide +kernel
theorem cert_01001 : chb (q4 false true false false) true = true := by decide +kernel
theorem cert_01010 : chb (q4 false true false true) false = true := by decide +kernel
theorem cert_01011 : chb (q4 false true false true) true = true := by decide +kernel
theorem cert_01100 : chb (q4 false true true false) false = true := by decide +kernel
theorem cert_01101 : chb (q4 false true true false) true = true := by decide +kernel
theorem cert_01110 : chb (q4 false true true true) false = true := by decide +kernel
theorem cert_01111 : chb (q4 false true true true) true = true := by decide +kernel
theorem cert_10000 : chb (q4 true false false false) false = true := by decide +kernel
theorem cert_10001 : chb (q4 true false false false) true = true := by decide +kernel
theorem cert_10010 : chb (q4 true false false true) false = true := by decide +kernel
theorem cert_10011 : chb (q4 true false false true) true = true := by decide +kernel
theorem cert_10100 : chb (q4 true false true false) false = true := by decide +kernel
theorem cert_10101 : chb (q4 true false true false) true = true := by decide +kernel
theorem cert_10110 : chb (q4 true false true true) false = true := by decide +kernel
theorem cert_10111 : chb (q4 true false true true) true = true := by decide +kernel
theorem cert_11000 : chb (q4 true true false false) false = true := by decide +kernel
theorem cert_11001 : chb (q4 true true false false) true = true := by decide +kernel
theorem cert_11010 : chb (q4 true true false true) false = true := by decide +kernel
theorem cert_11011 : chb (q4 true true false true) true = true := by decide +kernel
theorem cert_11100 : chb (q4 true true true false) false = true := by decide +kernel
theorem cert_11101 : chb (q4 true true true false) true = true := by decide +kernel
theorem cert_11110 : chb (q4 true true true true) false = true := by decide +kernel
theorem cert_11111 : chb (q4 true true true true) true = true := by decide +kernel

theorem cert (q : Fin 4 → Bool) (c : Bool) : chb q c = true := by
  rw [q4_eq q]
  generalize q 0 = a0
  generalize q 1 = a1
  generalize q 2 = a2
  generalize q 3 = a3
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases c
  · exact cert_00000
  · exact cert_00001
  · exact cert_00010
  · exact cert_00011
  · exact cert_00100
  · exact cert_00101
  · exact cert_00110
  · exact cert_00111
  · exact cert_01000
  · exact cert_01001
  · exact cert_01010
  · exact cert_01011
  · exact cert_01100
  · exact cert_01101
  · exact cert_01110
  · exact cert_01111
  · exact cert_10000
  · exact cert_10001
  · exact cert_10010
  · exact cert_10011
  · exact cert_10100
  · exact cert_10101
  · exact cert_10110
  · exact cert_10111
  · exact cert_11000
  · exact cert_11001
  · exact cert_11010
  · exact cert_11011
  · exact cert_11100
  · exact cert_11101
  · exact cert_11110
  · exact cert_11111

end YangMills.TrackBK
