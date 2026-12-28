import MassGap.Averaged

/-! # The unit of length in the box criteria

**The mass gap is not proved.** In `GradedCondition` and `AveragedCondition` a cell is one physical unit of the family. The published
statement does not say how that unit compares with the correlation length, and `LocalDecay` for some rate does not depend on it. Here the
cell may have any whole number `ℓ` of units.

* `Rescaled C C' ℓ`: `C'` has the same lattices and couplings as `C`, with cells of `ℓ` units of `C`;
* `coarse`: it exists if `ℓ` divides all periods;
* `AnyUnit C`: the averaged criterion for cells of some size. **Open.** The old criterion is `ℓ = 1` (`anyUnit_of_averaged`);
* `localDecay_of_anyUnit`, `su2_massGapStrong_of_anyUnit`: it still gives `LocalDecay` and the goal for SU(2).

Notes: `Sceptic.md`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Ultra
open MeasureTheory Filter
open YangMills.Transfer YangMills.LocalBox

variable {g : GaugeGroup}

/-- `C'` describes the same lattices with the same couplings as `C`, in cells of `ℓ` units of `C`. Insertions do not matter. -/
structure Rescaled (C C' : WilsonFamily g) (ℓ : ℕ+) : Prop where
  haar : C'.haar = C.haar
  beta : ∀ N p, C'.beta N p = C.beta N p
  period : ∀ p, C'.period p * ℓ = C.period p
  denominator : ∀ N, C'.denominator N = ℓ * C.denominator N
  even : ∀ p, 2 ∣ (C'.period p : ℕ)

theorem Rescaled.side_eq {C C' : WilsonFamily g} {ℓ : ℕ+} (r : Rescaled C C' ℓ) (N p : ℕ) :
    C'.period p * C'.denominator N = C.period p * C.denominator N := by
  rw [r.denominator, ← mul_assoc, r.period]

theorem Rescaled.refl {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) : Rescaled C C 1 :=
  ⟨rfl, fun _ _ => rfl, fun _ => mul_one _, fun _ => (one_mul _).symm, even⟩

/-- A gap in the new unit is a gap in the old one, with the rate divided by `ℓ`. -/
theorem Rescaled.periodGap {C C' : WilsonFamily g} {ℓ : ℕ+} (r : Rescaled C C' ℓ) {m : ℝ} (h : PhysicalPeriodGap C' m) :
    PhysicalPeriodGap C (m / (ℓ : ℕ)) := by
  refine h.mono fun p hp => hp.mono fun N hN => ?_
  have e : m * C'.mesh N = m / (ℓ : ℕ) * C.mesh N := by
    show m * (((C'.denominator N : ℕ+) : ℕ) : ℝ)⁻¹ = m / (ℓ : ℕ) * (((C.denominator N : ℕ+) : ℕ) : ℝ)⁻¹
    rw [r.denominator, PNat.mul_coe, Nat.cast_mul, mul_inv]; ring
  rw [r.haar, r.beta, r.side_eq, e] at hN
  exact hN

/-- Cells of `ℓ` units, if twice `ℓ` divides every period. -/
def coarse (C : WilsonFamily g) (ℓ : ℕ+) (h : ∀ p, 2 * (ℓ : ℕ) ∣ (C.period p : ℕ)) : WilsonFamily g where
  period p := ⟨(C.period p : ℕ) / (ℓ : ℕ),
    Nat.div_pos (Nat.le_of_dvd (C.period p).pos (dvd_trans (Dvd.intro_left 2 rfl) (h p))) ℓ.pos⟩
  denominator N := ℓ * C.denominator N
  periodStrict := fun p q hpq =>
    Nat.div_lt_div_of_lt_of_dvd (dvd_trans (Dvd.intro_left 2 rfl) (h q)) (C.periodStrict hpq)
  denominatorStrict := fun M N hMN => by
    show ((ℓ * C.denominator M : ℕ+) : ℕ) < ((ℓ * C.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe, PNat.mul_coe]
    exact Nat.mul_lt_mul_of_pos_left (C.denominatorStrict hMN) ℓ.pos
  beta := C.beta
  haar := C.haar
  probability := C.probability
  invariantHaar := C.invariantHaar
  Token := PEmpty
  insertion _ _ v := v.elim

theorem rescaled_coarse (C : WilsonFamily g) (ℓ : ℕ+) (h : ∀ p, 2 * (ℓ : ℕ) ∣ (C.period p : ℕ)) :
    Rescaled C (coarse C ℓ h) ℓ where
  haar := rfl
  beta _ _ := rfl
  period p := PNat.eq (Nat.div_mul_cancel (dvd_trans (Dvd.intro_left 2 rfl) (h p)))
  denominator _ := rfl
  even p := Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact h p)

/-- **OPEN.** The averaged criterion for cells of some fixed size `ℓ`, in units of the family. `ℓ` comes before the period and the spacing. -/
def AnyUnit (C : WilsonFamily g) : Prop := ∃ (ℓ : ℕ+) (C' : WilsonFamily g), Rescaled C C' ℓ ∧ AveragedCondition C'

theorem anyUnit_of_averaged {C : WilsonFamily g} (even : ∀ p, 2 ∣ (C.period p : ℕ)) (h : AveragedCondition C) : AnyUnit C :=
  ⟨1, C, Rescaled.refl even, h⟩

/-- **`LocalDecay` from the criterion in any unit.** The criterion is **open**. -/
theorem localDecay_of_anyUnit {C : WilsonFamily g} (real : Upstream.Realizes C) (h : AnyUnit C) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨ℓ, C', r, R, δ, c₀, B, φ₀, M, θ, hδ, hc, hc1, hB, hφ, hM, hθ, small, h⟩ := h
  have hm := averagedRate_pos R hδ hc1 hθ
  have hℓ : (0 : ℝ) < (ℓ : ℕ) := by exact_mod_cast ℓ.pos
  exact ⟨_, div_pos hm hℓ, localDecay_of_periodGap real (div_pos hm hℓ)
    (r.periodGap (physicalPeriodGap_of_averaged r.even hδ hc hc1 hB hφ hM hθ small h))⟩

/-- **SU(2)**, from the published existence theorem (not verified here) and the **open** criterion in any unit. -/
theorem su2_massGapStrong_of_anyUnit (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C → AnyUnit C) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => localDecay_of_anyUnit hC.upstream (openBox B C hC)

end YangMills.Ultra

#print axioms YangMills.Ultra.rescaled_coarse
#print axioms YangMills.Ultra.localDecay_of_anyUnit
#print axioms YangMills.Ultra.su2_massGapStrong_of_anyUnit
