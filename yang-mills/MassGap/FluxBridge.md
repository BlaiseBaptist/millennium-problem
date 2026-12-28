# The proof of `ClassBridge`

Final: `FluxBridgeCochain.lean`, `FluxBridgeTame.lean`, `FluxBridgeGood.lean`, `FluxBridgeSlice.lean`, `FluxBridgeLift.lean`, `FluxBridgeTrace.lean`, `FluxBridgeStep.lean`, `FluxBridgeSigned.lean`. I will not change them again.

**The mass gap is not proved.** Labels: [Lean] checked, [paper] argued here, not formalized.

## A. The strip rule: what this part delivers

[Lean] for ℤ/2: file `FluxBridgeStep.lean`, namespace `YangMills.FluxBridge`, no `sorry`, standard axioms.

`m : Fin 3 → ℕ` are the sides of a slice, `Pt m = ∀ i, ZMod (m i)`. For a time axis `a` of the box, `m = Sd (fun i => (L i).val) a`, that is `m k = L (a.succAbove k)`. `ins a s y` is the site with time `s` and place `y`.

```lean
abbrev Sc g m := Pt m × Fin 3 → g.image      -- a slice
abbrev Tc g m := Pt m → g.image              -- the time links of a step
def slc (a : Axis) (U : BoxConfiguration g L) (s : ZMod (L a).val) : Sc g _ := fun e => U (ins a s e.1, a.succAbove e.2)
def lnk (a : Axis) (U : BoxConfiguration g L) (s : ZMod (L a).val) : Tc g _ := fun y => U (ins a s y, a)

def smag (κ : DoubleCover g) (ρ : ℕ) (A : Sc g m) : Fin 3 → ZMod 2                              -- index i: the plane without i
def sele (κ : DoubleCover g) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → ZMod 2 -- index k: the plane (a, k)

theorem sele_refl : sele κ ρ ρ' B (fun y => (W y)⁻¹) A = sele κ ρ ρ' A W B        -- for ALL A W B; for general coefficients `= - sele κ ρ ρ' A W B`
theorem measurableSet_smag (v) : MeasurableSet {A | smag κ ρ A = v}
theorem measurableSet_sele (v) : MeasurableSet {x : Sc g m × Tc g m × Sc g m | sele κ ρ ρ' x.1 x.2.1 x.2.2 = v}
theorem measurableSet_classSet (r φ) : MeasurableSet (classSet κ r φ)

def cut (κ : DoubleCover g) : ℝ                   -- the size of a large plaquette
theorem cut_pos : 0 < cut κ

theorem class_of_good (κ : DoubleCover g) (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ)
  (n1 : ∀ i, 2*ρ₁+2 < (L i).val) (n3 : ∀ i, 2*ρ₃+2 < (L i).val) (nr : ∀ i, 2*r+2 < (L i).val) (n5 : ∀ i, 2*ρ₅+2 < (L i).val)
  (U : BoxConfiguration g L) (G : Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U) :
    (∃ φ, U ∈ classSet κ r φ) ∧
    ∀ a : Axis, U ∈ SameMag κ ρ₂ a L ∧
      ∀ φ, U ∈ classSet κ r φ ↔ (∀ i, smag κ ρ₂ (slc a U 0) i = flx φ (up a (univ.erase i))) ∧
        ∀ k, ∑ s, sele κ ρ₂ (ρ₃+1+ρ₂) (slc a U s) (lnk a U s) (slc a U (s+1)) k = flx φ {a, a.succAbove k}
```

`flx φ {i, j} = φ (i, j)` for `i < j` (`flx_pair`). The rule works for any lift. I use one Borel section of the cover for all slices and links, so nothing has to be chosen per slice. `sele` is set to zero if the two directions of time give different values. So `sele_refl` is exact, and on `Good` this case does not occur.

**The set `G`.** All slices across the axis `a` have the same magnetic flux:

```lean
def SameMag (κ : DoubleCover g) (ρ : ℕ) (a : Axis) (L : Axis → ℕ+) : Set (BoxConfiguration g L) := {U | ∀ s s', smag κ ρ (slc a U s) = smag κ ρ (slc a U s')}
theorem measurableSet_sameMag : MeasurableSet (SameMag κ ρ a L)
theorem good_subset_sameMag : {U | Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U} ⊆ SameMag κ ρ₂ a L      -- same bounds on the sides as in `class_of_good`
theorem measurable_slc : Measurable fun U => slc a U s
theorem measurable_lnk : Measurable fun U => lnk a U s
```

For `PowerRare` take `a = timeAxis` and the cube.

**General coefficients** [Lean]. File `FluxBridgeSigned.lean`, namespace `YangMills.BridgeSigned`, for `κ : YangMills.FluxCover g`, `CoverSeed.classSet` and values in `κ.Z`. No `sorry`, standard axioms, no hypothesis left open.
It rests on `FluxRareMoreCochain.lean`, `FluxRareMoreSlice.lean` and `FluxRareMoreCover.lean` (`FluxRare.Lift.mem_class_iff`) by the other agent. `Sc`, `Tc`, `slc`, `lnk`, `Good` are those above.

```lean
def smag (κ) (ρ : ℕ) (A : Sc g m) : Fin 3 → κ.Z
def sele (κ) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → κ.Z
theorem sele_refl : sele κ ρ ρ' B (fun y => (W y)⁻¹) A = - sele κ ρ ρ' A W B      -- for ALL A W B
theorem measurableSet_smag, measurableSet_sele, measurableSet_classSet, measurableSet_sameMag      -- as above
def cut (κ) : ℝ      theorem cut_pos : 0 < cut κ
theorem class_of_good   -- as above, with  ∑ s, sele κ ρ₂ (ρ₃+1+ρ₂) (slc a U s) (lnk a U s) (slc a U (s+1)) k = ts a {k} • flx φ {a, a.succAbove k}
theorem good_subset_sameMag : {U | Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U} ⊆ SameMag κ ρ₂ a L
theorem ts_one : (a < a.succAbove k → ts a {k} = 1) ∧ (a.succAbove k < a → ts a {k} = -1)
```

`flx` is `FluxRare.Lift.flx`, `ts` is `FluxRare.Signed.ts`. For `a = timeAxis` every other axis comes before `a`, so every sign is `-1`.
The covers `DoubleCover` (ℤ/2) and `FluxCover` have different types, so the two files do not replace each other.

**Operator lemmas that exist already** [Lean], `FluxBridgeTrace.lean`, namespace `YangMills.FluxBridge`, on `RTorus n S`, real observables `f : SConfigG G S × TConfigG G S × SConfigG G S → ℝ` with `|f| ≤ 1`:

- `stepK β f (a, b) = ∫ W, f (a, W, b) * rho β a W b`, with `measurable_stepK`, `abs_stepK`;
- `stepK_symm`: symmetric if `f (b, W⁻¹, a) = f (a, W, b)`;
- `hasSum_ring`: the integral of `∏ t, f (slice t, links t, slice (t+1))` against `boltz β` is `∑ μ i ^ j`, for an eigenbasis of the power `m` with `m * j = n`;
- `exists_ring_family`: `μ i ≥ 0` for `n = 2 * j`.

They are real and symmetric, so they serve ℤ/2. For general coefficients the characters are complex and the operator is Hermitian; this case is not covered. Not done by me: the passage from `BoxConfiguration` to `RTorus` for each axis, the block clause,
the sum over characters. These belong to `BridgeOperator*.lean`.

## 0. What I need from `FluxRare*.lean` (interface, please keep to it)

[Lean] `good_rare` is proved in `FluxRare.lean` and `twisted_of_abs` in `FluxRareDivide.lean`, both by the other agent.

`Tame ℓ ρ S`, `Nb r S`, `Nr r x y` are in `FluxBridgeTame.lean`, for sites `Pt n` with `n : Axis → ℕ`. Here `n i = (L i).val` and `L i = Nat.toPNat' (2 * s i)`, as in `famZ`.
`BoxSite L` is the same type as `Pt n`.

**The set.** Sites of large plaquettes, `LocalBox.act` is the term of `boxEnergy`:

```lean
def Big (t : ℝ) (U : BoxConfiguration g L) : Set (BoxSite L) := {x | ∃ p : Directions, t ≤ LocalBox.act (boxPlaquette U x p.val.1 p.val.2)}
```

**The good configurations.** Five numbers `ρ₁ ρ₂ ρ₃ r ρ₅`, the same for all `U`. `r` is fixed: it is `lineLength C N = (log₂ D)²`.

```lean
structure Good (t : ℝ) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (U : BoxConfiguration g L) : Prop where
  one : Tame 1 ρ₁ (Nb 1 (Big t U))
  two : Tame 2 ρ₂ (Nb (ρ₁ + 2) (Big t U))
  three : Tame 2 ρ₃ (Nb (ρ₂ + 2) (Big t U))
  four : Tame 1 r (Nb (ρ₂ + ρ₃ + 3) (Big t U))
  five : Tame 1 ρ₅ (Nb (r + ρ₂ + ρ₃ + 4) (Big t U))
```

By `Tame.nb` (`Tame (2 r + ℓ) ρ S → Tame ℓ (ρ + 2 r) (Nb r S)`) each clause follows from a clause `Tame ℓ ρ (Big t U)`. A choice that works [paper]: let `M = √√λ` with `λ = log₂ D`, and take each `ρ` to be
about `M` times the step it must beat. Then `ρ₁ ~ M`, `ρ₂ ~ M²`, `ρ₃ ~ M³`, the fourth clause needs `~ M⁴ ≤ λ` against `r = λ²`, and `ρ₅ ~ M λ²`. Every ratio tends to infinity, so every clause fails with a weight below each
power of `1/D`. All lengths are powers of `log D`, so they are below the sides.

**The statement.** All definitions are in `FluxBridgeGood.lean`, namespace `YangMills.FluxBridge`; import that file, do not define them again. `reg : WilsonRegularity C` is available; the period may be taken even.

```lean
theorem good_rare {C : WilsonFamily g} (reg : WilsonRegularity C) {t : ℝ} (ht : 0 < t) (p : ℕ) :
  ∃ ρ₁ ρ₂ ρ₃ ρ₅ : ℕ → ℕ, ∀ (K : ℕ) (η : ℝ), 0 < η → ∀ᶠ N in atTop, ∀ s : Axis → ℕ,
    (∀ i, (C.denominator N : ℕ) ≤ s i ∧ s i ≤ (C.period p : ℕ) / 2 * C.denominator N) →
    (∀ i, 2 * ρ₁ N + 2 < 2 * s i ∧ 2 * ρ₃ N + 2 < 2 * s i ∧ 2 * lineLength C N + 2 < 2 * s i ∧ 2 * ρ₅ N + 2 < 2 * s i) ∧
    badW C.haar (C.beta N p) t (ρ₁ N) (ρ₂ N) (ρ₃ N) (lineLength C N) (ρ₅ N) (fun i => Nat.toPNat' (2 * s i)) * ((C.denominator N : ℕ) : ℝ) ^ K ≤
      η * partitionFunction g C.haar (C.beta N p) (fun i => Nat.toPNat' (2 * s i))
```

with the weight of the other configurations

```lean
def badW (haar) (β t : ℝ) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (L : Axis → ℕ+) : ℝ :=
  ∫ U : BoxConfiguration g L, {U | ¬ Good t ρ₁ ρ₂ ρ₃ r ρ₅ U}.indicator (fun U => Real.exp (-β * boxEnergy U)) U ∂(Measure.pi fun _ => haar)
```

**The order of quantifiers matters**: `ρ` must not depend on `K`. The blocks `A m` are built from `ρ₂`, and I use all `K` for `PowerRare` (section on `G` below) and `K = 2` for `ε`.

**The division.** `Z φ s` are the class weights, `W s` is `badW`, `T s` the full partition function.

```lean
theorem twisted_of_abs {Z : (Directions → ZMod 2) → (Axis → ℕ) → ℝ} {W T : (Axis → ℕ) → ℝ} {lo hi : ℕ} {δ : ℝ} (hlo : 2 ≤ lo)
  (nonneg : ∀ φ s, 0 ≤ Z φ s) (W0 : ∀ s, 0 ≤ W s) (T0 : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → 0 < T s)
  (cover : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → T s ≤ ∑ φ, Z φ s + W s) (rare : ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ δ * T s) (δ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2000)
  (symm : ∀ (τ : Equiv.Perm Axis) s, Z 0 (s ∘ τ) = Z 0 s)
  (spec : ∀ a φ s, (∀ p, Through a p → φ p = 0) → (∀ i, lo ≤ s i ∧ s i ≤ hi) →
    ∃ (ι : Type) (μ : ι → ℝ) (χ : (Directions → ZMod 2) → ι → ℝ), (∀ i, 0 ≤ μ i) ∧ (∀ t, 2 ≤ t → Summable fun i => μ i ^ t) ∧
      (∀ i, χ 0 i = 1) ∧ (∀ k i, χ k i = 1 ∨ χ k i = -1) ∧ ∀ k, (∀ p, ¬ Through a p → k p = 0) → ∀ t, lo ≤ t → t ≤ hi →
        |8 * Z (φ + k) (Function.update s a t) - ∑' i, χ k i * μ i ^ t| ≤ 8 * W (Function.update s a t))
  {e : ℝ} (e0 : 0 < e) :
  Twisted Z (128 * δ + e) lo hi ∧ ∀ s, (∀ i, lo ≤ s i ∧ s i ≤ hi) → W s ≤ 128 * δ * Z 0 s
```

`Twisted.spec` asks for a top state with `0 < μ j0`, and all `μ` could be `0`. Add one state with a tiny positive eigenvalue; its weight is paid by `e`.

**The set `G`.** `mass` is the probability that all slices lie in one block. So I take for `G` the configurations with the same `mag` in all slices. Good configurations have this property by `exists_flux`, and `PowerRare` follows from
`good_rare` on the cube.

## 1. The state of my half

[Lean], no `sorry`, standard axioms:

- `FluxBridgeCochain.lean`: cochains mod 2 on tori with unequal sides;
- `FluxBridgeTame.lean`: `exists_fill`, `exists_drop`, `period_two`;
- `FluxBridgeSlice.lean`: `exists_flux`. The strip flux `ele` is additive and `mag` is the same in all slices, also if lines cross slices. This closes weak point (2);
- `FluxBridgeLift.lean`: `mem_class_iff`, the class of a good configuration from any lift and any time axis;
- `FluxBridgeTrace.lean`: see section A.

- `FluxBridgeStep.lean`: see section A.
- `FluxBridgeSigned.lean`: see section A.

My half is finished. The operator part and the assembly are in `BridgeOperator*.lean`: `ClassBridge` is proved there for every finite central cover.
