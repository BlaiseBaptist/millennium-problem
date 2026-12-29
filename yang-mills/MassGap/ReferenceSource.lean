import MassGap.ReferenceSU2
import MassGap.UVAlongSource

/-! # The comparison from the published construction, extended to two periods

The source controls one torus at a time. At a fixed period, the density at unit spacing converges as the
cutoff is removed, uniformly in the tuned coupling on compact sets, **once the vacuum constant is
removed**, and without a rate. `TorusLimits` states this. Two facts are missing, and they are the only
difference between the source and a comparison of `pairValue` between spacings:

* `CouplingMatch`: seen from a torus of fixed period, the bare couplings `beta N p` lead to unit-scale
  couplings that converge as `N → ∞`, uniformly in large `p`;
* `VacuumDifference`: at equal bare coupling, the vacuum constants of two fixed periods have a difference
  that converges. The constants themselves tend to `-∞`.

Paths are in `lean/` of the published repository at `c1bb5a55` (Apache-2.0). Statements only; nothing
copied, built or verified by us. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open Filter MeasureTheory Topology Set

/-! ## Double sequences that converge in `N`, uniformly in large `p` -/

/-- From some `M` on, `Q M p` is within `ε` of `Q N p` for all large `p` and then all large `N`. -/
def UniformCauchy (Q : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, |Q N p - Q M p| ≤ ε

/-- A property of `(N, p)` for all large `N`, with one threshold for all large `p`. -/
def EventuallyBoth (P : ℕ → ℕ → Prop) : Prop :=
  ∃ p₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∀ p, p₀ ≤ p → P N p

namespace EventuallyBoth
variable {P Q : ℕ → ℕ → Prop}

theorem and (h : EventuallyBoth P) (h' : EventuallyBoth Q) :
    EventuallyBoth fun N p => P N p ∧ Q N p := by
  obtain ⟨p₀, h⟩ := h
  obtain ⟨p₁, h'⟩ := h'
  refine ⟨max p₀ p₁, (h.and h').mono fun N hN p hp => ⟨hN.1 p ?_, hN.2 p ?_⟩⟩
  · exact (le_max_left _ _).trans hp
  · exact (le_max_right _ _).trans hp

theorem mono (h : EventuallyBoth P) (hPQ : ∀ N p, P N p → Q N p) : EventuallyBoth Q := by
  obtain ⟨p₀, h⟩ := h
  exact ⟨p₀, h.mono fun N hN p hp => hPQ N p (hN p hp)⟩

theorem mesh_first (h : EventuallyBoth P) : ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, P N p := by
  obtain ⟨p₀, h⟩ := h
  filter_upwards [eventually_ge_atTop p₀] with p hp
  exact h.mono fun N hN => hN p hp

theorem period_first (h : EventuallyBoth P) : ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, P M p := by
  obtain ⟨p₀, h⟩ := h
  exact h.mono fun N hN => (eventually_ge_atTop p₀).mono hN

end EventuallyBoth

namespace UniformCauchy
variable {Q Q' : ℕ → ℕ → ℝ}

theorem add (h : UniformCauchy Q) (h' : UniformCauchy Q') :
    UniformCauchy fun N p => Q N p + Q' N p := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with M h1 h2
  filter_upwards [h1, h2] with p h1 h2
  filter_upwards [h1, h2] with N h1 h2
  calc _ = |(Q N p - Q M p) + (Q' N p - Q' M p)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

theorem const_mul (h : UniformCauchy Q) (c : ℝ) : UniformCauchy fun N p => c * Q N p := by
  intro ε hε
  filter_upwards [h (ε / (|c| + 1)) (by positivity)] with M h
  filter_upwards [h] with p h
  filter_upwards [h] with N h
  rw [← mul_sub, abs_mul]
  calc |c| * |Q N p - Q M p| ≤ |c| * (ε / (|c| + 1)) := by gcongr
    _ ≤ (|c| + 1) * (ε / (|c| + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- A continuous function on a compact interval keeps the property. -/
theorem comp {f : ℝ → ℝ} {a b : ℝ} (h : UniformCauchy Q) (hf : ContinuousOn f (Icc a b))
    (mem : EventuallyBoth fun N p => Q N p ∈ Icc a b) : UniformCauchy fun N p => f (Q N p) := by
  intro ε hε
  have uc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff_le.1 uc ε hε
  filter_upwards [h δ hδ, mem.period_first] with M h1 h2
  filter_upwards [h1, h2, mem.mesh_first] with p h1 h2 h3
  filter_upwards [h1, h3] with N h1 h3
  exact H _ h3 _ h2 h1

/-- It passes to anything uniformly close. -/
theorem of_close (h : UniformCauchy Q)
    (close : ∀ ε : ℝ, 0 < ε → EventuallyBoth fun N p => |Q' N p - Q N p| ≤ ε) :
    UniformCauchy Q' := by
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  filter_upwards [h _ h3, (close _ h3).period_first] with M h1 h2
  filter_upwards [h1, h2, (close _ h3).mesh_first] with p h1 h2 h4
  filter_upwards [h1, h4] with N h1 h4
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]

end UniformCauchy

/-! ## The construction -/

namespace WilsonFamily
variable {g : GaugeGroup} (C : WilsonFamily g)

/-- The bound for the box of side `period q · denominator N` by two hypercubic tori of the
construction, of periods `q` and `q'`, at the bare coupling of period `p`. -/
def pairValue (q q' N p : ℕ) : ℝ :=
  (2 * ((C.period q : ℕ) : ℝ)) ^ 4 *
    (C.cellLogZ (C.beta N p) N q - C.cellLogZ (C.beta N p) N q')

/-- **Facts of the source, one torus at a time** (hypothesis on the constructed family; the public
theorem does not export them, and `TorusLimits.trivial` shows that they say nothing alone).

`bare b N q` is the bare coupling of the torus of period `q` whose coupling at unit spacing is
`bar + b`; `vac b N q` is its vacuum constant per unit cell; `lim b q` the limit of what remains.

* `center`: `reaches`, `YM/RG/History.lean:230`.
* `stripped`: `Winter.analytic` and `Winter.convergence`, `YM/FullVolume/Glide/Vac.lean`, and
  `activity_cauchy`, `YM/FullVolume/Finale/Program.lean:282` ("This does not include the scalar"), give
  convergence of the density without `vac`, uniformly in `b` on compact sets, at each fixed period.
  `strips`, `YM/FullVolume/Scalar.lean`, makes it a statement on `Z`. That the integral follows from the
  density is my step, not a statement of the source. **No rate** is given.
* `continuous`: the limit is analytic in `b` (`Winter.analytic`). -/
structure TorusLimits where
  radius : ℝ
  radius_pos : 0 < radius
  bare : ℝ → ℕ → ℕ → ℝ
  vac : ℝ → ℕ → ℕ → ℝ
  lim : ℝ → ℕ → ℝ
  center : ∀ N q, bare 0 N q = C.beta N q
  continuous : ∀ q, ContinuousOn (fun b => lim b q) (Icc (-radius) radius)
  stripped : ∀ q, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ b ∈ Icc (-radius) radius,
    |C.cellLogZ (bare b N q) N q - vac b N q - lim b q| ≤ ε

/-- The one-torus facts alone hold for every family. The two hypotheses below carry the weight. -/
def TorusLimits.trivial : C.TorusLimits where
  radius := 1
  radius_pos := one_pos
  bare _ N p := C.beta N p
  vac _ N q := C.cellLogZ (C.beta N q) N q
  lim _ _ := 0
  center _ _ := rfl
  continuous _ := continuousOn_const
  stripped q ε hε := by simp [hε.le]

variable {C}

/-- **Extension 1, not in the source.** On the torus of period `q`, the bare coupling `beta N p` is the
one tuned to `bar + b N p`, for all large `N` and `p`, and `b N p` converges in `N`, uniformly in large
`p`. The source has the steps of the coupling up to `hatBeta ^ (-0.08)` with a shift that does not depend
on the period (`modeFee`, `YM/MatchingLedger/Compass/Sail.lean:31`); these errors do not add up. -/
def TorusLimits.CouplingMatch (F : C.TorusLimits) (q : ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  (EventuallyBoth fun N p => b N p ∈ Icc (-F.radius) F.radius ∧ F.bare (b N p) N q = C.beta N p) ∧
    UniformCauchy b

/-- **Extension 2, not in the source.** At equal bare coupling the vacuum constants per unit cell of
the periods `q` and `q'` differ by an amount that converges in `N`, uniformly in large `p`. The source
excludes the constant from its ultraviolet claims (`YM/UVExtension/Upland/Plinth.lean:28`). Expected,
since the difference comes only from terms that wind around a torus. -/
def TorusLimits.VacuumDifference (F : C.TorusLimits) (q q' : ℕ) (b b' : ℕ → ℕ → ℝ) : Prop :=
  UniformCauchy fun N p => F.vac (b N p) N q - F.vac (b' N p) N q'

/-- **The comparison between spacings**, from the source facts and the two extensions. -/
theorem TorusLimits.pairValue_cauchy (F : C.TorusLimits) {q q' : ℕ} {b b' : ℕ → ℕ → ℝ}
    (h : F.CouplingMatch q b) (h' : F.CouplingMatch q' b') (v : F.VacuumDifference q q' b b') :
    UniformCauchy (C.pairValue q q') := by
  have l := h.2.comp (F.continuous q) (h.1.mono fun _ _ x => x.1)
  have l' := h'.2.comp (F.continuous q') (h'.1.mono fun _ _ x => x.1)
  refine UniformCauchy.const_mul ?_ ((2 * ((C.period q : ℕ) : ℝ)) ^ 4)
  refine ((v.add l).add (l'.const_mul (-1))).of_close fun ε hε => ?_
  have s : EventuallyBoth fun N _ => (∀ x ∈ Icc (-F.radius) F.radius,
      |C.cellLogZ (F.bare x N q) N q - F.vac x N q - F.lim x q| ≤ ε / 2) ∧
      ∀ x ∈ Icc (-F.radius) F.radius,
        |C.cellLogZ (F.bare x N q') N q' - F.vac x N q' - F.lim x q'| ≤ ε / 2 :=
    ⟨0, ((F.stripped q _ (half_pos hε)).and (F.stripped q' _ (half_pos hε))).mono fun _ x _ _ => x⟩
  refine ((h.1.and h'.1).and s).mono fun N p ⟨⟨⟨m, e⟩, m', e'⟩, s, s'⟩ => ?_
  have a := s _ m
  have a' := s' _ m'
  rw [e] at a
  rw [e'] at a'
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, a'.1, a'.2]

/-- **One passing spacing is enough.** `q'` is any period at least twice `q`. The source has no rate, so
the spacing from which a passing box counts is not known; `box` therefore asks for passing boxes at
arbitrarily fine spacings `M`. A rate would turn it into one `M`. `h`, `h'`, `v` and `box` are **open**. -/
theorem seedAlong_of_source (reg : WilsonRegularity C) (F : C.TorusLimits) {q q' : ℕ}
    (hq : 2 * (C.period q : ℕ) ≤ C.period q') {b b' : ℕ → ℕ → ℝ}
    (h : F.CouplingMatch q b) (h' : F.CouplingMatch q' b') (v : F.VacuumDifference q q' b b')
    (box : ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    C.SeedAlongCouplings := by
  haveI := C.probability
  haveI := C.invariantHaar
  obtain ⟨M, hM, hc⟩ := (box.and_eventually
    (F.pairValue_cauchy h h' v 0.001 (by norm_num))).exists
  refine ⟨(C.period q : ℕ), (hM.and hc).mono fun p hp => Eventually.frequently ?_⟩
  filter_upwards [hp.2, reg.tendsto_beta 0,
    C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256] with N hN hβ hd
  have hn : 256 ≤ ((C.period q * C.denominator N : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]; exact hd.trans (Nat.le_mul_of_pos_left _ (C.period q).pos)
  refine ⟨C.period q * C.denominator N, hn, ?_, by rw [PNat.mul_coe, Nat.cast_mul]⟩
  have hd0 : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  have hq0 : (0 : ℝ) < (C.period q : ℕ) := by exact_mod_cast (C.period q).pos
  have hq0' : (0 : ℝ) < (C.period q' : ℕ) := by exact_mod_cast (C.period q').pos
  have key : defectAt g C.haar (C.beta N p) (C.period q * C.denominator N) ≤ C.pairValue q q' N p := by
    refine (defectAt_le_cube g C.haar (hβ p) (m := C.period q' * C.denominator N) (by omega)
      (by rw [PNat.mul_coe, PNat.mul_coe, ← mul_assoc]; exact Nat.mul_le_mul_right _ hq)).trans_eq ?_
    unfold pairValue cellLogZ
    rw [PNat.mul_coe, PNat.mul_coe]
    push_cast
    field_simp
  have a := (abs_le.1 hN).2
  have a' := hp.1
  show defectAt g C.haar (C.beta N p) (C.period q * C.denominator N) ≤ 0.058
  norm_num at a a' key ⊢
  linarith

/-- The SU(2) goal in these terms. Open: `h`, `h'`, `v`, `box`. Not verified by us: `published`, `F`. -/
theorem _root_.YangMills.su2_massGap_of_source {C : WilsonFamily Sanity.SU2}
    (published : Upstream.Realizes C) (F : C.TorusLimits) {q q' : ℕ}
    (hq : 2 * (C.period q : ℕ) ≤ C.period q') {b b' : ℕ → ℕ → ℝ}
    (h : F.CouplingMatch q b) (h' : F.CouplingMatch q' b') (v : F.VacuumDifference q q' b b')
    (box : ∃ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop, C.pairValue q q' M p ≤ 0.057) :
    YangMillsMassGapFor Sanity.SU2 :=
  su2_massGap_of_family published (seedAlong_of_source published.construction.1 F hq h h' v box)

end WilsonFamily
end YangMills

#print axioms YangMills.WilsonFamily.TorusLimits.pairValue_cauchy
#print axioms YangMills.WilsonFamily.seedAlong_of_source
#print axioms YangMills.su2_massGap_of_source
