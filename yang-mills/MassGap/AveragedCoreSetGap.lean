import MassGap.Averaged
import MassGap.AveragedCoreSet

/-! # The criterion for calm configurations only

**The mass gap is not proved.** `CoreCondition C` is **open**. It is the graded criterion for calm boundary conditions (`calmSet`,
`AveragedCoreSet.lean`). No probability and no mean of the roughness appears in it.

* `averagedOn_of_bounded`: the mean of the roughness need not be assumed. Cut the roughness off at its largest value on `G`. Healing on `G`
  then bounds the mean, if that value times the probability of `Gᶜ` is bounded;
* `averaged_of_core`, `localDecay_of_core_set`, `su2_massGapStrong_of_core`: the conclusion;
* `core_mono`, `core_of_fluxCore`: a criterion on a larger set, for instance a flux core, implies this one. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset

section Cut
variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [DecidableEq ι] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ} {h : Q → (T → X) → ℝ}
  {Λ Λ' J : ι → Finset Q} {touch : Q → Finset ι} {reach : Q → Q → Prop} {G : Set (T → X)}

theorem Rough.cut {f : (T → X) → ℝ} (r : Rough f) {H : ℝ} (hH : 0 ≤ H) : Rough fun U => min (f U) H :=
  ⟨r.meas.min measurable_const, fun U => le_min (r.nonneg U) hH, H, fun _ => min_le_right _ _⟩

theorem ContractsOn.cut {δ φ₀ H : ℝ} (hH : ∀ y, ∀ U ∈ G, h y U ≤ H) (c : ContractsOn μ cell w.toFun G Λ Λ' J h δ φ₀) :
    ContractsOn μ cell w.toFun G Λ Λ' J (fun y U => min (h y U) H) δ φ₀ := by
  obtain ⟨k, φ, k0, φ0, k1, k2⟩ := c
  refine ⟨k, φ, k0, φ0, fun i U V hU hV wU wV hd => ?_, k2⟩
  simp only [min_eq_left (hH _ U hU), min_eq_left (hH _ V hV)]
  exact k1 i U V hU hV wU wV hd

theorem heatR_mono [MeasurableSingletonClass X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U) (i : ι)
    {f f' : (T → X) → ℝ} (r : Rough f) (r' : Rough f') (h : ∀ U, f U ≤ f' U) {U : T → X} (hU : 0 < w.toFun U) :
    heatR μ cell w.toFun (Λ i) f U ≤ heatR μ cell w.toFun (Λ i) f' U := by
  obtain ⟨γ, c⟩ : ∃ γ, Coupling μ cell w.toFun (Λ i) U U γ := (s i).coupling_indep hU hU w.meas (hZ i U hU) (hZ i U hU)
  rw [← c.integral_left r, ← c.integral_left r']
  exact integral_mono (c.integrable_left r) (c.integrable_left r') fun q => h q.1

theorem HealsOn.cut [MeasurableSingletonClass X] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hZ : ∀ i U, 0 < w.toFun U → 0 < (s i).Z μ U)
    (rough : ∀ y, Rough (h y)) {B c₀ H : ℝ} (hH0 : 0 ≤ H) (hH : ∀ y, ∀ U ∈ G, h y U ≤ H)
    (c : HealsOn μ cell w.toFun G Λ touch reach h B c₀) :
    HealsOn μ cell w.toFun G Λ touch reach (fun y U => min (h y U) H) B c₀ := by
  obtain ⟨c, c0, c1, c2, c3⟩ := c
  refine ⟨c, c0, c1, c2, fun y U hU wU => ?_⟩
  simp only [min_eq_left (hH _ U hU)]
  exact (sum_le_sum fun i _ => heatR_mono s hZ i ((rough y).cut hH0) (rough y) (fun W => min_le_left _ _) wU).trans (c3 y U hU wU)

/-- **Healing on `G` bounds the mean** of a roughness that is at most `H`, up to `H` times the probability of `Gᶜ`. -/
theorem HealsOn.mean_le [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (hsub : ∀ i, Λ i ⊆ Λ' i) (hG : MeasurableSet G)
    (rough : ∀ y, Rough (h y)) {B c₀ H q : ℝ} (hc1 : c₀ < 1) (hB : 0 ≤ B) (hH0 : 0 ≤ H) (hH : ∀ y U, h y U ≤ H)
    (ht : ∀ y, (touch y).Nonempty) (hq : w.meanR (Gᶜ.indicator fun _ => 1) ≤ q)
    (c : HealsOn μ cell w.toFun G Λ touch reach h B c₀) (y : Q) : w.meanR (h y) ≤ (B + H * q) / (1 - c₀) := by
  classical
  obtain ⟨c, c0, -, c2, c3⟩ := c
  obtain ⟨m, -, hm⟩ := exists_max_image univ (fun y => w.meanR (h y)) ⟨y, mem_univ y⟩
  have M0 : 0 ≤ w.meanR (h m) := by
    rw [w.meanR_eq]
    exact div_nonneg (integral_nonneg fun U => mul_nonneg ((rough m).nonneg U) (w.nonneg U)) w.pos.le
  have hn : (0 : ℝ) < #(touch m) := by exact_mod_cast card_pos.2 (ht m)
  have i1 : Rough (Gᶜ.indicator fun _ : T → X => (1 : ℝ)) := ⟨measurable_const.indicator hG.compl,
    Set.indicator_nonneg fun _ _ => zero_le_one, 1, Set.indicator_le_self' fun _ _ => zero_le_one⟩
  have rs : Rough fun U => ∑ j, c m j * h j U := by
    refine ⟨Finset.measurable_sum _ fun j _ => (rough j).meas.const_mul _, fun U => sum_nonneg fun j _ => mul_nonneg (c0 m j) ((rough j).nonneg U),
      ∑ j, c m j * H, fun U => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hH j U) (c0 m j)⟩
  have rB : Rough fun _ : T → X => B := ⟨measurable_const, fun _ => hB, B, fun _ => le_rfl⟩
  have r1 : Rough fun U => 1 * (∑ j, c m j * h j U) + B := by
    obtain ⟨K, hK⟩ := rs.bdd
    exact ⟨(rs.meas.const_mul 1).add measurable_const, fun U => by have := rs.nonneg U; positivity, K + B, fun U => by
      have := hK U; linarith⟩
  have r2 : Rough fun U => H * Gᶜ.indicator (fun _ => (1 : ℝ)) U + (1 * (∑ j, c m j * h j U) + B) := by
    obtain ⟨K, hK⟩ := r1.bdd
    obtain ⟨K', hK'⟩ := i1.bdd
    exact ⟨(i1.meas.const_mul H).add r1.meas, fun U => add_nonneg (mul_nonneg hH0 (i1.nonneg U)) (r1.nonneg U), H * K' + K, fun U =>
      add_le_add (mul_le_mul_of_nonneg_left (hK' U) hH0) (hK U)⟩
  have z : Rough fun _ : T → X => (0 : ℝ) := ⟨measurable_const, fun _ => le_rfl, 0, fun _ => le_rfl⟩
  have z0 : w.meanR (fun _ => 0) = 0 := by simp [Weight.meanR, w.mean_const 0]
  have r3 : Rough fun U => #(touch m) * (H * Gᶜ.indicator (fun _ => (1 : ℝ)) U + (1 * (∑ j, c m j * h j U) + B)) + 0 := by
    obtain ⟨K, hK⟩ := r2.bdd
    exact ⟨(r2.meas.const_mul _).add measurable_const, fun U => by have := r2.nonneg U; positivity, #(touch m) * K + 0, fun U =>
      add_le_add (mul_le_mul_of_nonneg_left (hK U) hn.le) le_rfl⟩
  have l : Rough fun U => ∑ i ∈ touch m, bathR s i (h m) U := by
    choose K hK using fun i => (bathR_rough s i (rough m)).bdd
    exact ⟨Finset.measurable_sum _ fun i _ => (bathR_rough s i (rough m)).meas, fun U => sum_nonneg fun i _ => (bathR_rough s i (rough m)).nonneg U,
      ∑ i ∈ touch m, K i, fun U => sum_le_sum fun i _ => hK i U⟩
  obtain ⟨K1, hK1⟩ := l.abs_le
  obtain ⟨K2, hK2⟩ := r3.abs_le
  have key := w.meanR_mono (w.intR l.meas hK1) (w.intR r3.meas hK2) fun U hU => ?_
  · have e : ∀ i, w.meanR (bathR s i (h m)) = w.meanR (h m) := fun i => (meanR_bath s hsub i (rough m)).2
    have mB : w.meanR (fun _ => B) = B := by simp [Weight.meanR, w.mean_const]
    have ms : w.meanR (fun U => ∑ j, c m j * h j U) = ∑ j, c m j * w.meanR (h j) := by
      rw [w.meanR_sum univ (f := fun j U => c m j * h j U) fun j => ⟨(rough j).meas.const_mul _, fun U => mul_nonneg (c0 m j) ((rough j).nonneg U),
        c m j * H, fun U => mul_le_mul_of_nonneg_left (hH j U) (c0 m j)⟩]
      refine sum_congr rfl fun j _ => ?_
      have := w.meanR_lin (rough j) z (c m j)
      simpa [z0] using this
    rw [w.meanR_sum _ fun i => bathR_rough s i (rough m), sum_congr rfl fun i _ => e i, sum_const, nsmul_eq_mul, w.meanR_lin r2 z, z0,
      w.meanR_lin i1 r1, w.meanR_lin rs rB, mB, ms, add_zero] at key
    have k1 := le_of_mul_le_mul_left key hn
    have k2 : ∑ j, c m j * w.meanR (h j) ≤ c₀ * w.meanR (h m) := by
      refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j (mem_univ j)) (c0 m j)).trans ?_
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (c2 m) M0
    have k3 := mul_le_mul_of_nonneg_left hq hH0
    refine (hm y (mem_univ y)).trans ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  · have hb : ∀ i, bathR s i (h m) U = heatR μ cell w.toFun (Λ i) (h m) U := fun i => by
      unfold heatR bathR; rw [(s i).heat_eq _ hU]
    by_cases g : U ∈ G
    · have : U ∉ Gᶜ := fun h => h g
      simp only [Set.indicator_of_notMem this, hb]
      refine (c3 m U g hU).trans (le_of_eq (by ring))
    · simp only [Set.indicator_of_mem (show U ∈ Gᶜ from g)]
      have b1 : ∀ i, bathR s i (h m) U ≤ H := fun i => (Complex.re_le_norm _).trans ((s i).bath_le (fun V => by
        rw [Complex.norm_real, Real.norm_of_nonneg ((rough m).nonneg V)]; exact hH m V) U)
      refine (sum_le_sum fun i _ => b1 i).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have := r1.nonneg U
      have := mul_le_mul_of_nonneg_left (show H ≤ H * 1 + (1 * (∑ j, c m j * h j U) + B) by linarith) hn.le
      linarith

end Cut
end YangMills.LocalBox

namespace YangMills.Ultra
open MeasureTheory Filter Finset
open YangMills.Transfer YangMills.LocalBox YangMills.FluxReach
open scoped Topology

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

/-- The hypotheses on one torus without probabilities: `h` is at most `H` on `G`, and boxes contract and heal for boundary conditions in
`G`. -/
def BoxesOn (C : WilsonFamily g) (N p R : ℕ) (δ c₀ B φ₀ H : ℝ) (G : Set (Configuration g (side C N p))) : Prop :=
  ∃ h : Site (C.period p) → Configuration g (side C N p) → ℝ,
    (∀ y, Rough (h y)) ∧ ReadsNear (linkCell (C.period p) (C.denominator N)) h ∧ (∀ y, ∀ U ∈ G, h y U ≤ H) ∧
    ContractsOn C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density G
      (fun i : Site (C.period p) => ball i R) (fun i => thick (ball i R)) (fun i => ball i (R + 2)) h δ φ₀ ∧
    HealsOn C.haar (linkCell (C.period p) (C.denominator N)) (wholeSector C N p).density G
      (fun i : Site (C.period p) => ball i R) (touching R) (Reaches R) h B c₀

/-- **The mean of the roughness need not be assumed.** -/
theorem averagedOn_of_bounded {R : ℕ} {δ c₀ B φ₀ H q : ℝ} {G : Set (Configuration g (side C N p))} (hG : MeasurableSet G)
    (hR : 2 * R + 4 ≤ (C.period p : ℕ)) (hc1 : c₀ < 1) (hB : 0 ≤ B) (hH : 0 ≤ H) (hHq : H * q ≤ 1)
    (hq : (wilsonLaw g (side C N p) (C.beta N p) C.haar).real Gᶜ ≤ q) (b : BoxesOn C N p R δ c₀ B φ₀ H G) :
    AveragedOn C N p R δ c₀ B φ₀ ((B + 1) / (1 - c₀)) q := by
  classical
  haveI := C.probability
  haveI := measurableEq_image g
  obtain ⟨h, rough, near, bd, h1, h2⟩ := b
  let S := wholeSector C N p
  have pos : ∀ i U, 0 < S.weight.toFun U → 0 < (S.splits i hR).Z C.haar U := fun i U hU =>
    (S.splits i hR).Z_pos (boxesPositive_whole C N p () R i U hU)
  have h2' := HealsOn.cut (w := S.weight) (fun i => S.splits i hR) pos rough hH bd h2
  have ne : ∀ y : Site (C.period p), (touching R y).Nonempty := fun y => ⟨y, mem_ball.2 fun a => by simp [cdist]⟩
  have hq' : S.weight.meanR (Gᶜ.indicator fun _ => 1) ≤ q := by
    rw [meanR_whole]; exact (integral_indicator_one hG.compl).trans_le hq
  refine ⟨fun y U => min (h y U) H, G, fun y => (rough y).cut hH, fun y U V e => by dsimp only; rw [near y U V e], hG, fun y => ?_, hq,
    ContractsOn.cut (w := S.weight) bd h1, h2'⟩
  rw [← meanR_whole]
  refine (HealsOn.mean_le (w := S.weight) (fun i => S.splits i hR) (fun i => subset_thick _) hG (fun y => (rough y).cut hH) hc1 hB hH
    (fun _ _ => min_le_right _ _) ne hq' h2' y).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- The box criterion for boundary conditions in sets `G a N p`. The roughness is at most `D ^ a` on the set, for some power `a`. -/
def CoreClause (C : WilsonFamily g) (G : ℕ → ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∃ (R a : ℕ) (δ c₀ B φ₀ : ℝ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, BoxesOn C N p R δ c₀ B φ₀ (((C.denominator N : ℕ) : ℝ) ^ a) (G a N p)

/-- **OPEN for every group at weak coupling.** Boxes contract and heal for calm boundary conditions. -/
def CoreCondition (C : WilsonFamily g) : Prop := CoreClause C fun a => calmSet (noise C) (a + 6) C

/-- **The criterion for calm configurations gives the averaged criterion.** -/
theorem averaged_of_core (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) (h : CoreCondition C) : AveragedCondition C := by
  obtain ⟨R, a, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  have u : 0 < 1 - c₀ := by linarith
  refine averaged_of_vanishing (M := (B + 1) / (1 - c₀)) hδ hc hc1 hB hφ (by positivity) small ?_
  filter_upwards [h, C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * R + 4)] with p hp hR q hq
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := hR
  have dl := tendsto_denominator C
  set A : ℝ := 6 * ((C.period p : ℕ) : ℝ) ^ 5 with hA
  have A0 : 0 ≤ A := by positivity
  refine (hp.and_eventually ((calmSet_compl_le reg even (a + 6) p).and ((dl.eventually_ge_atTop 1).and
    ((dl.eventually_ge_atTop A).and (dl.eventually_ge_atTop (A / q)))))).mono fun N ⟨b, rare, d1, d2, d3⟩ => ?_
  set D : ℝ := ((C.denominator N : ℕ) : ℝ) with hD
  have D0 : 0 < D := by linarith
  have e : A * D ^ 5 / D ^ (a + 6) = A / D / D ^ a := by rw [show a + 6 = 5 + 1 + a by ring, pow_add, pow_add]; field_simp
  rw [e] at rare
  have p1 : 1 ≤ D ^ a := one_le_pow₀ d1
  have q1 : A / D / D ^ a ≤ q := (div_le_self (by positivity) p1).trans (by rw [div_le_iff₀ D0]; rwa [div_le_iff₀ hq, mul_comm] at d3)
  have t := averagedOn_of_bounded (measurableSet_calm _ _ _ _ _) hR hc1 hB.le (by positivity) (by
    rw [mul_div_cancel₀ _ (by positivity : D ^ a ≠ 0)]; exact (div_le_one D0).2 d2) rare b
  obtain ⟨h, G, r1, r2, r3, r4, r5, r6⟩ := t
  exact ⟨h, G, r1, r2, r3, r4, r5.trans q1, r6⟩

theorem even_of_realizes (real : Upstream.Realizes C) (p : ℕ) : Even (C.period p).val := by
  obtain ⟨_, tr, _⟩ := real
  exact even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))

/-- **`LocalDecay` from the criterion for calm configurations.** It is **open**. -/
theorem localDecay_of_coreCondition (real : Upstream.Realizes C) (h : CoreCondition C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_averaged real (averaged_of_core real.construction.1 (even_of_realizes real) h)

/-- **SU(2)**, from the published existence theorem (not verified here) and one **open** clause about calm boundary conditions. -/
theorem su2_massGapStrong_of_core (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C → CoreCondition C) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC => localDecay_of_coreCondition hC.upstream (openBox B C hC)

/-! ## Larger sets -/

theorem BoxesOn.mono {R : ℕ} {δ c₀ B φ₀ H : ℝ} {G G' : Set (Configuration g (side C N p))} (hs : G ⊆ G')
    (b : BoxesOn C N p R δ c₀ B φ₀ H G') : BoxesOn C N p R δ c₀ B φ₀ H G := by
  obtain ⟨h, r, n, bd, ⟨k, φ, k0, φ0, k1, k2⟩, c, c0, c1, c2, c3⟩ := b
  exact ⟨h, r, n, fun y U hU => bd y U (hs hU), ⟨k, φ, k0, φ0, fun i U V hU hV => k1 i U V (hs hU) (hs hV), k2⟩,
    c, c0, c1, c2, fun y U hU => c3 y U (hs hU)⟩

/-- The criterion on larger sets implies the one on smaller sets. -/
theorem core_mono {G G' : ℕ → ∀ N p, Set (Configuration g (side C N p))} (hs : ∀ a p, ∀ᶠ N : ℕ in atTop, G a N p ⊆ G' a N p)
    (h : CoreClause C G') : CoreClause C G := by
  obtain ⟨R, a, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  exact ⟨R, a, δ, c₀, B, φ₀, hδ, hc, hc1, hB, hφ, small, h.mono fun p hp => (hp.and_eventually (hs a p)).mono fun N hN => hN.1.mono hN.2⟩

/-- **A flux core is enough.** The criterion for boundary conditions in the flux core of any cover, with any constant, implies the
criterion for calm ones. -/
theorem core_of_fluxCore (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) (κ : Cover g) (hκ : κ.Round) {c₀ : ℕ} (h0 : 0 < c₀)
    (h : CoreClause C fun _ => fluxCoreBy c₀ C κ) : CoreCondition C :=
  core_mono (fun a p => calm_subset_fluxCore reg even (noise_pos C) (a + 6) κ hκ h0 p) h

end YangMills.Ultra

#print axioms YangMills.LocalBox.HealsOn.mean_le
#print axioms YangMills.Ultra.averagedOn_of_bounded
#print axioms YangMills.Ultra.averaged_of_core
#print axioms YangMills.Ultra.localDecay_of_coreCondition
#print axioms YangMills.Ultra.su2_massGapStrong_of_core
#print axioms YangMills.Ultra.core_of_fluxCore
