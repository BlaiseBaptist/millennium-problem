import MassGap.OtherGroups

/-! # Nearly degenerate flux sectors make `PhysicalGap` false, and leave local decay alone

`FluxSplitting C` is the expected behaviour of a group that is not simply connected, such as
`SO(3)`: a second eigenvalue of the transfer operator, the ground state of another magnetic flux
class, comes as close to the top as one likes in physical units when the period grows. It is a
**hypothesis**, not proved for any group here.

* `not_physicalGap_of_fluxSplitting`, `not_physicalGap_of_fluxDegenerate`: either form of the
  hypothesis refutes `PhysicalGap C m` for every `m > 0`;
* `mixture_connected`, `sectors_cluster`: a mixture over sectors still clusters if each sector does
  and local expectations agree between sectors. -/

set_option autoImplicit false
noncomputable section
namespace YangMills
open MeasureTheory Filter

/-! ## One torus -/

section Torus
variable {g : GaugeGroup} {haar : Measure g.image} {β : ℝ} {w : ℕ+}

/-- The top eigenvalue does not depend on the spectrum chosen. -/
theorem TransferSpectrum.top_unique (S S' : TransferSpectrum g haar β w) :
    S.eig S.top = S'.eig S'.top := by
  let Z : ℕ → ℝ := fun n => if h : 0 < n then partitionFunction g haar β (slab ⟨n, h⟩ w) else 0
  have hZ : ∀ R : TransferSpectrum g haar β w, ∀ n, 2 ≤ n →
      HasSum (fun i => R.eig i ^ n) (Z n) := fun R n hn => by
    have h : 0 < n := by omega
    simp only [Z, dif_pos h]
    exact R.trace ⟨n, h⟩ hn
  exact le_antisymm
    (Transfer.top_le_top S.nonneg S'.nonneg S'.le_top S'.top_pos (hZ S) (hZ S'))
    (Transfer.top_le_top S'.nonneg S.nonneg S.le_top S.top_pos (hZ S') (hZ S))

/-- Under `LatticeGap` with ratio `r`, **every** spectrum has all other eigenvalues at most
`r` times the top one. So the gap concerns all states on the torus. -/
theorem LatticeGap.second_le {r : ℝ} (hr : 0 ≤ r) (h : LatticeGap g haar β w r)
    (S : TransferSpectrum g haar β w) {i : S.ι} (hi : i ≠ S.top) :
    S.eig i ≤ r * S.eig S.top := by
  classical
  obtain ⟨S', -, hS'⟩ := h
  have h2 : 2 ≤ ((2 * w : ℕ+) : ℕ) := by rw [PNat.mul_coe]; have := w.pos; norm_num; omega
  have h1 := hS' (2 * w) (by rw [PNat.mul_coe]; norm_num; omega)
  rw [S'.top_unique S] at h1
  have h3 := sum_le_hasSum {S.top, i} (fun j _ => pow_nonneg (S.nonneg j) _) (S.trace (2 * w) h2)
  rw [Finset.sum_pair hi.symm] at h3
  have h4 : S.eig i ^ ((2 * w : ℕ+) : ℕ) ≤ (r * S.eig S.top) ^ ((2 * w : ℕ+) : ℕ) := by
    rw [mul_pow]; linarith
  exact le_of_pow_le_pow_left₀ (by omega) (mul_nonneg hr S.top_pos.le) h4

/-- The purity of the torus is near one if there is a gap. -/
theorem LatticeGap.purity {r : ℝ} (h : LatticeGap g haar β w r) {t : ℕ+}
    (h2 : 2 ≤ (t : ℕ)) (ht : 3 * (w : ℕ) ≤ 4 * (t : ℕ)) :
    partitionFunction g haar β (slab t w) ^ 2 ≤
      (1 + r ^ (t : ℕ)) ^ 2 * partitionFunction g haar β (slab (2 * t) w) := by
  obtain ⟨S, -, hS⟩ := h
  have h0 : 0 ≤ partitionFunction g haar β (slab t w) :=
    (S.trace t h2).nonneg fun i => pow_nonneg (S.nonneg i) _
  have h1 : S.eig S.top ^ ((2 * t : ℕ+) : ℕ) ≤ partitionFunction g haar β (slab (2 * t) w) :=
    le_hasSum (S.trace (2 * t) (by rw [PNat.mul_coe]; norm_num; omega)) S.top
      fun i _ => pow_nonneg (S.nonneg i) _
  refine (pow_le_pow_left₀ h0 (hS t ht) 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h1) (sq_nonneg _)
  rw [PNat.mul_coe, ← pow_mul, mul_comm]; norm_num

end Torus

/-! ## The construction -/

/-- **HYPOTHESIS (expected for `SO(3)`, not proved).** For every `ε > 0` there are arbitrarily
large periods at which, for all small spacings, some eigenvalue other than the top one is within
energy `ε` of it in physical units. -/
def FluxSplitting {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∃ (S : TransferSpectrum g C.haar (C.beta N p) (C.period p * C.denominator N)) (i : S.ι),
      i ≠ S.top ∧ Real.exp (-(ε * C.mesh N)) * S.eig S.top ≤ S.eig i

/-- **HYPOTHESIS**, the same in terms of partition functions only: the ratio
`Z(2l × l³) / Z(l⁴)²` stays below one. For `k` degenerate sectors it tends to `1/k`. -/
def FluxDegenerate {g : GaugeGroup} (C : WilsonFamily g) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    let l := C.period p * C.denominator N
    partitionFunction g C.haar (C.beta N p) (slab (2 * l) l) ≤
      (1 - δ) * partitionFunction g C.haar (C.beta N p) (slab l l) ^ 2

/-- **Flux splitting refutes the old hypothesis**, at every rate. -/
theorem not_physicalGap_of_fluxSplitting {g : GaugeGroup} {C : WilsonFamily g}
    (flux : FluxSplitting C) {m : ℝ} (hm : 0 < m) : ¬ PhysicalGap C m := by
  intro gap
  obtain ⟨p, hp, hg⟩ := ((flux (m / 2) (half_pos hm)).and_eventually gap).exists
  obtain ⟨N, h1, S, i, hi, h2⟩ := (hg.and_eventually hp).exists
  have h3 := le_of_mul_le_mul_right (h2.trans (h1.second_le (Real.exp_pos _).le S hi)) S.top_pos
  have h4 := Real.exp_le_exp.1 h3
  have := mul_pos hm (C.mesh_pos N)
  linarith

theorem not_physicalGap_of_fluxDegenerate {g : GaugeGroup} {C : WilsonFamily g}
    (flux : FluxDegenerate C) {m : ℝ} (hm : 0 < m) : ¬ PhysicalGap C m := by
  intro gap
  haveI := C.probability
  obtain ⟨δ, hδ, flux⟩ := flux
  have hper : Tendsto (fun p => Real.exp (-(m * ((C.period p : ℕ) : ℝ)))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop hm
      (tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop))
  have hlim : Tendsto (fun p => (1 + Real.exp (-(m * ((C.period p : ℕ) : ℝ)))) ^ 2 * (1 - δ))
      atTop (nhds (1 - δ)) := by
    simpa using ((hper.const_add 1).pow 2).mul_const (1 - δ)
  obtain ⟨p, hp, hg, hs⟩ := (flux.and_eventually
    (gap.and (hlim.eventually_lt_const (sub_lt_self 1 hδ)))).exists
  obtain ⟨N, h1, h2, h3⟩ := (hg.and_eventually (hp.and (eventually_ge_atTop 2))).exists
  dsimp only at h2
  set l := C.period p * C.denominator N with hl
  have hl2 : 2 ≤ (l : ℕ) := by
    rw [hl, PNat.mul_coe]
    exact (h3.trans (C.le_denominator N)).trans (Nat.le_mul_of_pos_left _ (C.period p).pos)
  have hr : Real.exp (-(m * C.mesh N)) ^ (l : ℕ) = Real.exp (-(m * ((C.period p : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.denominator N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (C.denominator N).ne_zero
    rw [hl, PNat.mul_coe, WilsonFamily.mesh]
    push_cast
    field_simp
  have h4 := h1.purity hl2 (by omega : 3 * (l : ℕ) ≤ 4 * (l : ℕ))
  rw [hr] at h4
  have hZ := partitionFunction_pos_real g C.haar (C.beta N p) (slab l l)
  have h5 := h4.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
  rw [← mul_assoc] at h5
  have h6 := mul_lt_mul_of_pos_right hs (pow_pos hZ 2)
  linarith

/-- The box test fails too. -/
theorem not_seedAlongCouplings_of_fluxSplitting {g : GaugeGroup} {C : WilsonFamily g}
    (reg : WilsonRegularity C) (flux : FluxSplitting C) : ¬ C.SeedAlongCouplings := fun seed => by
  obtain ⟨m, hm, gap⟩ := physicalGap_of_seedAlongCouplings reg seed
  exact not_physicalGap_of_fluxSplitting flux hm gap

/-- One published family of one such group with flux splitting makes the hypothesis `openGap` of
`yangMillsMassGap_of_seed` false. -/
theorem openGap_false_of_fluxSplitting {g : GaugeGroup} (hg : g.IsSimple) (hc : g.IsConnected)
    (hs : ¬ SimplyConnectedSpace g.image) {C : WilsonFamily g} (hC : Upstream.Realizes C)
    (flux : FluxSplitting C) :
    ¬ ∀ g : GaugeGroup, g.IsSimple → g.IsConnected → ¬ SimplyConnectedSpace g.image →
      ∀ C : WilsonFamily g, Upstream.Realizes C → ∃ m : ℝ, 0 < m ∧ PhysicalGap C m := fun h => by
  obtain ⟨m, hm, gap⟩ := h g hg hc hs C hC
  exact not_physicalGap_of_fluxSplitting flux hm gap

/-! ## Why flux sectors do not disturb local decay

Finitely many sectors `j` with weights `w j`; `P j` is the pair moment and `e j` the one-point
moment of a local word in sector `j`. Local words do not connect the sectors, so the moments of the
torus are the weighted means. -/

section Mixture
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} (P e : ι → ℂ)

/-- The connected moment of a mixture is the mean of the connected moments plus the variance of the
one-point moments. No splitting between sector energies enters. -/
theorem mixture_connected (hw : ∑ j, w j = 1) :
    (∑ j, (w j : ℂ) * P j) - star (∑ j, (w j : ℂ) * e j) * ∑ j, (w j : ℂ) * e j =
      (∑ j, (w j : ℂ) * (P j - star (e j) * e j)) +
        ∑ j, (w j : ℂ) * (star (e j - ∑ k, (w k : ℂ) * e k) * (e j - ∑ k, (w k : ℂ) * e k)) := by
  set a := ∑ k, (w k : ℂ) * e k with ha
  have hw' : ∑ j, (w j : ℂ) = 1 := by exact_mod_cast hw
  have hs : ∑ j, (w j : ℂ) * star (e j) = star a := by
    rw [ha, star_sum]
    exact Finset.sum_congr rfl fun j _ => by simp
  have h : ∀ j, (w j : ℂ) * (P j - star (e j) * e j) +
      (w j : ℂ) * (star (e j - a) * (e j - a)) = (w j : ℂ) * P j - (w j : ℂ) * star (e j) * a -
        star a * ((w j : ℂ) * e j) + (w j : ℂ) * (star a * a) := fun j => by
    rw [star_sub]; ring
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, hs, hw', ← ha]
  ring

/-- If every sector clusters up to `κ` and one-point moments differ by at most `δ` between sectors,
the mixture clusters up to `κ + δ²`. -/
theorem sectors_cluster (h0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) {κ δ : ℝ}
    (hP : ∀ j, ‖P j - star (e j) * e j‖ ≤ κ) (he : ∀ j k, ‖e j - e k‖ ≤ δ) :
    ‖(∑ j, (w j : ℂ) * P j) - star (∑ j, (w j : ℂ) * e j) * ∑ j, (w j : ℂ) * e j‖ ≤
      κ + δ ^ 2 := by
  have hw' : ∑ j, (w j : ℂ) = 1 := by exact_mod_cast hw
  have mean : ∀ (F : ι → ℂ) (b : ℝ), (∀ j, ‖F j‖ ≤ b) → ‖∑ j, (w j : ℂ) * F j‖ ≤ b :=
    fun F b hF => by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans_eq
        (by rw [← Finset.sum_mul, hw, one_mul] : ∑ j, w j * b = b))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 j)]
      exact mul_le_mul_of_nonneg_left (hF j) (h0 j)
  have dev : ∀ j, ‖e j - ∑ k, (w k : ℂ) * e k‖ ≤ δ := fun j => by
    have : e j - ∑ k, (w k : ℂ) * e k = ∑ k, (w k : ℂ) * (e j - e k) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw', one_mul]
    rw [this]
    exact mean _ δ (he j)
  rw [mixture_connected P e hw]
  refine (norm_add_le _ _).trans (add_le_add (mean _ κ hP) (mean _ _ fun j => ?_))
  rw [norm_mul, norm_star, ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (dev j) 2

end Mixture

end YangMills
