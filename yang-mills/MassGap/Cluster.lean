import MassGap.ClusterSlab
import MassGap.Excursion

/-! # `LocalDecay` from the gap clause and a weak ultraviolet clause, for one sector

**The mass gap is not proved.** `localDecay_of_gap` needs `SmoothInBoxes`: a bound that is uniform in the spacing **and** the
period. Here it is replaced by `SlabGrowth C κ ε`: averaged over some cells of a slab of time thickness about `2κ` periods,
with the rest fixed, the word has mean square at most `exp (ε * period)`. The reason is that the correlation of a word with its
mirror image is log-convex in the distance (`refl2_convex`). So one estimate, at half the period, gives decay at all distances,
and it may lose any factor that is small against `exp (rate * period)`.

* `localDecay_of_slabGrowth`: the implication with explicit constants, for `κ < 1/4` and
  `ε < boxRate R δ * (1/2 - 2κ)`, at the rate `boxRate R δ * (1/2 - 2κ) - ε`;
* `localDecay_of_gap_slabs`: the same for growth slower than every exponential;
* `slabGrowth_of_smooth`: the new clause follows from `SmoothInBoxes`;
* `su2_massGapStrong_of_excursion_slabs`: SU(2) from the published theorem and two **open** clauses.

`Cluster.md` explains why the clause cannot be dropped by a proof that uses only the gap clause, reflection positivity and
bounds for separated moments. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-- **OPEN. The weak ultraviolet clause.** Averaged over some set of cells in the slab of half thickness `κ * period`, with
the other links fixed, a word and its mirror image have mean square at most `exp (ε * period)`, at all large periods and all
small spacings. For a half torus, `κ = 1/4`, reflection positivity gives a constant bound on paper. -/
def SlabGrowth (C : WilsonFamily g) (κ ε : ℝ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → C.Token) (f : WilsonFamily.SeparatedTest n), PosTime f →
    ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ Y Y' : Finset (Site (C.period p)),
      Y ⊆ timeSlab _ 0 ⌊κ * (C.period p : ℕ)⌋₊ ∧ Y' ⊆ timeSlab _ 0 ⌊κ * (C.period p : ℕ)⌋₊ ∧
      meanSq C.haar (wholeSector C N p).density
        ((wholeSector C N p).average Y (early C N p (word C N p v f))) ≤ Real.exp (ε * (C.period p : ℕ)) ∧
      meanSq C.haar (wholeSector C N p).density
        ((wholeSector C N p).average Y' (word C N p v f)) ≤ Real.exp (ε * (C.period p : ℕ))

section Torus
variable {C : WilsonFamily g} {N p : ℕ}

/-- The connected correlation is the moment of the centered word and its mirror image. -/
theorem connected_eq_mirror {W : Configuration g (side C N p) → ℂ} (hW : W ∈ bounded _ g.image) (s : ℕ) :
    (wholeSector C N p).connected s W =
      mirrorMoment C.haar (C.beta N p) (fun U => W U - ∫ V, W V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar)
        (s * C.denominator N) := by
  haveI := C.probability
  let w := (wholeSector C N p).weight
  set e := ∫ V, W V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar with he
  let A : Obs w := ⟨early C N p W, early_mem hW⟩
  let B : Obs w := ⟨late C N p s W, late_mem hW s⟩
  have mA : w.mean A = e := (mean_whole C N p _).trans (integral_early C N p hW.1)
  have mB : w.mean B = e := (mean_whole C N p _).trans (integral_late C N p s W)
  have h1 : mirrorMoment C.haar (C.beta N p) (fun U => W U - e) (s * C.denominator N) =
      ⟪A - e • Obs.one w, B - e • Obs.one w⟫_ℂ := by
    rw [Obs.inner_eq, mean_whole]
    unfold mirrorMoment
    congr 1; funext V
    show conj (W (timeMirrorLinks V) - e) * (W (Transfer.translate _ V) - e) =
      conj (W (timeMirrorLinks V) - e * 1) * (W (Transfer.translate _ V) - e * 1)
    rw [mul_one]
  have h2 : ⟪Obs.one w, Obs.one w⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, Obs.norm_one]; simp
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
    inner_smul_right, h2, Obs.inner_one, Obs.one_inner, mA, mB]
  show ⟪A, B⟫_ℂ - conj (w.mean A) * w.mean B = _
  rw [mA, mB]; ring

/-- The connected correlation in terms of smeared moments. -/
theorem connected_eq_smear (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p) {star' : C.Token → C.Token} {n : ℕ}
    {v : Fin n → C.Token} (lv : ∀ i, LawsAt C star' N p (v i)) {f : WilsonFamily.SeparatedTest n} (hf : PosTime f) {R : ℕ}
    (hin : Inside f R) {s : ℕ} (hp : 2 * (R + s) ≤ (C.period p : ℕ)) :
    C.smear N p (pairTokens star' v) (pairTest f hf s) - star (C.smear N p v f) * C.smear N p v f =
      (wholeSector C N p).connected s (word C N p v f) := by
  have hm : Measurable (word C N p v f) := (mem_bounded_of_continuous (continuous_word reg v f)).1
  have e1 : C.smear N p (pairTokens star' v) (pairTest f hf s) =
      ∫ U, conj (early C N p (word C N p v f) U) * late C N p s (word C N p v f) U
        ∂wilsonLaw g (side C N p) (C.beta N p) C.haar := by
    rw [smear_eq_word reg hβ]
    congr 1; funext U
    exact word_pair (fun i => (lv i).1) (fun i => (lv i).2) hin s (by exact_mod_cast hp) U
  rw [e1, smear_eq_word reg hβ v f]
  unfold Sector.connected
  rw [mean_whole, mean_whole, mean_whole, integral_early C N p hm, integral_late C N p s, Complex.star_def]

/-- **Geometric decay between two estimates.** Bounds at distance `1` and at distance `n + 1` give decay in between. -/
theorem connected_geom (reg : WilsonRegularity C) (hβ : 0 ≤ C.beta N p) {n₀ : ℕ} {v : Fin n₀ → C.Token}
    {f : WilsonFamily.SeparatedTest n₀} {R₁ k : ℕ} (hin : Inside f R₁)
    (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {ε : ℝ} (hε : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i)) (k1 : k ≤ ε * (C.denominator N : ℕ))
    (k2 : k ≤ (C.denominator N : ℕ)) {n : ℕ} (hn : n + 1 + 2 * (R₁ + 1) < (C.period p : ℕ)) {B ρ : ℝ} (hB : 0 < B)
    (hρ : 0 < ρ) (a : ‖(wholeSector C N p).connected 1 (word C N p v f)‖ ≤ B)
    (b : ‖(wholeSector C N p).connected (n + 1) (word C N p v f)‖ ≤ B * ρ ^ n) :
    ∀ j, j ≤ n → ‖(wholeSector C N p).connected (j + 1) (word C N p v f)‖ ≤ B * ρ ^ j := by
  haveI := C.probability; haveI := C.invariantHaar
  have hD := (C.denominator N).pos
  obtain ⟨m', hm'⟩ : ∃ m', m' + 1 = (R₁ + 1) * (C.denominator N : ℕ) :=
    ⟨(R₁ + 1) * (C.denominator N : ℕ) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) hD)⟩
  have hside : (side C N p).val = C.period p * C.denominator N := PNat.mul_coe _ _
  have hle : (R₁ + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ) := by
    rw [PNat.mul_coe]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨F, K, hF, hK, hW⟩ := window_of_local m' (continuous_word (N := N) (p := p) reg v f)
    (word_local hk (ε := ε) (R := R₁) (fun z hz i => ⟨hε z hz i, (abs_lt.1 (hin z hz i)).2⟩) k1 k2 hle hm')
  set W := word C N p v f with hWdef
  have bW : W ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  set e := ∫ V, W V ∂wilsonLaw g (side C N p) (C.beta N p) C.haar with he
  have hZ : 0 < Zl g (side C N p) C.haar (C.beta N p) := partitionFunction_pos C.haar hβ _
  have room : ∀ j, j ≤ n → (j + 1) * (C.denominator N : ℕ) + 2 * (m' + 1) < (side C N p).val := fun j hj => by
    rw [hm', hside]
    calc (j + 1) * (C.denominator N : ℕ) + 2 * ((R₁ + 1) * C.denominator N) =
          (j + 1 + 2 * (R₁ + 1)) * C.denominator N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hD
  have hF' : Measurable fun x => F x - e := hF.sub_const e
  have hK' : ∀ x, ‖F x - e‖ ≤ K + ‖e‖ := fun x => (norm_sub_le _ _).trans (by linarith [hK x])
  have hW' : ∀ V, (fun U => W U - e) V = (fun x => F x - e) (read m' 0 V) := fun V => by
    show W V - e = F _ - e
    rw [hW]
  let u : ℕ → ℝ := fun j => (mirrorMoment C.haar (C.beta N p) (fun U => W U - e) ((j + 1) * C.denominator N)).re
  have eq : ∀ j, j ≤ n → 0 ≤ u j ∧ ‖(wholeSector C N p).connected (j + 1) W‖ = u j := fun j hj => by
    obtain ⟨h1, h2⟩ := refl2_nonneg C.haar hβ hF' hK' hW' hZ (Nat.mul_pos (Nat.succ_pos j) hD) (room j hj)
    refine ⟨h2, ?_⟩
    rw [connected_eq_mirror bW, ← he, h1, Complex.norm_real, Real.norm_of_nonneg h2]
  have conv : ∀ j, j + 2 ≤ n → u (j + 1) ^ 2 ≤ u j * u (j + 2) := fun j hj => by
    have h := refl2_convex C.haar hβ hF' hK' hW' hZ (S := (j + 1) * C.denominator N) (k := C.denominator N)
      (Nat.mul_pos (Nat.succ_pos j) hD) (by
        have := room (j + 2) hj
        calc _ = (j + 2 + 1) * (C.denominator N : ℕ) + 2 * (m' + 1) := by ring
          _ < _ := this)
    rw [show (j + 1) * (C.denominator N : ℕ) + C.denominator N = (j + 1 + 1) * C.denominator N by ring,
      show (j + 1) * (C.denominator N : ℕ) + 2 * C.denominator N = (j + 2 + 1) * C.denominator N by ring] at h
    exact h
  intro j hj
  rw [(eq j hj).2]
  exact le_geom_of_logConvex hB hρ (fun j hj => (eq j hj).1) conv ((eq 0 (Nat.zero_le _)).2 ▸ a)
    ((eq n le_rfl).2 ▸ b) j hj

end Torus

/-- A polynomial against an exponential. -/
theorem eventually_small {m c a : ℝ} (hm : 0 < m) :
    ∀ᶠ x : ℝ in atTop, c * (a + x ^ 4) * Real.exp (-(m * x)) ≤ 1 := by
  have h1 : Tendsto (fun x : ℝ => m * x) atTop atTop := Tendsto.const_mul_atTop hm tendsto_id
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp h1
  have h3 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp h1
  have h4 : Tendsto (fun x : ℝ => c * a * ((m * x) ^ 0 * Real.exp (-(m * x))) +
      c * (m ^ 4)⁻¹ * ((m * x) ^ 4 * Real.exp (-(m * x)))) atTop (𝓝 0) := by
    simpa using (h3.const_mul (c * a)).add (h2.const_mul (c * (m ^ 4)⁻¹))
  filter_upwards [h4.eventually_le_const one_pos] with x hx
  refine le_trans (le_of_eq ?_) hx
  field_simp

/-- **The gap clause and the weak ultraviolet clause give `LocalDecay`**, for one sector, with the rate
`boxRate R δ * (1/2 - 2κ) - ε`. `gap` and `grow` are **open**. -/
theorem localDecay_of_slabGrowth {C : WilsonFamily g} (real : Upstream.Realizes C) {R : ℕ} {δ κ ε : ℝ} (hδ : 0 < δ)
    (gap : ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, (wholeSector C N p).Relaxing R δ) (hκ : 0 < κ) (hκ4 : κ < 1 / 4)
    (hε : ε < boxRate R δ * (1 / 2 - 2 * κ)) (grow : SlabGrowth C κ ε) :
    C.LocalDecay (boxRate R δ * (1 / 2 - 2 * κ) - ε) := by
  set L := boxRate R δ with hL
  have hL0 : 0 < L := boxRate_pos R hδ
  set m := L * (1 / 2 - 2 * κ) - ε with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  intro star' tok n v f hf
  have reg := real.construction.1
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  have hin : Inside f R₁ := fun z hz => hR₁ z (subset_tsupport _ hz)
  obtain ⟨ε₁, hε₁, hε'⟩ := exists_time_pos hf
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨b, hb⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨b', hb'⟩ := exists_uniform_smear_bound real v f
  set B : ℝ := 1 + |b| + b' ^ 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg b, sq_nonneg b']
  refine ⟨B * Real.exp m, fun s hs η hη => ?_⟩
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [gap, grow n v f hf, hb, hb',
    C.periodStrict.tendsto_atTop.eventually_ge_atTop (4 * (R₁ + s) + 8 + 2 * R + 4),
    (hper.const_mul_atTop hκ).eventually_ge_atTop ((r₁ : ℝ) + 3),
    (hper.const_mul_atTop (show 0 < 1 / 2 - 2 * κ by linarith)).eventually_ge_atTop 3,
    hper.eventually (eventually_small (m := m / 2) (c := 2 * Real.exp (3 * L)) (a := Real.exp δ) (by linarith))]
    with p gap grow hb hb' hP hP1 hP2 hP3
  have hP : 4 * (R₁ + s) + 8 + 2 * R + 4 ≤ (C.period p : ℕ) := hP
  refine (gap.and_eventually (grow.and (hb.and (hb'.and (hr₁.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => tok.translate (v i)).and ((eventually_all.2 fun i => tok.reflection (v i)).and
      (((hden.const_mul_atTop hε₁).eventually_ge_atTop (k₀ : ℝ)).and
        (hden.eventually_ge_atTop (k₀ : ℝ))))))))))).mono ?_
  rintro N ⟨gap, ⟨Y, Y', sY, sY', g1, g2⟩, hb, hb', hrd, hβ, ht, hr, k1, k2⟩
  have lv : ∀ i, LawsAt C star' N p (v i) := fun i => ⟨ht i p, hr i p⟩
  set P : ℕ := (C.period p : ℕ) with hPdef
  set W := word C N p v f with hWdef
  have bW : W ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  set a : ℕ := ⌊κ * (P : ℝ)⌋₊ with ha
  have a1 : (a : ℝ) ≤ κ * P := Nat.floor_le (by positivity)
  have a2 : r₁ + 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  have p2 : (P : ℝ) ≤ 2 * ((P / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : P ≤ 2 * (P / 2) + 1)
  obtain ⟨d, hd⟩ : ∃ d, P / 2 = 2 * (a + 1) + d := by
    refine Nat.exists_eq_add_of_le ?_
    have : ((2 * (a + 1) : ℕ) : ℝ) ≤ ((P / 2 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hd' : ((P / 2 : ℕ) : ℝ) = 2 * (a + 1) + d := by exact_mod_cast hd
  have d1 : (1 / 2 - 2 * κ) * P - 3 ≤ d := by linarith
  -- the estimate at half the period
  have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 (r₁ + 2)) (early C N p W) := reads_mirror (hrd p)
  have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ (P / 2)) r₁) (late C N p (P / 2) W) :=
    reads_translate (hrd p) (P / 2)
  have sY2 : Y'.image (· + timeCell _ (P / 2)) ⊆ timeSlab (C.period p) (P / 2) a := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have := mem_timeSlab.1 (sY' hy)
    refine mem_timeSlab.2 ?_
    unfold cdist at this ⊢
    rw [Pi.add_apply, timeCell, Pi.single_eq_same, add_sub_cancel_right]
    simpa using this
  have far := whole_connected_le hδ (by omega) gap bW hd (by omega)
    ((ball_timeSlab_zero (r₁ + 2)).trans (timeSlab_mono a2)) ((ball_timeSlab (P / 2) r₁).trans (timeSlab_mono (by omega)))
    sY sY2 rdA rdB
  rw [meanSq_translate] at far
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, P / 2 = n₁ + 1 := ⟨P / 2 - 1, by omega⟩
  have hfar : ‖(wholeSector C N p).connected (n₁ + 1) W‖ ≤ B * Real.exp (-m) ^ n₁ := by
    rw [← hn₁]
    have e1 : Real.exp (-(L * d)) ≤ Real.exp (3 * L) * Real.exp (-(L * (1 / 2 - 2 * κ) * P)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
    have e2 : Real.exp (ε * P) * Real.exp (-(L * (1 / 2 - 2 * κ) * P)) =
        Real.exp (-(m / 2 * P)) * Real.exp (-(m / 2 * P)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hm]; ring
    have e3 : Real.exp (-(m / 2 * P)) ≤ Real.exp (-m) ^ n₁ := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (2 : ℝ) * n₁ ≤ P := by exact_mod_cast (by omega : 2 * n₁ ≤ P)
      nlinarith
    calc _ ≤ (Real.exp (ε * P) + Real.exp (ε * P)) * ((Real.exp δ + (P : ℝ) ^ 4) * Real.exp (-(L * d))) :=
          far.trans (mul_le_mul_of_nonneg_right (add_le_add g1 g2) (by positivity))
      _ ≤ (Real.exp (ε * P) + Real.exp (ε * P)) * ((Real.exp δ + (P : ℝ) ^ 4) *
            (Real.exp (3 * L) * Real.exp (-(L * (1 / 2 - 2 * κ) * P)))) := by gcongr
      _ = 2 * Real.exp (3 * L) * (Real.exp δ + (P : ℝ) ^ 4) *
            (Real.exp (ε * P) * Real.exp (-(L * (1 / 2 - 2 * κ) * P))) := by ring
      _ = 2 * Real.exp (3 * L) * (Real.exp δ + (P : ℝ) ^ 4) * Real.exp (-(m / 2 * P)) * Real.exp (-(m / 2 * P)) := by
          rw [e2]; ring
      _ ≤ 1 * Real.exp (-m) ^ n₁ := mul_le_mul hP3 e3 (Real.exp_pos _).le zero_le_one
      _ ≤ _ := mul_le_mul_of_nonneg_right hB1 (by positivity)
  -- the estimate at distance one
  have hnear : ‖(wholeSector C N p).connected 1 W‖ ≤ B := by
    rw [← connected_eq_smear reg (hβ p).le lv hf hin (s := 1) (by omega)]
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ‖star (C.smear N p v f) * C.smear N p v f‖ :=
          norm_sub_le _ _
      _ ≤ |b| + b' ^ 2 := by
          refine add_le_add (hb.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
      _ ≤ B := by rw [hB]; linarith
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  rw [connected_eq_smear reg (hβ p).le lv hf hin (s := j + 1) (by omega)]
  refine (connected_geom reg (hβ p).le hin (fun i => hk₀ i N p) (fun z hz => hε' z (subset_tsupport _ hz)) k1
    (by exact_mod_cast k2) (n := n₁) (by omega) (by linarith) (Real.exp_pos _) hnear hfar j (by omega)).trans ?_
  have : Real.exp (-m) ^ j = Real.exp m * Real.exp (-(m * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this, ← mul_assoc]
  linarith

/-- **For one sector: the gap clause and growth slower than every exponential in the period give `LocalDecay`.** -/
theorem localDecay_of_gap_slabs {C : WilsonFamily g} (real : Upstream.Realizes C) (gap : GapCondition C (whole C))
    (grow : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → SlabGrowth C κ ε) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ, hδ, gap⟩ := gap
  obtain ⟨κ, h0, h1, grow⟩ := grow
  have h2 : 0 < boxRate R δ * (1 / 2 - 2 * κ) := mul_pos (boxRate_pos R hδ) (by linarith)
  exact ⟨_, by linarith, localDecay_of_slabGrowth real hδ (gap.mono fun p hp => hp.mono fun N hN => hN ()) h0 h1
    (half_lt_self h2) (grow _ (half_pos h2))⟩

/-- **The new clause is weaker than `SmoothInBoxes`.** -/
theorem slabGrowth_of_smooth {C : WilsonFamily g} (smooth : SmoothInBoxes C (whole C)) {κ ε : ℝ} (hκ : 0 < κ)
    (hε : 0 < ε) : SlabGrowth C κ ε := by
  intro n v f hf
  obtain ⟨r, -, B, hB⟩ := smooth n v f hf 0
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  filter_upwards [hB 0, (hper.const_mul_atTop hκ).eventually_ge_atTop (r : ℝ),
    (Real.tendsto_exp_atTop.comp (hper.const_mul_atTop hε)).eventually_ge_atTop B] with p h h1 h2
  refine h.mono fun N hN => ?_
  have sub : ball (0 : Site (C.period p)) r ⊆ timeSlab _ 0 ⌊κ * (C.period p : ℕ)⌋₊ :=
    (ball_timeSlab_zero r).trans (timeSlab_mono (Nat.le_floor h1))
  have one : ∀ G : (whole C N p).J → ℝ, ∑ j, G j = G () := fun G => by
    show ∑ j : Unit, G j = G ()
    simp
  have e0 : late C N p 0 (word C N p v f) = word C N p v f := by
    funext U
    show word C N p v f (Transfer.translate _ U) = _
    have z : timeStep (side C N p) ((0 * C.denominator N : ℕ) : ZMod (side C N p).val) = 0 := by
      rw [zero_mul, Nat.cast_zero]; exact Pi.single_zero _
    rw [z]
    congr 1; funext e
    show U (e.1 + 0, e.2) = U e
    rw [add_zero]
  have e1 : timeCell (C.period p) 0 = 0 := by simp [timeCell]
  obtain ⟨s1, s2⟩ := hN
  rw [one] at s1 s2
  have sh : ((whole C N p).sector ()).share = 1 := share_whole C N p
  rw [sh, one_mul] at s1 s2
  rw [e0, e1] at s2
  exact ⟨_, _, sub, sub, s1.trans h2, s2.trans h2⟩

/-- **SU(2)**, from the published theorem (not verified here) and two **open** clauses. It replaces `SmoothInBoxes` in
`su2_massGapStrong_of_excursion` by the weaker clause. -/
theorem su2_massGapStrong_of_excursion_slabs (published : UpstreamFullExistence)
    (openBox : ∀ (B : Strong.Maxwell.Reference Sanity.SU2) (C : WilsonFamily Sanity.SU2), Strong.Realizes B C →
      ExcursionCondition C (whole C) ∧ ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → SlabGrowth C κ ε) :
    YangMillsMassGapStrongFor Sanity.SU2 :=
  su2_massGapStrong_of_localDecay published fun B C hC =>
    localDecay_of_gap_slabs hC.upstream (gapCondition_of_excursion (boxesPositive_whole C) (openBox B C hC).1)
      (openBox B C hC).2

end YangMills.LocalBox

#print axioms YangMills.LocalBox.refl2_convex
#print axioms YangMills.LocalBox.whole_connected_le
#print axioms YangMills.LocalBox.localDecay_of_slabGrowth
#print axioms YangMills.LocalBox.localDecay_of_gap_slabs
#print axioms YangMills.LocalBox.slabGrowth_of_smooth
#print axioms YangMills.LocalBox.su2_massGapStrong_of_excursion_slabs
