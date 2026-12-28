import MassGap.GradedFluxCore
import MassGap.FluxReachRare

/-! # `LocalDecay` from the graded criterion for several flux sectors

**The mass gap is not proved.** `GradedCore` replaces the doubtful `CoreBox`.

* `localDecay_of_gradedCore`: `LocalDecay` from `GradedCore` and `CoreSmooth`, for sectors with a common local rule and a core;
* `localDecay_of_gradedCore_slow`: the same with `CoreSlow` in place of `CoreSmooth`. The mean squares may grow slower than every
  exponential in the period;
* `exists_localDecay_of_gradedFlux`: for a group doubly covered by `SU(2)`;
* `SO3_massGapStrong_of_graded`: the strong goal for `SO(3)`, from the published theorem and **open** clauses.

`GradedFlux.md` has the argument and says what is open. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-! ## Limits -/

theorem eventually_poly_exp (A : ℝ) (k : ℕ) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop, A * x ^ k * Real.exp (-(ρ * x)) ≤ η := by
  have h1 : Tendsto (fun x : ℝ => ρ * x) atTop atTop := Tendsto.const_mul_atTop hρ tendsto_id
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp h1).const_mul (A * (ρ ^ k)⁻¹)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const hη] with x hx
  refine le_trans (le_of_eq ?_) hx
  simp only [Function.comp_apply, mul_pow]
  field_simp

/-- The error in the comparison of two sectors, for a cube of radius `a` inside a cube of radius `q`. -/
theorem agree_error (P : ℕ+) (R K a q q' : ℕ) (hq : q' + a ≤ q) (ha : 2 * a + 1 ≤ (P : ℕ)) {δ B u : ℝ} (hδ : 0 < δ)
    (hB : 0 < B) (hu : 0 ≤ u) :
    2 * (2 * Fintype.card (Site P) * Real.exp (-(δ * sweeps R q')) * (1 + K * ((P : ℕ) : ℝ) ^ K / B + u)) +
        2 * (∑ z ∈ ball (0 : Site P) a, ψfar q z) * Real.exp (growth R * sweeps R q') ≤
      (4 * Real.exp δ * (1 + K / B + u) + 8) * ((P : ℕ) : ℝ) ^ (K + 4) * Real.exp (-(boxRate R δ * q')) := by
  obtain ⟨u1, u2⟩ := sweeps_bounds R q' hδ
  have u3 := ψfar_sum (P := P) a q
  set x : ℝ := ((P : ℕ) : ℝ) with hx
  have x1 : 1 ≤ x := by rw [hx]; exact_mod_cast P.pos
  have xK : 1 ≤ x ^ K := one_le_pow₀ x1
  set E := Real.exp (-(boxRate R δ * q')) with hE
  have E0 : 0 < E := Real.exp_pos _
  have e1 : 1 + K * x ^ K / B + u ≤ (1 + K / B + u) * x ^ K := by
    have : K * x ^ K / B = K / B * x ^ K := by ring
    rw [this, add_mul, add_mul, one_mul]
    have := le_mul_of_one_le_right hu xK
    linarith
  have t1 : 2 * (2 * Fintype.card (Site P) * Real.exp (-(δ * sweeps R q')) * (1 + K * x ^ K / B + u)) ≤
      4 * Real.exp δ * (1 + K / B + u) * x ^ (K + 4) * E := by
    rw [card_site, ← hx]
    calc _ ≤ 2 * (2 * x ^ 4 * (Real.exp δ * E) * ((1 + K / B + u) * x ^ K)) := by gcongr
      _ = _ := by ring
  have a1 : (2 * a + 1 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by positivity) (by rw [hx]; exact_mod_cast ha) 4
  have e2 : Real.exp a * Real.exp (-q) ≤ Real.exp (-q') := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (q' : ℝ) + a ≤ q := by exact_mod_cast hq
    linarith
  have t2 : 2 * (∑ z ∈ ball (0 : Site P) a, ψfar q z) * Real.exp (growth R * sweeps R q') ≤ 8 * x ^ (K + 4) * E := by
    calc _ ≤ 2 * ((2 * a + 1) ^ 4 * (4 * Real.exp a) * Real.exp (-q)) * Real.exp (growth R * sweeps R q') := by gcongr
      _ = 8 * (2 * a + 1) ^ 4 * ((Real.exp a * Real.exp (-q)) * Real.exp (growth R * sweeps R q')) := by ring
      _ ≤ 8 * x ^ 4 * (Real.exp (-q') * Real.exp (growth R * sweeps R q')) := by gcongr
      _ ≤ 8 * x ^ 4 * E := by gcongr
      _ ≤ 8 * x ^ (K + 4) * E := by gcongr; first | exact x1 | omega
  calc _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

/-! ## Bounded ultraviolet clause -/

/-- **`LocalDecay` for several sectors, from the graded criterion.** `box` and `smooth` are **open**. -/
theorem localDecay_of_gradedCore {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, LocalSectors C N p} {G : ∀ N p, Set (Configuration g (side C N p))}
    (hG : ∀ N p, MeasurableSet (G N p)) (pos : CorePositive C S) (box : GradedCore C S) (smooth : CoreSmooth C S)
    (covered : CoreCovered C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ₀, c₀, B₀, φ₀, K, hδ₀, hc, hc1, hB₀, hφ, small, box⟩ := box
  set δ := healRate δ₀ c₀ with hδdef
  have hδ : 0 < δ := healRate_pos hδ₀ hc1
  have hu : 0 ≤ 1 / (1 - c₀) := div_nonneg zero_le_one (by linarith)
  set L := boxRate R δ with hL
  have hm : 0 < L := boxRate_pos R hδ
  refine ⟨L, hm, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨r, hr, B', hB'⟩ := smooth n v f hf (r₁ + 2)
  choose b₂ hb₂ using fun s => exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf s)
  obtain ⟨b₁, hb₁⟩ := exists_uniform_smear_bound real v f
  set B := |B'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set Γ : ℝ := Real.exp δ + (2 * (r + 1 : ℕ) + 1) ^ 4 with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  set K₁ : ℝ := 2 * B * Γ * Real.exp (L * (2 * (r + 1))) with hK₁
  set K₂ : ℝ := ∑ s ∈ range (2 * r + 2), (|b₂ s| + b₁ ^ 2) * Real.exp (L * s) with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := sum_nonneg fun s _ => by positivity
  refine ⟨K₁ + K₂, fun s _ η hη => ?_⟩
  by_cases hsr : s < 2 * r + 2
  · filter_upwards [hb₂ s, hb₁] with p h1 h2
    refine Eventually.frequently ?_
    filter_upwards [h1, h2] with N h1 h2
    have h3 : (|b₂ s| + b₁ ^ 2) * Real.exp (L * s) ≤ K₂ :=
      single_le_sum (f := fun s : ℕ => (|b₂ s| + b₁ ^ 2) * Real.exp (L * s)) (fun s _ => by positivity)
        (mem_range.2 hsr)
    have h4 : |b₂ s| + b₁ ^ 2 ≤ K₂ * Real.exp (-(L * s)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; exact h3
    have h5 : 0 ≤ K₁ * Real.exp (-(L * s)) := by positivity
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf s)‖ + ‖star (C.smear N p v f) * C.smear N p v f‖ :=
          norm_sub_le _ _
      _ ≤ |b₂ s| + b₁ ^ 2 := by
          refine add_le_add (h1.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ _ := by rw [add_mul]; linarith
  obtain ⟨d, hd⟩ : ∃ d, s = 2 * (r + 1) + d := Nat.exists_eq_add_of_le (by omega)
  set t := η / (4 * (B + 1)) with ht
  have ht0 : 0 < t := by positivity
  set ξ : ℝ := min 1 (η / 2 / (4 + 3 * B)) with hξ
  have hξ0 : 0 < ξ := lt_min one_pos (by positivity)
  have hξ1 : ξ * (4 + 3 * B) ≤ η / 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  obtain ⟨Rf, hRf⟩ := exists_time_bound f
  have hin : Inside f Rf := fun z hz => hRf z (subset_tsupport _ hz)
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  set A : ℝ := (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * Real.exp (L * (r + 2)) with hA
  filter_upwards [box, hB' s, covered, rare n v f hf 2,
    C.periodStrict.tendsto_atTop.eventually_ge_atTop (2 * s + (2 * R + 4) + 2 * (Rf + s) + 4 * r + 8),
    hper.eventually (eventually_poly_exp A (K + 4) (show 0 < L / 4 by positivity) (show 0 < t ^ 2 / 2 by positivity))] with
    p hbox hsm hcov hra hp hfar
  have hp : 2 * s + (2 * R + 4) + 2 * (Rf + s) + 4 * r + 8 ≤ (C.period p : ℕ) := hp
  refine (hbox.and_eventually (hsm.and (hcov.and ((hra ξ hξ0).and (hr₁.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => tok.translate (v i)).and (eventually_all.2 fun i => tok.reflection (v i))))))))).mono ?_
  rintro N ⟨⟨h, gr, calm⟩, ⟨s1, s2⟩, cov, ⟨b, hb1, hb, hbε⟩, hrd, hβ, htr, hre⟩
  haveI := C.probability
  have lv : ∀ i, LawsAt C star' N p (v i) := fun i => ⟨htr i p, hre i p⟩
  have hW : word C N p v f ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 r) (early C N p (word C N p v f)) := fun U V hUV =>
    reads_mirror (hrd p) U V fun e he => hUV e (ball_mono hr he)
  have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ s) r) (late C N p s (word C N p v f)) :=
    fun U V hUV => reads_translate (hrd p) s U V fun e he => hUV e (ball_mono (by omega) he)
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := by omega
  obtain ⟨q', hq'⟩ : ∃ q', (C.period p : ℕ) / 4 = q' + (r + 1) := ⟨(C.period p : ℕ) / 4 - (r + 1), by omega⟩
  have err := agree_error (C.period p) R K (r + 1) ((C.period p : ℕ) / 4) q' hq'.ge (by omega) hδ hB₀ hu
  have err2 : (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * ((C.period p : ℕ) : ℝ) ^ (K + 4) *
      Real.exp (-(boxRate R δ * q')) ≤ t ^ 2 / 2 := by
    refine le_trans ?_ hfar
    have h1 : ((C.period p : ℕ) : ℝ) ≤ 4 * (q' + (r + 1)) + 4 := by
      exact_mod_cast (by omega : (C.period p : ℕ) ≤ 4 * (q' + (r + 1)) + 4)
    have h2 : Real.exp (-(boxRate R δ * q')) ≤ Real.exp (L * (r + 2)) * Real.exp (-(L / 4 * ((C.period p : ℕ) : ℝ))) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by rw [← hL]; nlinarith)
    have h3 : 0 ≤ 4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8 := by positivity
    calc _ ≤ (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * ((C.period p : ℕ) : ℝ) ^ (K + 4) *
          (Real.exp (L * (r + 2)) * Real.exp (-(L / 4 * ((C.period p : ℕ) : ℝ)))) := by gcongr
      _ = _ := by rw [hA]; ring
  have key := LocalSectors.graded_estimate (S := S N p) (G := G N p) (hG N p) cov hR hδ
    (fun j => ((S N p).sector j).graded_relax hR (fun i U hU => pos N p j R i U hU) hδ₀ hc hc1 hB₀ hφ small (gr j))
    hW hb1 hb (le_refl r) (by omega) hd (by omega) rdA rdB ht0
    (fun i j H h1 h2 h3 => (((S N p).graded_agree hR (fun j i U hU => pos N p j R i U hU) hδ₀ hc hc1 hB₀ hφ small gr
      (by positivity) calm (sweeps R q') i j h1 h2 h3).trans err).trans err2)
    hbε (min_le_left _ _) (B := B) (s1.trans (le_abs_self _)) (s2.trans (le_abs_self _))
  rw [connected_eq_smear reg (hβ p).le lv hf hin (s := s) (by omega)]
  refine key.trans ?_
  have e1 : Real.exp (-(L * d)) = Real.exp (L * (2 * (r + 1))) * Real.exp (-(L * s)) := by
    rw [← Real.exp_add, hd]; congr 1; push_cast; ring
  have e2 : 2 * t * B ≤ η / 2 := by
    rw [ht, show 2 * (η / (4 * (B + 1))) * B = η / 2 * (B / (B + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have e3 : 0 ≤ K₂ * Real.exp (-(L * s)) := by positivity
  have e4 : 2 * B * (Γ * (Real.exp (L * (2 * (r + 1))) * Real.exp (-(L * s)))) =
      2 * B * Γ * Real.exp (L * (2 * (r + 1))) * Real.exp (-(L * s)) := by ring
  rw [← hL, e1, ← hΓ, e4, add_mul K₁ K₂, hK₁]
  linarith

/-! ## Slow growth is enough -/

set_option maxHeartbeats 1000000 in
/-- **`LocalDecay` for several sectors, from the graded criterion and slow growth.** `box` and `grow` are **open**. The estimate is
used at half the period only; log-convexity for the full Wilson law gives the other distances. The error of the comparison of
sectors is exponentially small in the period, as this needs. -/
theorem localDecay_of_gradedCore_slow {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, LocalSectors C N p} {G : ∀ N p, Set (Configuration g (side C N p))}
    (hG : ∀ N p, MeasurableSet (G N p)) (pos : CorePositive C S) (box : GradedCore C S)
    (grow : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → CoreSlow C S κ ε)
    (covered : CoreCovered C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ₀, c₀, B₀, φ₀, K, hδ₀, hc, hc1, hB₀, hφ, small, box⟩ := box
  obtain ⟨κ, hκ, hκ4, grow⟩ := grow
  set δ := healRate δ₀ c₀ with hδdef
  have hδ : 0 < δ := healRate_pos hδ₀ hc1
  have hu : 0 ≤ 1 / (1 - c₀) := div_nonneg zero_le_one (by linarith)
  set L := boxRate R δ with hL
  have hL0 : 0 < L := boxRate_pos R hδ
  set μ := L * (1 / 4 - κ) with hμ
  have hμ0 : 0 < μ := mul_pos hL0 (by linarith)
  refine ⟨μ / 4, by positivity, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  have hin : Inside f R₁ := fun z hz => hR₁ z (subset_tsupport _ hz)
  obtain ⟨ε₁, hε₁, hε'⟩ := exists_time_pos hf
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨b₂, hb₂⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨b₁, hb₁⟩ := exists_uniform_smear_bound real v f
  set B : ℝ := 1 + |b₂| + b₁ ^ 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg b₂, sq_nonneg b₁]
  refine ⟨B * Real.exp (μ / 4), fun s hs η hη => ?_⟩
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  set A : ℝ := (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * Real.exp (3 * L) with hA
  filter_upwards [box, grow (μ / 4) (by positivity) n v f hf, covered, rare n v f hf 2, hb₂, hb₁,
    C.periodStrict.tendsto_atTop.eventually_ge_atTop (4 * (R₁ + s) + 8 + 2 * R + 4),
    (hper.const_mul_atTop hκ).eventually_ge_atTop ((r₁ : ℝ) + 3),
    (hper.const_mul_atTop (show 0 < 1 / 4 - κ by linarith)).eventually_ge_atTop 4,
    hper.eventually (eventually_poly_exp A (K + 4) (show 0 < μ / 8 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num)),
    hper.eventually (eventually_poly_exp (2 * (Real.exp δ + 1) * Real.exp (3 * L)) 4
      (show 0 < 13 / 8 * μ by positivity) (show (0 : ℝ) < 1 / 3 by norm_num)),
    hper.eventually (eventually_poly_exp 2 0 (show 0 < μ / 16 by positivity) (show (0 : ℝ) < 1 / 3 by norm_num))]
    with p box grow cov rare hb₂ hb₁ hP hP1 hP2 hP3 hP4 hP5
  have hP : 4 * (R₁ + s) + 8 + 2 * R + 4 ≤ (C.period p : ℕ) := hP
  set P : ℕ := (C.period p : ℕ) with hPdef
  set F : ℝ := Real.exp (μ / 4 * P) with hF
  have hF0 : 0 < F := Real.exp_pos _
  set ξ : ℝ := min 1 (Real.exp (-(μ / 8 * P)) / 3 / (4 + 3 * F)) with hξ
  have hξ0 : 0 < ξ := lt_min one_pos (by positivity)
  have hξ1 : ξ * (4 + 3 * F) ≤ Real.exp (-(μ / 8 * P)) / 3 := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  refine (box.and_eventually (grow.and (cov.and ((rare ξ hξ0).and (hb₂.and (hb₁.and (hr₁.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => tok.translate (v i)).and ((eventually_all.2 fun i => tok.reflection (v i)).and
      (((hden.const_mul_atTop hε₁).eventually_ge_atTop (k₀ : ℝ)).and
        (hden.eventually_ge_atTop (k₀ : ℝ))))))))))))).mono ?_
  rintro N ⟨⟨h, gr, calm⟩, ⟨r, hr, g1, g2⟩, cov, ⟨b, hb1, hb, hbε⟩, hb₂, hb₁, hrd, hβ, htr, hre, k1, k2⟩
  haveI := C.probability
  have lv : ∀ i, LawsAt C star' N p (v i) := fun i => ⟨htr i p, hre i p⟩
  set W := word C N p v f with hWdef
  have bW : W ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  set a : ℕ := ⌊κ * (P : ℝ)⌋₊ with ha
  have a1 : (a : ℝ) ≤ κ * P := Nat.floor_le (by positivity)
  have a2 : r₁ + 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  have p4 : (P : ℝ) ≤ 4 * ((P / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : P ≤ 4 * (P / 4) + 4)
  have p2 : (P : ℝ) ≤ 2 * ((P / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : P ≤ 2 * (P / 2) + 1)
  obtain ⟨q', hq'⟩ : ∃ q', P / 4 = a + 1 + q' := by
    refine Nat.exists_eq_add_of_le ?_
    have : ((a + 1 : ℕ) : ℝ) ≤ ((P / 4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, P / 2 = 2 * (a + 1) + d := Nat.exists_eq_add_of_le (by omega)
  have hq'' : ((P / 4 : ℕ) : ℝ) = a + 1 + q' := by exact_mod_cast hq'
  have hd' : ((P / 2 : ℕ) : ℝ) = 2 * (a + 1) + d := by exact_mod_cast hd
  have q1 : (1 / 4 - κ) * P - 3 ≤ q' := by linarith
  have d1 : (1 / 2 - 2 * κ) * P - 3 ≤ d := by linarith
  have hR : 2 * R + 4 ≤ (C.period p : ℕ) := by omega
  -- the comparison of the sectors
  set t : ℝ := Real.exp (-(7 / 16 * μ * P)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have t2 : t ^ 2 = Real.exp (-(7 / 8 * μ * P)) := by
    rw [ht, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have err := agree_error (C.period p) R K (a + 1) (P / 4) q' (by omega) (by omega) hδ hB₀ hu
  have err2 : (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * (P : ℝ) ^ (K + 4) * Real.exp (-(boxRate R δ * q')) ≤
      t ^ 2 / 2 := by
    have h2 : Real.exp (-(boxRate R δ * q')) ≤ Real.exp (3 * L) * (Real.exp (-(μ / 8 * P)) * Real.exp (-(7 / 8 * μ * P))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left q1 hL0.le
      rw [← hL, hμ]
      linarith
    have h3 : 0 ≤ 4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8 := by positivity
    calc _ ≤ (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * (P : ℝ) ^ (K + 4) *
          (Real.exp (3 * L) * (Real.exp (-(μ / 8 * P)) * Real.exp (-(7 / 8 * μ * P)))) := by gcongr
      _ = A * (P : ℝ) ^ (K + 4) * Real.exp (-(μ / 8 * P)) * t ^ 2 := by rw [hA, t2]; ring
      _ ≤ 1 / 2 * t ^ 2 := mul_le_mul_of_nonneg_right hP3 (sq_nonneg t)
      _ = _ := by ring
  -- the estimate at half the period
  have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W) := fun U V hUV =>
    reads_mirror (hrd p) U V fun e he => hUV e (ball_mono a2 he)
  have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ (P / 2)) a) (late C N p (P / 2) W) :=
    fun U V hUV => reads_translate (hrd p) (P / 2) U V fun e he => hUV e (ball_mono (by omega) he)
  have far := LocalSectors.graded_estimate (S := S N p) (G := G N p) (hG N p) cov hR hδ
    (fun j => ((S N p).sector j).graded_relax hR (fun i U hU => pos N p j R i U hU) hδ₀ hc hc1 hB₀ hφ small (gr j))
    bW hb1 hb hr (by omega) hd (by omega) rdA rdB ht0
    (fun i j H h1 h2 h3 => (((S N p).graded_agree hR (fun j i U hU => pos N p j R i U hU) hδ₀ hc hc1 hB₀ hφ small gr
      (by positivity) calm (sweeps R q') i j h1 h2 h3).trans err).trans err2)
    hbε (min_le_left _ _) (B := F) g1 g2
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, P / 2 = n₁ + 1 := ⟨P / 2 - 1, by omega⟩
  have hfar : ‖(wholeSector C N p).connected (n₁ + 1) W‖ ≤ B * Real.exp (-(μ / 4)) ^ n₁ := by
    rw [← hn₁]
    have x1 : (1 : ℝ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
    have m1 : 2 * F * ((Real.exp δ + (2 * (a + 1 : ℕ) + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) ≤
        Real.exp (-(μ / 8 * P)) / 3 := by
      have h1 : (2 * (a + 1 : ℕ) + 1 : ℝ) ^ 4 ≤ (P : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * (a + 1) + 1 ≤ P)) 4
      have h2 : Real.exp δ ≤ Real.exp δ * (P : ℝ) ^ 4 := le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ x1)
      have h3 : Real.exp (-(boxRate R δ * d)) ≤ Real.exp (3 * L) * Real.exp (-(2 * μ * P)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left d1 hL0.le
        rw [← hL, hμ]
        linarith
      have h4 : F * Real.exp (-(2 * μ * P)) = Real.exp (-(13 / 8 * μ * P)) * Real.exp (-(μ / 8 * P)) := by
        rw [hF, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ 2 * F * ((Real.exp δ * (P : ℝ) ^ 4 + (P : ℝ) ^ 4) * (Real.exp (3 * L) * Real.exp (-(2 * μ * P)))) := by gcongr
        _ = 2 * (Real.exp δ + 1) * Real.exp (3 * L) * (P : ℝ) ^ 4 * (F * Real.exp (-(2 * μ * P))) := by ring
        _ = 2 * (Real.exp δ + 1) * Real.exp (3 * L) * (P : ℝ) ^ 4 * Real.exp (-(13 / 8 * μ * P)) *
              Real.exp (-(μ / 8 * P)) := by rw [h4]; ring
        _ ≤ 1 / 3 * Real.exp (-(μ / 8 * P)) := mul_le_mul_of_nonneg_right hP4 (Real.exp_pos _).le
        _ = _ := by ring
    have m2 : 2 * t * F ≤ Real.exp (-(μ / 8 * P)) / 3 := by
      have h4 : t * F = Real.exp (-(μ / 16 * P)) * Real.exp (-(μ / 8 * P)) := by
        rw [ht, hF, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [pow_zero, mul_one] at hP5
      calc _ = 2 * Real.exp (-(μ / 16 * P)) * Real.exp (-(μ / 8 * P)) := by rw [mul_assoc, h4]; ring
        _ ≤ 1 / 3 * Real.exp (-(μ / 8 * P)) := mul_le_mul_of_nonneg_right hP5 (Real.exp_pos _).le
        _ = _ := by ring
    have e3 : Real.exp (-(μ / 8 * P)) ≤ Real.exp (-(μ / 4)) ^ n₁ := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : (2 : ℝ) * n₁ ≤ P := by exact_mod_cast (by omega : 2 * n₁ ≤ P)
      nlinarith
    calc _ ≤ Real.exp (-(μ / 8 * P)) := far.trans (by linarith)
      _ ≤ 1 * Real.exp (-(μ / 4)) ^ n₁ := by rw [one_mul]; exact e3
      _ ≤ _ := mul_le_mul_of_nonneg_right hB1 (by positivity)
  -- the estimate at distance one, and convexity
  have hnear : ‖(wholeSector C N p).connected 1 W‖ ≤ B := by
    rw [← connected_eq_smear reg (hβ p).le lv hf hin (s := 1) (by omega)]
    calc _ ≤ ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ‖star (C.smear N p v f) * C.smear N p v f‖ :=
          norm_sub_le _ _
      _ ≤ |b₂| + b₁ ^ 2 := by
          refine add_le_add (hb₂.trans (le_abs_self _)) ?_
          rw [norm_mul, norm_star, ← sq]
          exact pow_le_pow_left₀ (norm_nonneg _) hb₁ 2
      _ ≤ B := by rw [hB]; linarith
  obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  rw [connected_eq_smear reg (hβ p).le lv hf hin (s := j + 1) (by omega)]
  refine (connected_geom reg (hβ p).le hin (fun i => hk₀ i N p) (fun z hz => hε' z (subset_tsupport _ hz)) k1
    (by exact_mod_cast k2) (n := n₁) (by omega) (by linarith) (Real.exp_pos _) hnear hfar j (by omega)).trans ?_
  have : Real.exp (-(μ / 4)) ^ j = Real.exp (μ / 4) * Real.exp (-(μ / 4 * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this, ← mul_assoc]
  linarith

/-! ## Flux sectors -/

/-- **OPEN. The ultraviolet clause**, in either form. -/
def CoreGrowth (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  CoreSmooth C S ∨ ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → CoreSlow C S κ ε

/-- **For a group doubly covered by `SU(2)`: `LocalDecay` from the graded criterion in the flux sectors.** `δ` and `c` are those of
`FluxReach.ruleReached`; they depend on the group and its cover only. `GradedCore` and `CoreGrowth` are **open**. -/
theorem exists_localDecay_of_gradedFlux (d : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ C : WilsonFamily g, Upstream.Realizes C → GradedCore C (FluxReach.reachSectors C d δ c) →
      CoreGrowth C (FluxReach.reachSectors C d δ c) → PowerInsertions C → ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨δ, c, hδ, hc, hr⟩ := FluxReach.ruleReached d
  refine ⟨δ, c, hδ, hc, fun C real box grow ins => ?_⟩
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  have hG : ∀ N p, MeasurableSet (FluxReach.fluxCoreBy c C (d.coverAt δ) N p) := fun N p =>
    haveI := borel_configuration (g := g) (side C N p)
    (FluxReach.isOpen_sparseBy c (d.coverAt δ) _ _ _).measurableSet
  have pos : CorePositive C (FluxReach.reachSectors C d δ c) := corePositive_rule _ _
  have cov := coreCovered_of_reached (coreReached_of_rule (hr C))
  have rare := coreRare_of_power ins (FluxReach.powerRare_fluxCoreBy hc real.construction.1 even _ (d.roundAt hδ))
  rcases grow with smooth | slow
  · exact localDecay_of_gradedCore real hG pos box smooth cov rare
  · exact localDecay_of_gradedCore_slow real hG pos box slow cov rare

/-- **The strong goal for such a group, from one family** that realizes the published statement. For the published family
`PowerInsertions` is a theorem. The other two clauses are **open**. -/
theorem massGapStrongFor_of_gradedFlux (d : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧
    ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      GradedCore C (FluxReach.reachSectors C d δ c) → CoreGrowth C (FluxReach.reachSectors C d δ c) →
        PowerInsertions C → YangMillsMassGapStrongFor g := by
  obtain ⟨δ, c, hδ, hc, h⟩ := exists_localDecay_of_gradedFlux d
  exact ⟨δ, c, hδ, hc, fun B C hC box grow ins => ⟨B, C, hC.withMassGap (h C hC.upstream box grow ins)⟩⟩

/-- **The strong goal for `SO(3)`**, from the published theorem (not verified here). In `opens`, `GradedCore` and `CoreGrowth` are
**open**. `CoreBox`, `RuleReached` and `PowerRare` do not appear. -/
theorem SO3_massGapStrong_of_graded : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ (_ : UpstreamFullExistence)
    (_ : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C →
      GradedCore C (FluxReach.reachSectors C SO3.cover δ c) ∧ CoreGrowth C (FluxReach.reachSectors C SO3.cover δ c) ∧
        PowerInsertions C), YangMillsMassGapStrongFor SO3.group := by
  obtain ⟨δ, c, hδ, hc, h⟩ := massGapStrongFor_of_gradedFlux SO3.cover
  refine ⟨δ, c, hδ, hc, fun published opens => ?_⟩
  obtain ⟨B, C, hC⟩ := published SO3.group SO3.isSimple
  obtain ⟨box, grow, ins⟩ := opens B C hC
  exact h B C hC box grow ins

end YangMills.LocalBox

#print axioms YangMills.LocalBox.localDecay_of_gradedCore
#print axioms YangMills.LocalBox.localDecay_of_gradedCore_slow
#print axioms YangMills.LocalBox.exists_localDecay_of_gradedFlux
#print axioms YangMills.LocalBox.massGapStrongFor_of_gradedFlux
#print axioms YangMills.LocalBox.SO3_massGapStrong_of_graded
