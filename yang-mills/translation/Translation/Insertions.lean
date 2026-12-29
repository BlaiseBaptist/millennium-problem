import YangMills.PerturbativeMatching.NativeLattice
import MassGap.FluxSectors

/-! # The published insertions are at most a power of the inverse spacing

`powerInsertions` proves the clause `PowerInsertions` of `MassGap/FluxSectors.lean` for every family with the
published properties `YM.Family.Makes`, for any gauge group.

An insertion is `a^(-d)` times a fixed polynomial in the link entries, applied to coefficients that are rescaled by
`threshold⁻¹` and pulled back from the reference level to the cutoff. The polynomial is bounded by compactness
(`evaluate_le`), `threshold⁻¹` by a constant times `1/a` (`threshold_inv_le`), and the pull-back by `1/a`, because
each step costs at most its block size (`columns_le`, `pull_le`). The exponents are generous. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.PublishedInsertions
open Filter Finset PerturbativeMatching YM.Labels YM.RG YM.Source

variable {G : YM.Gauge}

/-- The coefficients of a section, bounded for all configurations at once. -/
theorem evaluate_le {d : ℕ} {F : Frame G d} (S : SectionData F) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (c : F.Coeff) (U : YM.Wilson.CoverConfig G), ‖S.evaluate c U‖ ≤ B * ∑ i, ‖c i‖ := by
  classical
  have h : ∀ i : F.Index, ∃ B : ℝ, ∀ U : YM.Wilson.CoverConfig G,
      ‖S.evaluate (Pi.single i 1) U‖ ≤ B := fun i => by
    haveI : CompactSpace (YM.Wilson.CoverConfig G) := Pi.compactSpace
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
      (S.continuous_evaluate (Pi.single i 1)).continuousOn
    exact ⟨B, fun U => hB U (Set.mem_univ U)⟩
  choose B hB using h
  refine ⟨∑ i, |B i|, sum_nonneg fun _ _ => abs_nonneg _, fun c U => ?_⟩
  have e : S.evaluate c U = ∑ i, c i * S.evaluate (Pi.single i 1) U := by
    let L : F.Coeff →ₗ[ℂ] ℂ := (LinearMap.proj U).comp S.eval_linear.mk'
    change L c = ∑ i, c i * L (Pi.single i 1)
    conv_lhs => rw [show c = ∑ i, c i • (Pi.single i (1 : ℂ) : F.Coeff) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [e, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (((hB i U).trans (le_abs_self _)).trans
    (single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) hi)) (norm_nonneg _)

/-! ## The scales -/

theorem one_le_den (S : YM.Schedule) (N : ℕ) : (1 : ℝ) ≤ ((S.denominator N).val : ℝ) := by
  exact_mod_cast (S.denominator N).pos

theorem scale_le (S : YM.Schedule) (N : ℕ) : 0 ≤ S.scale N ∧ S.scale N ≤ ((S.denominator N).val : ℝ) := by
  have h := one_le_den S N
  have e : S.scale N = Real.log ((S.denominator N).val : ℝ) := by
    simp only [YM.Schedule.scale, YM.Schedule.a, inv_inv]
  rw [e]
  exact ⟨Real.log_nonneg h, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩

/-- The field cutoff is not smaller than a constant times the spacing. -/
theorem threshold_inv_le (L : Levels G) : ∃ A : ℝ, 1 ≤ A ∧ ∀ N, 0 ≤ (L.clock.threshold N)⁻¹ ∧
    (L.clock.threshold N)⁻¹ ≤ A * ((L.S.denominator N).val : ℝ) := by
  refine ⟨1 + |L.clock.bar| + |G.slopeConstant|, by
    linarith [abs_nonneg L.clock.bar, abs_nonneg G.slopeConstant], fun N => ?_⟩
  have hD := one_le_den L.S N
  set D : ℝ := ((L.S.denominator N).val : ℝ)
  have hb : 1 < L.clock.hatBeta N := L.fits.delayed N
  have hs : 0 < Real.sqrt (L.clock.hatBeta N) := Real.sqrt_pos.2 (by linarith)
  have hc : 0 < L.clock.hatCoupling N := inv_pos.2 hs
  have hm : 1 ≤ L.clock.monitor N := Real.one_le_exp (sq_nonneg _)
  have ht : L.clock.hatCoupling N ≤ L.clock.threshold N := le_mul_of_one_le_right hc.le hm
  refine ⟨inv_nonneg.2 (hc.le.trans ht), ?_⟩
  have h1 : (L.clock.threshold N)⁻¹ ≤ Real.sqrt (L.clock.hatBeta N) := by
    have := inv_anti₀ hc ht
    rwa [YM.RG.Calendar.hatCoupling, inv_inv] at this
  have h2 : Real.sqrt (L.clock.hatBeta N) ≤ L.clock.hatBeta N := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h3 : L.clock.hatBeta N ≤ |L.clock.bar| + |G.slopeConstant| * D := by
    obtain ⟨p, q⟩ := scale_le L.S N
    refine add_le_add (le_abs_self _) ?_
    calc G.slopeConstant * L.S.scale N ≤ |G.slopeConstant| * L.S.scale N :=
          mul_le_mul_of_nonneg_right (le_abs_self _) p
      _ ≤ _ := mul_le_mul_of_nonneg_left q (abs_nonneg _)
  nlinarith [abs_nonneg L.clock.bar]

/-- One step costs at most its block size. -/
theorem columns_le (L : Levels G) (m : ℕ) : (L.params (m + 1)).columns ≤ ((L.S.block m).val : ℝ) := by
  have hblock : (3 : ℝ) ≤ ((L.S.block m).val : ℝ) := by exact_mod_cast L.S.block_large m
  have hlog : 0 < Real.log ((L.S.block m).val : ℝ) := Real.log_pos (by linarith)
  have h := L.fits.logCost m
  simp only at h
  set q := L.clock.params (m + 1)
  have hc := q.columns_ge
  have hr : 0 < q.clip.relaxation := by
    have := q.slow_selector; have := q.width_pos
    by_contra hn
    nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hn)) q.width_pos.le]
  have hw := inv_pos.2 q.width_pos
  have hJ : (((L.clock.J (m + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 := by
    have : (4 : ℝ) ≤ ((L.clock.J (m + 1) : ℕ) : ℝ) := by exact_mod_cast L.clock.adm (m + 1)
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have h2 := (div_le_iff₀ hlog).1 (h.trans hJ)
  rw [one_mul] at h2
  have h3 := (Real.log_le_log_iff (by linarith [q.paths_pos, q.price_pos]) (by linarith)).1 h2
  change q.columns ≤ _
  linarith [q.paths_pos, q.price_pos]

/-- The coefficients at level `r + j` against those at level `r`. -/
theorem pull_le {d : ℕ} {F : Frame G d} {H : History G} {N p : ℕ} {T : TransferData F H N p} {A : Hol G}
    {S : SectionData F} {r : ℕ} (h : T.Based A S r) (w : F.Coeff) (j : ℕ) (hj : r + j ≤ N) :
    F.coeffSize (T.entries (r + j) w).x ≤ ((H.S.denominator (r + j)).val : ℝ) * F.coeffSize (T.entries r w).x := by
  have h0 : ∀ m, 0 ≤ F.coeffSize (T.entries m w).x := fun m => sum_nonneg fun _ _ => norm_nonneg _
  induction j with
  | zero => exact le_mul_of_one_le_left (h0 r) (one_le_den H.S r)
  | succ j ih =>
    have h1 := h.back (r + j) (Nat.le_add_right r j) (by omega) w
    have h2 := ih (by omega)
    have h3 := columns_le H.levels (r + j)
    have hD : ((H.S.denominator (r + (j + 1))).val : ℝ) =
        ((H.S.denominator (r + j)).val : ℝ) * ((H.S.block (r + j)).val : ℝ) := by
      rw [← add_assoc, YM.Schedule.denominator, PNat.mul_coe, Nat.cast_mul]
    calc F.coeffSize (T.entries (r + (j + 1)) w).x
        ≤ (H.levels.params (r + j + 1)).columns * F.coeffSize (T.entries (r + j) w).x := h1
      _ ≤ ((H.S.block (r + j)).val : ℝ) *
          (((H.S.denominator (r + j)).val : ℝ) * F.coeffSize (T.entries r w).x) :=
        mul_le_mul h3 h2 (h0 _) (by positivity)
      _ = _ := by rw [hD]; ring

/-! ## The insertions -/

/-- **The published insertions are at most a power of the inverse spacing**, uniformly in the period, the site
and the configuration. -/
theorem insertion_le (C : YM.Family G) (h : C.Makes) (d : ℕ) (v : C.label d) :
    ∃ (A : ℝ) (k : ℕ), ∀ N, C.ref d ≤ N → ∀ p (x : YM.Lattice.Site (C.side N p)) U,
      ‖C.O N p v x U‖ ≤ A * ((C.S.denominator N).val : ℝ) ^ k := by
  let F := C.labels.level d
  obtain ⟨B, hB0, hB⟩ := evaluate_le (C.localSection d)
  obtain ⟨A, hA1, hA⟩ := threshold_inv_le C.path.levels
  let m := ∑ i, (F.grades i).2
  refine ⟨B * (A ^ m * F.coeffSize v), d + (m + 1), fun N hN p x U => ?_⟩
  have hD := one_le_den C.S N
  set D : ℝ := ((C.S.denominator N).val : ℝ) with hDd
  set w := (C.factory d N p).terminal.symm v with hw
  have hb := h.calibrated d N p hN
  have hsize : F.coeffSize w ≤ D * F.coeffSize v := by
    have := pull_le hb w (N - C.ref d) (by omega)
    rw [Nat.add_sub_cancel' hN, hb.bare_coord, hb.reads, hw, LinearEquiv.apply_symm_apply] at this
    exact this
  obtain ⟨ht0, ht⟩ := hA N
  set s := (C.path.levels.clock.threshold N)⁻¹ with hs
  have hAD : 1 ≤ A * D := one_le_mul_of_one_le_of_one_le hA1 hD
  have hscaled : ∑ i, ‖F.scaled s w i‖ ≤ (A * D) ^ m * F.coeffSize w := by
    rw [Frame.coeffSize, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Frame.scaled_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (pow_le_pow_left₀ ht0 ht _).trans (pow_le_pow_right₀ hAD
      (single_le_sum (f := fun i => (F.grades i).2) (fun _ _ => Nat.zero_le _) (mem_univ i)))
  have ha : ‖((C.S.a N : ℂ) ^ d)⁻¹‖ = D ^ d := by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (C.S.a_pos N).le, ← inv_pow]
    simp only [YM.Schedule.a, inv_inv]; rfl
  have e : C.O N p v x U = ((C.S.a N : ℂ) ^ d)⁻¹ *
      (C.localSection d).evaluate (F.scaled s w) (YM.Lattice.expandAt x U) := rfl
  rw [e, norm_mul, ha]
  calc D ^ d * ‖(C.localSection d).evaluate (F.scaled s w) (YM.Lattice.expandAt x U)‖
      ≤ D ^ d * (B * ((A * D) ^ m * (D * F.coeffSize v))) := by
        refine mul_le_mul_of_nonneg_left ((hB _ _).trans (mul_le_mul_of_nonneg_left
          (hscaled.trans (mul_le_mul_of_nonneg_left hsize (by positivity))) hB0)) (by positivity)
    _ = _ := by rw [mul_pow, pow_add, pow_add, pow_one]; ring

/-- **`PowerInsertions` for every family of the published kind.** -/
theorem powerInsertions {g : GaugeGroup} (C : YM.Family g.core) (h : C.Makes) :
    LocalBox.PowerInsertions (wilsonFamily C) := by
  rintro ⟨d, v⟩
  obtain ⟨A, k, hA⟩ := insertion_le C h d v
  refine ⟨A, k, ?_⟩
  filter_upwards [eventually_ge_atTop (C.ref d)] with N hN p x U
  exact hA N hN p x U

end YangMills.PublishedInsertions

#print axioms YangMills.PublishedInsertions.powerInsertions
