import MassGap.FluxReachMain

/-! # The strong criterion for `SO(3)` without `RuleReached`

`PowerRare` holds for the core with any constant in place of `100` (`powerRare_fluxCoreBy`, the proof of
`FluxSectorsRare.lean` with the constant as a parameter). With `SO3_ruleReached` two of the clauses of the criterion are
theorems. `CoreBox`, `CoreSmooth` and the published existence theorem are hypotheses; `CoreBox` is **open**. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open MeasureTheory Filter Finset Function
open YangMills.LocalBox YangMills.Transfer
open scoped Topology

variable {g : GaugeGroup}

theorem isOpen_sparseBy (c₀ : ℕ) (κ : Cover g) (P D : ℕ+) (L : ℕ) : IsOpen (sparseBy c₀ κ P D L) := by
  have : sparseBy c₀ κ P D L = ⋂ (x : Site (P * D)) (A : Finset (Site (P * D) × Axis)),
      ⋂ (_ : ∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L), ⋂ (_ : L < c₀ * A.card),
        ⋃ c ∈ A, clean κ c := by ext; simp [sparseBy]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun A =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_biUnion fun c _ => isOpen_clean κ c

section Count
variable {l : ℕ+}

/-- Many bad cubes give many large plaquettes. -/
theorem many_large_by {κ : Cover g} {t : ℝ} {U : Configuration g l} {x : Site l} {L c₀ : ℕ} (h0 : 0 < c₀)
    (hs : ∀ c : Site l × Axis, (∀ p ∈ faces c, pterm U p < t) → U ∈ clean κ c)
    {A : Finset (Site l × Axis)} (hA : ∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L) (hL : L < c₀ * #A)
    (hbad : ∀ c ∈ A, U ∉ clean κ c) :
    ∃ S ∈ (windowPlaq x (L + 1)).powersetCard (L / (20 * c₀) + 1), ∀ p ∈ S, t ≤ pterm U p := by
  classical
  have h : ∀ c : Site l × Axis, c ∈ A → ∃ p : Site l × Directions, p ∈ faces c ∧ t ≤ pterm U p := fun c hc => by
    by_contra hn; push Not at hn
    exact hbad c hc (hs c hn)
  haveI : Nonempty (Site l × Directions) := ⟨(x, ⟨(0, 1), by decide⟩)⟩
  choose! f hf ht using h
  have h1 : #A ≤ 20 * #(A.image f) := card_le_mul_card_image _ _ fun p _ => by
    refine le_trans (card_le_card fun c hc => ?_) (card_cubes A p)
    obtain ⟨hc, he⟩ := mem_filter.1 hc
    exact mem_filter.2 ⟨hc, he ▸ hf c hc⟩
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := A.image f) (n := L / (20 * c₀) + 1) (by
    refine Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by omega)).2 (hL.trans_le ?_))
    calc c₀ * #A ≤ c₀ * (20 * #(A.image f)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring)
  refine ⟨S, mem_powersetCard.2 ⟨fun p hp => ?_, hcard⟩, fun p hp => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS hp)
    exact faces_window (hf c hc) (hA c hc)
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS hp)
    exact ht c hc

end Count

/-- **Bad windows are rare**, at fixed volume and coupling. -/
theorem sparseBy_compl_le {c₀ : ℕ} (h0 : 0 < c₀) (κ : Cover g) (r : κ.Round) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] : ∃ (t A : ℝ) (k : ℕ), 0 < t ∧ 0 < A ∧ ∀ β : ℝ, 1 ≤ β → ∀ (P D : ℕ+) (L : ℕ),
      Even (P * D).val → (wilsonLaw g (P * D) β haar).real (sparseBy c₀ κ P D L)ᶜ ≤
        ((P * D : ℕ+) : ℝ) ^ 4 *
          (6 * (2 * L + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t)))) ^ (L / (20 * c₀) + 1) := by
  classical
  haveI := r.compact
  obtain ⟨t, ht, hclean⟩ := clean_of_small κ r.one r.conj
  obtain ⟨A, k, hA, hlarge⟩ := large_field (g := g) haar
  refine ⟨t, A, k, ht, hA, fun β hβ P D L he => ?_⟩
  set q := A * β ^ k * Real.exp (-(β * t)) with hq
  have hq0 : 0 ≤ q := by positivity
  set n := L / (20 * c₀) + 1 with hn
  haveI : IsProbabilityMeasure (wilsonLaw g (P * D) β haar) :=
    Sanity.wilsonLaw_isProbability (P * D) β haar
  have h2 : 2 ≤ (P * D).val := by
    obtain ⟨m, hm⟩ := he; have := (P * D).pos; omega
  have hsub : (sparseBy c₀ κ P D L)ᶜ ⊆ ⋃ x ∈ (univ : Finset (Site (P * D))),
      ⋃ S ∈ (windowPlaq x (L + 1)).powersetCard n, {U | ∀ p ∈ S, t ≤ pterm U p} := by
    intro U hU
    simp only [sparseBy, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_exists, not_and] at hU
    obtain ⟨x, B, hB, hL, hbad⟩ := hU
    obtain ⟨S, hS, hS'⟩ := many_large_by h0 (fun c => hclean _ h2 U c) hB hL hbad
    exact Set.mem_iUnion₂.2 ⟨x, mem_univ _, Set.mem_iUnion₂.2 ⟨S, hS, hS'⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hx : ∀ x ∈ (univ : Finset (Site (P * D))), (wilsonLaw g (P * D) β haar).real
      (⋃ S ∈ (windowPlaq x (L + 1)).powersetCard n, {U | ∀ p ∈ S, t ≤ pterm U p}) ≤
        (6 * (2 * L + 3) ^ 4 * q) ^ n := fun x _ => by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (sum_le_sum fun S hS => hlarge β hβ (P * D) he S t).trans ?_
    rw [sum_congr rfl fun S hS => by rw [(mem_powersetCard.1 hS).2], sum_const, card_powersetCard, nsmul_eq_mul]
    change _ * q ^ n ≤ _
    rw [mul_pow _ q n]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
    have h3 : (windowPlaq x (L + 1)).card.choose n ≤ (6 * (2 * (L + 1) + 1) ^ 4) ^ n :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_windowPlaq x (L + 1)) _)
    refine (Nat.cast_le.2 h3).trans (le_of_eq ?_)
    push_cast; ring
  refine (sum_le_sum hx).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul, card_site]

/-- `window_limit` with fewer factors: take the power `c₀`. -/
theorem window_limit_by {c₀ : ℕ} (h0 : 0 < c₀) {A t s : ℝ} (k m : ℕ) (hA : 0 < A) (ht : 0 < t) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, ∀ (β : ℝ) (L : ℕ), s * x ≤ β → x ^ 2 / 4 ≤ L → (L : ℝ) ≤ 4 * x ^ 2 →
      Real.exp (m * x) * (6 * (2 * L + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t)))) ^ (L / (20 * c₀) + 1) ≤
        Real.exp (-x) := by
  filter_upwards [window_limit k (c₀ * m + c₀) hA ht hs, eventually_ge_atTop 0] with x hx hx0 β L h1 h2 h3
  have h := hx β L h1 h2 h3
  have hβ : 0 ≤ β := le_trans (by positivity) h1
  obtain ⟨b, hb⟩ : ∃ b, b = 6 * (2 * (L : ℝ) + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t))) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  rw [← hb] at h ⊢
  have he : 1 ≤ Real.exp (((c₀ * m + c₀ : ℕ) : ℝ) * x) := Real.one_le_exp (by positivity)
  have hbN : b ^ (L / 2000 + 1) ≤ 1 := by
    have h4 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [pow_nonneg hb0 (L / 2000 + 1)]
  have hb1 : b ≤ 1 := by
    by_contra hn
    exact absurd hbN (not_le.2 (one_lt_pow₀ (not_le.1 hn) (Nat.succ_ne_zero _)))
  have hn : L / 2000 + 1 ≤ (L / (20 * c₀) + 1) * c₀ := by
    have h5 := Nat.lt_mul_div_succ L (by omega : 0 < 20 * c₀)
    have h6 : 20 * c₀ * (L / (20 * c₀) + 1) = 20 * ((L / (20 * c₀) + 1) * c₀) := by ring
    rw [h6] at h5; omega
  refine le_of_pow_le_pow_left₀ h0.ne' (Real.exp_pos _).le ?_
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  have h7 := pow_le_pow_of_le_one hb0 hb1 hn
  have h8 : Real.exp (((c₀ * m + c₀ : ℕ) : ℝ) * x) = Real.exp (c₀ * (m * x)) * Real.exp (c₀ * x) := by
    rw [← Real.exp_add]; push_cast; ring_nf
  have h9 : Real.exp (c₀ * -x) * Real.exp (c₀ * x) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [h8] at h
  have h10 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h11 := Real.exp_pos (c₀ * x)
  have h12 : Real.exp (c₀ * (m * x)) * b ^ (L / 2000 + 1) * Real.exp (c₀ * x) ≤ 1 := by
    calc _ = Real.exp (c₀ * (m * x)) * Real.exp (c₀ * x) * b ^ (L / 2000 + 1) := by ring
      _ ≤ 1 := h.trans h10
  have h13 : Real.exp (c₀ * (m * x)) * b ^ (L / 2000 + 1) ≤ Real.exp (c₀ * -x) := by
    rw [← mul_le_mul_iff_of_pos_right h11, h9]; exact h12
  exact (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans h13

/-- **`PowerRare` for the flux core**: at fixed period, the probability of leaving the core vanishes faster than
every power of the spacing. -/
theorem powerRare_fluxCoreBy {c₀ : ℕ} (h0 : 0 < c₀) {C : WilsonFamily g} (reg : WilsonRegularity C)
    (even : ∀ p, Even (C.period p).val) (κ : Cover g) (r : κ.Round) : PowerRare C (fluxCoreBy c₀ C κ) := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine Eventually.of_forall fun p m => ?_
  obtain ⟨t, A, k, ht, hA, hbound⟩ := sparseBy_compl_le h0 κ r C.haar
  obtain ⟨s, hs, hrun⟩ := reg.running
  have hD : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hlog := Real.tendsto_log_atTop.comp hD
  have hinv : Tendsto (fun N => ((C.period p : ℕ) : ℝ) ^ 4 * ((C.denominator N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hD).const_mul (((C.period p : ℕ) : ℝ) ^ 4)
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hinv
  · haveI := borel_configuration (g := g) (side C N p)
    rw [offCore_eq C N p (G := fluxCoreBy c₀ C κ N p) (isOpen_sparseBy c₀ κ _ _ _).measurableSet]
    exact mul_nonneg (by positivity) measureReal_nonneg
  filter_upwards [hlog.eventually (window_limit_by h0 (s := s / 2) k (m + 4) hA ht (by positivity)),
    hrun (s / 2) (by positivity), hlog.eventually_ge_atTop (2 / s), hD.eventually_ge_atTop 8,
    hlog.eventually_gt_atTop 0] with N h1 h2 h3 h4 h5
  set D : ℝ := ((C.denominator N : ℕ) : ℝ) with hDd
  have h5' : 0 < Real.log D := h5
  have h3' : 2 / s ≤ Real.log D := h3
  have hD0 : 0 < D := by linarith
  have hβ : s / 2 * Real.log D ≤ C.beta N p := by
    have h := h2 p
    have hm : (C.mesh N)⁻¹ = D := inv_inv _
    rw [hm] at h
    have := (abs_lt.1 h).1
    have h6 : s / 2 < C.beta N p / Real.log D := by linarith
    exact ((lt_div_iff₀ h5').1 h6).le
  have hβ1 : 1 ≤ C.beta N p := by
    refine le_trans ?_ hβ
    rw [div_le_iff₀ hs] at h3'; linarith
  have h8 : ((8 : ℕ) : ℝ) ≤ ((C.denominator N : ℕ) : ℝ) := by rw [Nat.cast_ofNat]; exact h4
  have hw := log_window (D := (C.denominator N : ℕ)) (Nat.cast_le.1 h8)
  have hev : Even (C.period p * C.denominator N).val := by
    rw [PNat.mul_coe]; exact (even p).mul_right _
  have hb := hbound _ hβ1 (C.period p) (C.denominator N) (Nat.log 2 (C.denominator N) ^ 2) hev
  have hl := h1 (C.beta N p) (Nat.log 2 (C.denominator N) ^ 2) hβ hw.1 hw.2
  haveI := borel_configuration (g := g) (side C N p)
  rw [offCore_eq C N p (G := fluxCoreBy c₀ C κ N p) (isOpen_sparseBy c₀ κ _ _ _).measurableSet]
  have hexp : Real.exp (((m + 4 : ℕ) : ℝ) * Real.log D) = D ^ (m + 4) := by
    rw [Real.exp_nat_mul, Real.exp_log hD0]
  have hinv' : Real.exp (-Real.log D) = D⁻¹ := by rw [Real.exp_neg, Real.exp_log hD0]
  have hl' : Real.exp (((m + 4 : ℕ) : ℝ) * Real.log D) * _ ≤ Real.exp (-Real.log D) := hl
  rw [hexp, hinv'] at hl'
  have hside : (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = ((C.period p : ℕ) : ℝ) * D := by
    rw [PNat.mul_coe]; push_cast; rfl
  rw [hside] at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  calc _ = ((C.period p : ℕ) : ℝ) ^ 4 * (D ^ (m + 4) * _) := by rw [mul_pow, pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl' (by positivity)

/-! ## `SO(3)` -/

/-- The flux sectors with the core of small fields and the constant `c`. -/
def reachSectors (C : WilsonFamily g) (d : DoubleCover g) (δ : ℝ) (c : ℕ) (N p : ℕ) : LocalSectors C N p :=
  (fluxRule C d.toCover N p).sectors (fluxCoreBy c C (d.coverAt δ) N p)

/-- **The strong goal for `SO(3)` without the clauses `RuleReached` and `PowerRare`.** `published` is the published
theorem, not verified here. In `opens`, `CoreBox` is **open**. -/
theorem SO3_massGapStrong : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ (_ : UpstreamFullExistence)
    (_ : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C →
      CoreBox C (reachSectors C SO3.cover δ c) ∧ CoreSmooth C (reachSectors C SO3.cover δ c) ∧ PowerInsertions C),
    YangMillsMassGapStrongFor SO3.group := by
  obtain ⟨δ, c, hδ, hc, hr⟩ := SO3_ruleReached
  refine ⟨δ, c, hδ, hc, fun published opens => ?_⟩
  obtain ⟨B, C, hC⟩ := published SO3.group SO3.isSimple
  obtain ⟨box, smooth, ins⟩ := opens B C hC
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := hC.upstream
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  exact ⟨B, C, hC.withMassGap (localDecay_of_core hC.upstream (fun N p => haveI := borel_configuration (g := SO3.group) (side C N p)
    (isOpen_sparseBy c (SO3.cover.coverAt δ) _ _ _).measurableSet) box smooth (coreReached_of_rule (hr C))
    (coreRare_of_power ins (powerRare_fluxCoreBy hc hC.upstream.construction.1 even _ (SO3.cover.roundAt hδ))))⟩

end YangMills.FluxReach

#print axioms YangMills.FluxReach.powerRare_fluxCoreBy
#print axioms YangMills.FluxReach.SO3_massGapStrong
