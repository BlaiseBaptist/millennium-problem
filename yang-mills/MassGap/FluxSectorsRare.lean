import MassGap.FluxSectorsClean

/-! # Leaving the core is rarer than every power of the spacing

`powerRare_fluxCore` proves the clause `PowerRare` for the flux core of any compact cover, from
`WilsonRegularity` (`β` grows like a constant times `log (1/a)`) and even periods. `SO3.powerRare` is the case of
`SO(3)`, from the published statement.

If a window of `2L + 1` steps has more than `L / 100` bad cubes, it has more than `L / 2000` large
plaquettes, since a plaquette lies in at most 20 cubes as counted here. Chessboard estimates give each a factor
`a^c`, and the choice of its place in the window costs only a power of `L = (log₂ (1/a))²`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped Topology

variable {g : GaugeGroup}

/-! ## Counting -/

section Count
variable {l : ℕ+}

/-- The plaquettes in a window. -/
def windowPlaq (x : Site l) (r : ℕ) : Finset (Site l × Directions) :=
  ball x r ×ˢ univ

theorem card_windowPlaq (x : Site l) (r : ℕ) : #(windowPlaq x r) ≤ 6 * (2 * r + 1) ^ 4 := by
  classical
  have h6 : Fintype.card Directions = 6 := by decide
  rw [windowPlaq, card_product, card_univ, h6, mul_comm]
  exact Nat.mul_le_mul_left _ (card_ball x r)

theorem cdist_step (y : Site l) (k a : Axis) (b : ZMod l.val) :
    cdist ((y + Pi.single k 1 : Site l) a) b ≤ cdist (y a) b + 1 := by
  have h : cdist ((y + Pi.single k 1 : Site l) a) (y a) ≤ 1 := by
    by_cases hk : a = k
    · subst hk
      exact cdist_le_of_eq (m := 1) (by simp)
    · exact (cdist_le_of_eq (m := 0) (by simp [Pi.single_eq_of_ne hk])).trans (by simp)
  have := cdist_triangle ((y + Pi.single k 1 : Site l) a) (y a) b
  omega

theorem faces_window {c : Site l × Axis} {p : Site l × Directions} (hp : p ∈ faces c) {x : Site l} {r : ℕ}
    (hc : ∀ a, cdist (c.1 a) (x a) ≤ r) : p ∈ windowPlaq x (r + 1) := by
  simp only [windowPlaq, mem_product, mem_ball, mem_univ, and_true]
  intro a
  obtain ⟨-, -, h | ⟨k, -, -, -, h⟩⟩ := hp
  · rw [h]; exact (hc a).trans (Nat.le_succ r)
  · rw [h]; exact (cdist_step _ _ _ _).trans (Nat.succ_le_succ (hc a))

/-- A plaquette lies in at most 20 cubes. -/
theorem card_cubes (A : Finset (Site l × Axis)) (p : Site l × Directions) [DecidablePred fun c => p ∈ faces c] :
    #{c ∈ A | p ∈ faces c} ≤ 20 := by
  classical
  let F : Option Axis × Axis → Site l × Axis := fun q =>
    (p.1 - q.1.elim 0 fun k => Pi.single k 1, q.2)
  have h : {c ∈ A | p ∈ faces c} ⊆ univ.image F := by
    intro c hc
    obtain ⟨-, -, h | ⟨k, -, -, -, h⟩⟩ := (mem_filter.1 hc).2
    · exact mem_image.2 ⟨(none, c.2), mem_univ _, Prod.ext (by simp [F, h]) rfl⟩
    · exact mem_image.2 ⟨(some k, c.2), mem_univ _, Prod.ext (by simp [F, h]) rfl⟩
  exact (card_le_card h).trans (card_image_le.trans (by decide))

/-- Many bad cubes give many large plaquettes. -/
theorem many_large {κ : Cover g} {t : ℝ} {U : Configuration g l} {x : Site l} {L : ℕ}
    (hs : ∀ c : Site l × Axis, (∀ p ∈ faces c, pterm U p < t) → U ∈ clean κ c)
    {A : Finset (Site l × Axis)} (hA : ∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L) (hL : L < 100 * #A)
    (hbad : ∀ c ∈ A, U ∉ clean κ c) :
    ∃ S ∈ (windowPlaq x (L + 1)).powersetCard (L / 2000 + 1), ∀ p ∈ S, t ≤ pterm U p := by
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
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (s := A.image f) (n := L / 2000 + 1) (by omega)
  refine ⟨S, mem_powersetCard.2 ⟨fun p hp => ?_, hcard⟩, fun p hp => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS hp)
    exact faces_window (hf c hc) (hA c hc)
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 (hS hp)
    exact ht c hc

end Count

/-! ## The probability of a bad window -/

/-- Compactness, and near `1` is preserved by conjugation. -/
structure Cover.Round (κ : Cover g) : Prop where
  compact : CompactSpace κ.G
  one : (1 : κ.G) ∈ κ.near
  conj : ∀ a x, x ∈ κ.near → a * x * a⁻¹ ∈ κ.near

/-- **Bad windows are rare**, at fixed volume and coupling. -/
theorem sparse_compl_le (κ : Cover g) (r : κ.Round) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsHaarMeasure] : ∃ (t A : ℝ) (k : ℕ), 0 < t ∧ 0 < A ∧ ∀ β : ℝ, 1 ≤ β → ∀ (P D : ℕ+) (L : ℕ),
      Even (P * D).val → (wilsonLaw g (P * D) β haar).real (sparse κ P D L)ᶜ ≤
        ((P * D : ℕ+) : ℝ) ^ 4 *
          (6 * (2 * L + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t)))) ^ (L / 2000 + 1) := by
  classical
  haveI := r.compact
  obtain ⟨t, ht, hclean⟩ := clean_of_small κ r.one r.conj
  obtain ⟨A, k, hA, hlarge⟩ := large_field (g := g) haar
  refine ⟨t, A, k, ht, hA, fun β hβ P D L he => ?_⟩
  set q := A * β ^ k * Real.exp (-(β * t)) with hq
  have hq0 : 0 ≤ q := by positivity
  set n := L / 2000 + 1 with hn
  haveI : IsProbabilityMeasure (wilsonLaw g (P * D) β haar) :=
    Sanity.wilsonLaw_isProbability (P * D) β haar
  have h2 : 2 ≤ (P * D).val := by
    obtain ⟨m, hm⟩ := he; have := (P * D).pos; omega
  have hsub : (sparse κ P D L)ᶜ ⊆ ⋃ x ∈ (univ : Finset (Site (P * D))),
      ⋃ S ∈ (windowPlaq x (L + 1)).powersetCard n, {U | ∀ p ∈ S, t ≤ pterm U p} := by
    intro U hU
    simp only [sparse, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_exists, not_and] at hU
    obtain ⟨x, B, hB, hL, hbad⟩ := hU
    obtain ⟨S, hS, hS'⟩ := many_large (fun c => hclean _ h2 U c) hB hL hbad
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

/-! ## The limit -/

/-- `β^k e^{-βt}` is at most a constant times `e^{-βt/2}`. -/
theorem pow_exp_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, 0 < B ∧ ∀ β : ℝ, 0 ≤ β → β ^ k * Real.exp (-(β * t)) ≤ B * Real.exp (-(β * (t / 2))) := by
  refine ⟨(k.factorial : ℝ) * (2 / t) ^ k, by positivity, fun β hβ => ?_⟩
  have h := Real.pow_div_factorial_le_exp (β * (t / 2)) (by positivity) k
  rw [div_le_iff₀ (by positivity)] at h
  have e : Real.exp (-(β * t)) = Real.exp (-(β * (t / 2))) * Real.exp (-(β * (t / 2))) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : β ^ k ≤ (k.factorial : ℝ) * (2 / t) ^ k * Real.exp (β * (t / 2)) := by
    have : β ^ k = (2 / t) ^ k * (β * (t / 2)) ^ k := by rw [← mul_pow]; congr 1; field_simp
    rw [this]
    calc _ ≤ (2 / t) ^ k * (Real.exp (β * (t / 2)) * k.factorial) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  rw [e, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc _ ≤ (k.factorial : ℝ) * (2 / t) ^ k * Real.exp (β * (t / 2)) * Real.exp (-(β * (t / 2))) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc _ (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- The number of factors beats every power: here `x = log (1/a)`. -/
theorem window_limit {A t s : ℝ} (k m : ℕ) (hA : 0 < A) (ht : 0 < t) (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, ∀ (β : ℝ) (L : ℕ), s * x ≤ β → x ^ 2 / 4 ≤ L → (L : ℝ) ≤ 4 * x ^ 2 →
      Real.exp (m * x) * (6 * (2 * L + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t)))) ^ (L / 2000 + 1) ≤
        Real.exp (-x) := by
  obtain ⟨B, hB, hb⟩ := pow_exp_le k ht
  set γ := s * t / 4 with hγ
  have hγ0 : 0 < γ := by positivity
  set M := 6 * 11 ^ 4 * A * B with hM
  have l1 : Tendsto (fun x : ℝ => M * (x ^ 8 * Real.exp (-γ * x))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => γ * x) atTop atTop := tendsto_id.const_mul_atTop hγ0
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp h1).const_mul (M * (γ ^ 8)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp_apply]
    rw [mul_pow, neg_mul]; field_simp
  have l2 : Tendsto (fun x : ℝ => γ / 8000 * x ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
  filter_upwards [l1.eventually_le_const one_pos, l2.eventually_ge_atTop (m + 1 : ℝ), eventually_ge_atTop 1]
    with x h1 h2 h3 β L hβ hL hL'
  have hx : 0 < x := by linarith
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have base : 6 * (2 * (L : ℝ) + 3) ^ 4 * (A * β ^ k * Real.exp (-(β * t))) ≤ Real.exp (-(γ * x)) := by
    have e1 : (2 * (L : ℝ) + 3) ^ 4 ≤ (11 * x ^ 2) ^ 4 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have e2 : A * β ^ k * Real.exp (-(β * t)) ≤ A * B * Real.exp (-(2 * γ * x)) := by
      calc _ = A * (β ^ k * Real.exp (-(β * t))) := by ring
        _ ≤ A * (B * Real.exp (-(β * (t / 2)))) := mul_le_mul_of_nonneg_left (hb β hβ0) hA.le
        _ ≤ A * (B * Real.exp (-(2 * γ * x))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB.le) hA.le
          rw [hγ]; nlinarith [mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ t / 2)]
        _ = _ := by ring
    calc _ ≤ 6 * (11 * x ^ 2) ^ 4 * (A * B * Real.exp (-(2 * γ * x))) := by gcongr
      _ = M * (x ^ 8 * Real.exp (-γ * x)) * Real.exp (-(γ * x)) := by
        have : Real.exp (-(2 * γ * x)) = Real.exp (-γ * x) * Real.exp (-(γ * x)) := by
          rw [← Real.exp_add]; ring_nf
        rw [this, hM]; ring
      _ ≤ 1 * Real.exp (-(γ * x)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = _ := one_mul _
  have hn : (L : ℝ) / 2000 ≤ ((L / 2000 + 1 : ℕ) : ℝ) := by
    have : L ≤ 2000 * (L / 2000 + 1) := by omega
    have : (L : ℝ) ≤ 2000 * ((L / 2000 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc _ ≤ Real.exp (m * x) * Real.exp (-(γ * x)) ^ (L / 2000 + 1) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) base _) (Real.exp_pos _).le
    _ = Real.exp (m * x - ((L / 2000 + 1 : ℕ) : ℝ) * (γ * x)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        have q1 : x ^ 2 / 8000 ≤ ((L / 2000 + 1 : ℕ) : ℝ) := by linarith
        have q2 : x ^ 2 / 8000 * (γ * x) ≤ ((L / 2000 + 1 : ℕ) : ℝ) * (γ * x) :=
          mul_le_mul_of_nonneg_right q1 (by positivity)
        have q3 : ((m : ℝ) + 1) * x ≤ γ / 8000 * x ^ 2 * x := mul_le_mul_of_nonneg_right h2 hx.le
        nlinarith

/-- The window size against `log D`. -/
theorem log_window {D : ℕ} (hD : 8 ≤ D) :
    Real.log D ^ 2 / 4 ≤ ((Nat.log 2 D ^ 2 : ℕ) : ℝ) ∧ ((Nat.log 2 D ^ 2 : ℕ) : ℝ) ≤ 4 * Real.log D ^ 2 := by
  have hD0 : (0 : ℝ) < D := by positivity
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have h1 : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log D := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h2 : Real.log D ≤ ((Nat.log 2 D : ℝ) + 1) * Real.log 2 := by
    have := Real.log_le_log hD0 (by exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two D).le :
      (D : ℝ) ≤ 2 ^ (Nat.log 2 D + 1))
    rw [Real.log_pow] at this; push_cast at this; exact this
  have h3 : (1 : ℝ) ≤ Nat.log 2 D := by
    exact_mod_cast (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega : 2 ^ 1 ≤ D)
  have h0 : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  push_cast
  constructor
  · have : Real.log D / 2 ≤ Nat.log 2 D := by nlinarith
    nlinarith
  · have : (Nat.log 2 D : ℝ) ≤ 2 * Real.log D := by nlinarith
    nlinarith

/-- **`PowerRare` for the flux core**: at fixed period, the probability of leaving the core vanishes faster than
every power of the spacing. -/
theorem powerRare_fluxCore {C : WilsonFamily g} (reg : WilsonRegularity C)
    (even : ∀ p, Even (C.period p).val) (κ : Cover g) (r : κ.Round) : PowerRare C (fluxCore C κ) := by
  haveI := C.probability
  haveI := C.invariantHaar
  refine Eventually.of_forall fun p m => ?_
  obtain ⟨t, A, k, ht, hA, hbound⟩ := sparse_compl_le κ r C.haar
  obtain ⟨s, hs, hrun⟩ := reg.running
  have hD : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  have hlog := Real.tendsto_log_atTop.comp hD
  have hinv : Tendsto (fun N => ((C.period p : ℕ) : ℝ) ^ 4 * ((C.denominator N : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hD).const_mul (((C.period p : ℕ) : ℝ) ^ 4)
  refine squeeze_zero' (Eventually.of_forall fun N => ?_) ?_ hinv
  · haveI := borel_configuration (g := g) (side C N p)
    rw [offCore_eq C N p (G := fluxCore C κ N p) (isOpen_sparse κ _ _ _).measurableSet]
    exact mul_nonneg (by positivity) measureReal_nonneg
  filter_upwards [hlog.eventually (window_limit (s := s / 2) k (m + 4) hA ht (by positivity)),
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
  rw [offCore_eq C N p (G := fluxCore C κ N p) (isOpen_sparse κ _ _ _).measurableSet]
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

theorem DoubleCover.round (d : DoubleCover g) : d.toCover.Round where
  compact := compactSpace_image Sanity.SU2
  one := by
    change 0 < ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re
    simp
  conj := fun a x hx => by
    change 0 < ((a.val.val * x.val.val * star a.val.val).trace).re
    have hx' : 0 < (x.val.val.trace).re := hx
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp a.1.2, one_mul]
    exact hx'

/-- **`PowerRare` for `SO(3)`**, and every group with a double cover by `SU(2)`, for the published families. -/
theorem powerRare_of_realizes {C : WilsonFamily g} (real : Upstream.Realizes C) (d : DoubleCover g) :
    PowerRare C (fluxCore C d.toCover) := by
  refine powerRare_fluxCore real.construction.1 (fun p => ?_) _ d.round
  obtain ⟨_, tr, _⟩ := real
  exact even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))

/-- `localDecay_of_fluxSectors` without the clause `rare`. The other clauses are **open**. -/
theorem localDecay_of_fluxSectors' {C : WilsonFamily g} (d : DoubleCover g) (real : Upstream.Realizes C)
    (box : CoreBox C (fluxSectors C d.toCover)) (smooth : CoreSmooth C (fluxSectors C d.toCover))
    (reached : RuleReached C (fluxRule C d.toCover) (fluxCore C d.toCover))
    (insertions : PowerInsertions C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_fluxSectors d real box smooth reached insertions (powerRare_of_realizes real d)

/-- **The strong goal for `SO(3)`**, an actual group, without the clause `PowerRare`. `published` is the published
theorem, not verified here; `opens` is **open**. -/
theorem SO3.massGapStrong' (published : UpstreamFullExistence)
    (opens : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C →
      CoreBox C (fluxSectors C SO3.cover.toCover) ∧ CoreSmooth C (fluxSectors C SO3.cover.toCover) ∧
      RuleReached C (fluxRule C SO3.cover.toCover) (fluxCore C SO3.cover.toCover) ∧ PowerInsertions C) :
    YangMillsMassGapStrongFor SO3.group :=
  SO3.massGapStrong published fun B C h => by
    obtain ⟨h1, h2, h3, h4⟩ := opens B C h
    exact ⟨h1, h2, h3, h4, powerRare_of_realizes h.upstream _⟩

/-! ## A core of small fields

`RuleReached` asks for paths from every core configuration, and a clean cube may still have plaquettes far from `1`.
Here the core asks for plaquettes within `δ` of `1`, except in few cubes. The rule is as before. This core is
smaller, so `RuleReached` asks less, and `PowerRare` still holds. -/

/-- The cover with "near `1`" meaning trace above `2 - δ`. `DoubleCover.toCover` is the case `δ = 2`. -/
def DoubleCover.coverAt (d : DoubleCover g) (δ : ℝ) : Cover g :=
  { d.toCover with
    near := {x : Sanity.SU2.image | 2 - δ < x.val.val.trace.re}
    near_open := isOpen_lt continuous_const (Complex.continuous_re.comp
      ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)) }

theorem DoubleCover.roundAt (d : DoubleCover g) {δ : ℝ} (hδ : 0 < δ) : (d.coverAt δ).Round where
  compact := compactSpace_image Sanity.SU2
  one := by
    change 2 - δ < ((1 : Matrix (Fin 2) (Fin 2) ℂ).trace).re
    simp [hδ]
  conj := fun a x hx => by
    change 2 - δ < ((a.val.val * x.val.val * star a.val.val).trace).re
    have hx' : 2 - δ < (x.val.val.trace).re := hx
    rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp a.1.2, one_mul]
    exact hx'

/-- The core of small fields lies in the old core. -/
theorem fluxCore_small (C : WilsonFamily g) (d : DoubleCover g) {δ : ℝ} (hδ : δ ≤ 2) (N p : ℕ) :
    fluxCore C (d.coverAt δ) N p ⊆ fluxCore C d.toCover N p := fun U hU x A h1 h2 => by
  obtain ⟨c, hc, u, hu, hn⟩ := hU x A h1 h2
  refine ⟨c, hc, u, hu, fun q hq => ?_⟩
  have h : 2 - δ < ((coverPlaq u q : Sanity.SU2.image).val.val.trace).re := hn q hq
  change 0 < ((coverPlaq u q : Sanity.SU2.image).val.val.trace).re
  linarith

/-- The flux sectors with the core of small fields. -/
def smallSectors (C : WilsonFamily g) (d : DoubleCover g) (δ : ℝ) (N p : ℕ) : LocalSectors C N p :=
  (fluxRule C d.toCover N p).sectors (fluxCore C (d.coverAt δ) N p)

/-- **`LocalDecay` with a core of small fields.** `box`, `smooth`, `reached` and `insertions` are **open**. -/
theorem localDecay_of_small {C : WilsonFamily g} (d : DoubleCover g) {δ : ℝ} (hδ : 0 < δ)
    (real : Upstream.Realizes C) (box : CoreBox C (smallSectors C d δ)) (smooth : CoreSmooth C (smallSectors C d δ))
    (reached : RuleReached C (fluxRule C d.toCover) (fluxCore C (d.coverAt δ)))
    (insertions : PowerInsertions C) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  have even : ∀ p, Even (C.period p).val := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => even_iff_two_dvd.2 (dvd_trans (by norm_num) (tr.periodFour p))
  exact localDecay_of_core real (fun N p => haveI := borel_configuration (g := g) (side C N p)
    (isOpen_sparse (d.coverAt δ) _ _ _).measurableSet) box smooth (coreReached_of_rule reached)
    (coreRare_of_power insertions (powerRare_fluxCore real.construction.1 even _ (d.roundAt hδ)))

/-- **The strong goal for `SO(3)`, with a core of small fields.** `published` is the published theorem, not verified
here; `opens` is **open**. -/
theorem SO3.massGapStrong_small (published : UpstreamFullExistence)
    (opens : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C →
      ∃ δ : ℝ, 0 < δ ∧ CoreBox C (smallSectors C SO3.cover δ) ∧ CoreSmooth C (smallSectors C SO3.cover δ) ∧
      RuleReached C (fluxRule C SO3.cover.toCover) (fluxCore C (SO3.cover.coverAt δ)) ∧ PowerInsertions C) :
    YangMillsMassGapStrongFor SO3.group := by
  obtain ⟨B, C, hC⟩ := published SO3.group SO3.isSimple
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ := opens B C hC
  exact ⟨B, C, hC.withMassGap (localDecay_of_small SO3.cover hδ hC.upstream h1 h2 h3 h4)⟩

end YangMills.LocalBox

#print axioms YangMills.LocalBox.fluxCore_small
#print axioms YangMills.LocalBox.localDecay_of_small
#print axioms YangMills.LocalBox.SO3.massGapStrong_small
#print axioms YangMills.LocalBox.sparse_compl_le
#print axioms YangMills.LocalBox.powerRare_fluxCore
#print axioms YangMills.LocalBox.powerRare_of_realizes
#print axioms YangMills.LocalBox.localDecay_of_fluxSectors'
#print axioms YangMills.LocalBox.SO3.massGapStrong'
