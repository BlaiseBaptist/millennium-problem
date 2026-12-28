import MassGap.AnyUnitTiles
import MassGap.GradedFlux

/-! # The graded criterion in the flux sectors, with no unit of length

**The mass gap is not proved.** `CoreAnyUnit` is `GradedCore` for a torus divided into any number `Q` of cells in each direction, with `a * P ≤ Q ≤ P`.
`Q` may depend on the period and the spacing, and need not divide the period. It is **open**. The sectors, the core, and `CoreSlow` are the old ones,
in the units of the family.

* `coreAnyUnit_of_gradedCore`: the old clause is the case `Q = P`;
* `localDecay_of_coreAnyUnit`: `LocalDecay` from `CoreAnyUnit` and `CoreSlow`. The proof is that of `localDecay_of_gradedCore_slow`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped ComplexConjugate InnerProductSpace Topology

variable {g : GaugeGroup}

/-- **OPEN for every group at weak coupling. The graded criterion for several sectors, in cells of any size** up to a fixed physical one, `1 / a` units.
The constants come before the period and the spacing. The number of cells may depend on both. -/
def CoreAnyUnit (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) : Prop :=
  ∃ (R : ℕ) (δ c₀ B φ₀ a : ℝ) (K : ℕ), 0 < δ ∧ 0 ≤ c₀ ∧ c₀ < 1 ∧ 0 < B ∧ 0 ≤ φ₀ ∧ 0 < a ∧ amplify R c₀ * B * φ₀ ≤ δ ∧
    ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop, ∃ Q : ℕ+, a * (C.period p : ℕ) ≤ (Q : ℕ) ∧ (Q : ℕ) ≤ (C.period p : ℕ) ∧
      ∃ h : (S N p).J → Site Q → Configuration g (side C N p) → ℝ,
        (∀ j, ((S N p).sector j).GradedIn Q R δ c₀ B φ₀ (h j)) ∧ (S N p).CalmIn Q h ((Q : ℕ) / 4) (K * ((Q : ℕ) : ℝ) ^ K)

theorem coreAnyUnit_of_gradedCore {C : WilsonFamily g} {S : ∀ N p, LocalSectors C N p} (h : GradedCore C S) : CoreAnyUnit C S := by
  obtain ⟨R, δ, c₀, B, φ₀, K, hδ, hc, hc1, hB, hφ, small, h⟩ := h
  refine ⟨R, δ, c₀, B, φ₀, 1, K, hδ, hc, hc1, hB, hφ, one_pos, small, h.mono fun p hp => hp.mono fun N hN => ?_⟩
  obtain ⟨h, gr, calm⟩ := hN
  exact ⟨C.period p, (one_mul _).le, le_rfl, h, fun j => (gradedIn_self _ _ _ _ _ _ _).2 (gr j), (calmIn_self _ _ _ _).2 calm⟩

set_option maxHeartbeats 800000 in
/-- **`LocalDecay` from the graded criterion in any unit and the weak ultraviolet clause.** `box` and `grow` are **open**. The other hypotheses are
theorems for the flux sectors (`FluxCover`). -/
theorem localDecay_of_coreAnyUnit {C : WilsonFamily g} (real : Upstream.Realizes C)
    {S : ∀ N p, LocalSectors C N p} {G : ∀ N p, Set (Configuration g (side C N p))}
    (hG : ∀ N p, MeasurableSet (G N p)) (tiled : ∀ N p (Q : ℕ+), (Q : ℕ) ≤ (C.period p : ℕ) → (S N p).Tiled Q)
    (pos : ∀ N p (Q : ℕ+) j (Y : Finset (Site Q)) (U : Configuration g (side C N p)), 0 < ((S N p).sector j).density U →
      0 < ∫ W, ((S N p).sector j).density (glue (tile (C.period p) (C.denominator N) Q) Y U W) ∂(Measure.pi fun _ => C.haar))
    (box : CoreAnyUnit C S)
    (grow : ∃ κ : ℝ, 0 < κ ∧ κ < 1 / 4 ∧ ∀ ε : ℝ, 0 < ε → CoreSlow C S κ ε)
    (covered : CoreCovered C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.LocalDecay m := by
  obtain ⟨R, δ₀, c₀, B₀, φ₀, α, K, hδ₀, hc, hc1, hB₀, hφ, hα, small, box⟩ := box
  obtain ⟨κ, hκ, hκ4, grow⟩ := grow
  set δ := healRate δ₀ c₀ with hδdef
  have hδ : 0 < δ := healRate_pos hδ₀ hc1
  have hu : 0 ≤ 1 / (1 - c₀) := div_nonneg zero_le_one (by linarith)
  set L := boxRate R δ with hL
  have hL0 : 0 < L := boxRate_pos R hδ
  set μ := L * (1 / 4 - κ) with hμ
  have hμ0 : 0 < μ := mul_pos hL0 (by linarith)
  set ρ := μ / 4 * α with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨ρ, hρ0, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  have even := Ultra.even_period real
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  have hin : Inside f R₁ := fun z hz => hR₁ z (subset_tsupport _ hz)
  obtain ⟨ε₁, hε₁, hε'⟩ := exists_time_pos hf
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  obtain ⟨r₁, hr₁⟩ := word_reads reg v f
  obtain ⟨b₂, hb₂⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  obtain ⟨b₁, hb₁⟩ := exists_uniform_smear_bound real v f
  set B : ℝ := 1 + |b₂| + b₁ ^ 2 with hB
  have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg b₂, sq_nonneg b₁]
  refine ⟨B * Real.exp ρ, fun s hs η hη => ?_⟩
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  set A : ℝ := (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * Real.exp (3 * L) with hA
  -- what is asked of the number of cells
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 ((((((eventually_ge_atTop ((2 * R + 4 : ℕ) : ℝ)).and
    (tendsto_id.const_mul_atTop (show 0 < 1 / 4 - κ by linarith) |>.eventually_ge_atTop 5)).and
    (eventually_poly_exp A (K + 4) (show 0 < μ / 8 by positivity) (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_poly_exp (2 * (Real.exp δ + 1) * Real.exp (5 * L)) 4
      (show 0 < 13 / 8 * μ by positivity) (show (0 : ℝ) < 1 / 3 by norm_num))).and
    (eventually_poly_exp 2 0 (show 0 < μ / 16 by positivity) (show (0 : ℝ) < 1 / 3 by norm_num))))
  filter_upwards [box, grow ρ hρ0 n v f hf, covered, rare n v f hf 2, hb₂, hb₁,
    C.periodStrict.tendsto_atTop.eventually_ge_atTop (4 * (R₁ + s) + 8 + 2 * R + 4),
    (hper.const_mul_atTop hκ).eventually_ge_atTop ((r₁ : ℝ) + 3),
    (hper.const_mul_atTop (show 0 < 1 / 4 - κ by linarith)).eventually_ge_atTop 4,
    (hper.const_mul_atTop hα).eventually_ge_atTop X₀]
    with p box grow cov rare hb₂ hb₁ hP hP1 hP2 hPX
  have hP : 4 * (R₁ + s) + 8 + 2 * R + 4 ≤ (C.period p : ℕ) := hP
  set P : ℕ := (C.period p : ℕ) with hPdef
  set F₀ : ℝ := Real.exp (ρ * P) with hF₀
  have hF₀0 : 0 < F₀ := Real.exp_pos _
  -- the weight outside the core, small against everything that follows
  set ξ : ℝ := min 1 (Real.exp (-(μ / 8 * P)) / 3 / (4 + 3 * Real.exp (μ / 4 * P))) with hξ
  have hξ0 : 0 < ξ := lt_min one_pos (by positivity)
  refine (box.and_eventually (grow.and (cov.and ((rare ξ hξ0).and (hb₂.and (hb₁.and (hr₁.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => tok.translate (v i)).and ((eventually_all.2 fun i => tok.reflection (v i)).and
      (((hden.const_mul_atTop hε₁).eventually_ge_atTop (k₀ : ℝ)).and
        (hden.eventually_ge_atTop (k₀ : ℝ))))))))))))).mono ?_
  rintro N ⟨⟨Q', q1, q2, h, gr, calm⟩, ⟨r, hr, g1, g2⟩, cov, ⟨b, hb1, hb, hbε⟩, hb₂, hb₁, hrd, hβ, htr, hre, k1, k2⟩
  haveI := C.probability
  have lv : ∀ i, LawsAt C star' N p (v i) := fun i => ⟨htr i p, hre i p⟩
  set Q : ℕ := (Q' : ℕ) with hQdef
  have q2' : (Q : ℝ) ≤ P := by exact_mod_cast q2
  obtain ⟨⟨⟨⟨hQR, hQ2⟩, hP3⟩, hP4⟩, hP5⟩ := hX₀ (Q : ℝ) (hPX.trans q1)
  have hR : 2 * R + 4 ≤ (Q' : ℕ) := by exact_mod_cast hQR
  have hQ2 : 5 ≤ (1 / 4 - κ) * (Q : ℝ) := hQ2
  set F : ℝ := Real.exp (μ / 4 * Q) with hF
  have hF0 : 0 < F := Real.exp_pos _
  have hFF : F₀ ≤ F := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left q1 (show 0 ≤ μ / 4 by positivity)
    rw [hρ]; linarith)
  have hξ1 : ξ * (4 + 3 * F) ≤ Real.exp (-(μ / 8 * Q)) / 3 := by
    have h1 : ξ * (4 + 3 * Real.exp (μ / 4 * P)) ≤ Real.exp (-(μ / 8 * P)) / 3 := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    have h2 : F ≤ Real.exp (μ / 4 * P) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left q2' (by positivity))
    have h3 : Real.exp (-(μ / 8 * P)) ≤ Real.exp (-(μ / 8 * Q)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left q2' (by positivity)))
    have h4 := mul_le_mul_of_nonneg_left h2 hξ0.le
    linarith
  set W := word C N p v f with hWdef
  have bW : W ∈ bounded _ g.image := mem_bounded_of_continuous (continuous_word reg v f)
  set a : ℕ := ⌊κ * (P : ℝ)⌋₊ with ha
  have a1 : (a : ℝ) ≤ κ * P := Nat.floor_le (by positivity)
  have a2 : r₁ + 2 ≤ a := Nat.le_floor (by push_cast; linarith)
  have p4 : (P : ℝ) ≤ 4 * ((P / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : P ≤ 4 * (P / 4) + 4)
  have aP : a + 1 ≤ P / 4 := by
    have : ((a + 1 : ℕ) : ℝ) ≤ ((P / 4 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  -- the radius in new cells
  obtain ⟨a', ha'⟩ : ∃ a', (a + 1) * Q / P + 1 = a' := ⟨_, rfl⟩
  have P0 : (0 : ℝ) < P := by exact_mod_cast (C.period p).pos
  have a3 : (a' : ℝ) ≤ κ * Q + 2 := by
    have h1 : (((a + 1) * Q / P : ℕ) : ℝ) ≤ ((a + 1) * Q : ℕ) / (P : ℝ) := Nat.cast_div_le
    have h2 : (((a + 1) * Q : ℕ) : ℝ) / (P : ℝ) ≤ κ * Q + 1 := by
      rw [div_le_iff₀ P0]; push_cast
      have := mul_le_mul_of_nonneg_right a1 (Nat.cast_nonneg (α := ℝ) Q)
      linarith
    rw [← ha']; push_cast at h1 h2 ⊢; linarith
  have q4 : (Q : ℝ) ≤ 4 * ((Q / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast (by omega : Q ≤ 4 * (Q / 4) + 3)
  have p2 : (Q : ℝ) ≤ 2 * ((Q / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : Q ≤ 2 * (Q / 2) + 1)
  obtain ⟨q', hq'⟩ : ∃ q', Q / 4 = a' + q' := by
    refine Nat.exists_eq_add_of_le ?_
    have : (a' : ℝ) ≤ ((Q / 4 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  obtain ⟨d, hd⟩ : ∃ d, Q / 2 = 2 * a' + d := Nat.exists_eq_add_of_le (by omega)
  have hq'' : ((Q / 4 : ℕ) : ℝ) = a' + q' := by exact_mod_cast hq'
  have hd' : ((Q / 2 : ℕ) : ℝ) = 2 * a' + d := by exact_mod_cast hd
  have q1' : (1 / 4 - κ) * Q - 3 ≤ q' := by linarith
  have d1 : (1 / 2 - 2 * κ) * Q - 5 ≤ d := by linarith
  -- the comparison of the sectors
  set t : ℝ := Real.exp (-(7 / 16 * μ * Q)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have t2 : t ^ 2 = Real.exp (-(7 / 8 * μ * Q)) := by
    rw [ht, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have err := agree_error Q' R K a' (Q / 4) q' (by omega) (by omega) hδ hB₀ hu
  have err2 : (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * (Q : ℝ) ^ (K + 4) * Real.exp (-(boxRate R δ * q')) ≤
      t ^ 2 / 2 := by
    have h2 : Real.exp (-(boxRate R δ * q')) ≤ Real.exp (3 * L) * (Real.exp (-(μ / 8 * Q)) * Real.exp (-(7 / 8 * μ * Q))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left q1' hL0.le
      rw [← hL, hμ]
      linarith
    have h3 : 0 ≤ 4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8 := by positivity
    calc _ ≤ (4 * Real.exp δ * (1 + K / B₀ + 1 / (1 - c₀)) + 8) * (Q : ℝ) ^ (K + 4) *
          (Real.exp (3 * L) * (Real.exp (-(μ / 8 * Q)) * Real.exp (-(7 / 8 * μ * Q)))) := by gcongr
      _ = A * (Q : ℝ) ^ (K + 4) * Real.exp (-(μ / 8 * Q)) * t ^ 2 := by rw [hA, t2]; ring
      _ ≤ 1 / 2 * t ^ 2 := mul_le_mul_of_nonneg_right hP3 (sq_nonneg t)
      _ = _ := by ring
  -- the estimate at half the period
  have rdA : ReadsCells (C.period p) (C.denominator N) (ball 0 a) (early C N p W) := fun U V hUV =>
    reads_mirror (hrd p) U V fun e he => hUV e (ball_mono a2 he)
  have rdB : ReadsCells (C.period p) (C.denominator N) (ball (timeCell _ (P / 2)) a) (late C N p (P / 2) W) :=
    fun U V hUV => reads_translate (hrd p) (P / 2) U V fun e he => hUV e (ball_mono (by omega) he)
  have T := tiled N p Q' q2
  have far := LocalSectors.estimate_of_decay (S := S N p) (G := G N p) (hG N p) cov
    bW hb1 hb (a := a) (s := P / 2) hr (by omega) rdA
    (E := (Real.exp δ + (2 * a' + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) (by positivity)
    (fun j => (S N p).decay_in T q2 (even p) hR j hδ
      ((S N p).relax_in T q2 hR j (fun i U hU => pos N p Q' j _ U hU) hδ₀ hc hc1 hB₀ hφ small (gr j))
      bW hr (by omega) (by omega) ha' hd rdA rdB) ht0
    (fun i j H h1 h2 h3 => (((S N p).agree_in T q2 hR (fun j i U hU => pos N p Q' j _ U hU) hδ₀ hc hc1 hB₀ hφ small gr
      (by positivity) calm (sweeps R q') i j h1 h2 (Y := ball 0 a') (fun U V hUV => h3 U V fun e he => hUV e (by
        have := shareCell_shrink (Q := Q') he
        rw [shareCell_zero] at this
        exact ha' ▸ this))).trans err).trans err2)
    hbε (min_le_left _ _) (B := F) (g1.trans hFF) (g2.trans hFF)
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, P / 2 = n₁ + 1 := ⟨P / 2 - 1, by omega⟩
  have hfar : ‖(wholeSector C N p).connected (n₁ + 1) W‖ ≤ B * Real.exp (-ρ) ^ n₁ := by
    rw [← hn₁]
    have x1 : (1 : ℝ) ≤ Q := by exact_mod_cast Q'.pos
    have m1 : 2 * F * ((Real.exp δ + (2 * a' + 1) ^ 4) * Real.exp (-(boxRate R δ * d))) ≤
        Real.exp (-(μ / 8 * Q)) / 3 := by
      have h1 : (2 * a' + 1 : ℝ) ^ 4 ≤ (Q : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * a' + 1 ≤ Q)) 4
      have h2 : Real.exp δ ≤ Real.exp δ * (Q : ℝ) ^ 4 := le_mul_of_one_le_right (Real.exp_pos _).le (one_le_pow₀ x1)
      have h3 : Real.exp (-(boxRate R δ * d)) ≤ Real.exp (5 * L) * Real.exp (-(2 * μ * Q)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left d1 hL0.le
        rw [← hL, hμ]
        linarith
      have h4 : F * Real.exp (-(2 * μ * Q)) = Real.exp (-(13 / 8 * μ * Q)) * Real.exp (-(μ / 8 * Q)) := by
        rw [hF, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc _ ≤ 2 * F * ((Real.exp δ * (Q : ℝ) ^ 4 + (Q : ℝ) ^ 4) * (Real.exp (5 * L) * Real.exp (-(2 * μ * Q)))) := by gcongr
        _ = 2 * (Real.exp δ + 1) * Real.exp (5 * L) * (Q : ℝ) ^ 4 * (F * Real.exp (-(2 * μ * Q))) := by ring
        _ = 2 * (Real.exp δ + 1) * Real.exp (5 * L) * (Q : ℝ) ^ 4 * Real.exp (-(13 / 8 * μ * Q)) *
              Real.exp (-(μ / 8 * Q)) := by rw [h4]; ring
        _ ≤ 1 / 3 * Real.exp (-(μ / 8 * Q)) := mul_le_mul_of_nonneg_right hP4 (Real.exp_pos _).le
        _ = _ := by ring
    have m2 : 2 * t * F ≤ Real.exp (-(μ / 8 * Q)) / 3 := by
      have h4 : t * F = Real.exp (-(μ / 16 * Q)) * Real.exp (-(μ / 8 * Q)) := by
        rw [ht, hF, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [pow_zero, mul_one] at hP5
      calc _ = 2 * Real.exp (-(μ / 16 * Q)) * Real.exp (-(μ / 8 * Q)) := by rw [mul_assoc, h4]; ring
        _ ≤ 1 / 3 * Real.exp (-(μ / 8 * Q)) := mul_le_mul_of_nonneg_right hP5 (Real.exp_pos _).le
        _ = _ := by ring
    have e3 : Real.exp (-(μ / 8 * Q)) ≤ Real.exp (-ρ) ^ n₁ := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h1 : (2 : ℝ) * n₁ ≤ P := by exact_mod_cast (by omega : 2 * n₁ ≤ P)
      have h2 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ μ / 8 by positivity)
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ μ / 8 * α by positivity)
      rw [hρ]
      linarith
    calc _ ≤ Real.exp (-(μ / 8 * Q)) := far.trans (by linarith)
      _ ≤ 1 * Real.exp (-ρ) ^ n₁ := by rw [one_mul]; exact e3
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
  have : Real.exp (-ρ) ^ j = Real.exp ρ * Real.exp (-(ρ * ((j + 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [this, ← mul_assoc]
  linarith

end YangMills.LocalBox

#print axioms YangMills.LocalBox.coreAnyUnit_of_gradedCore
#print axioms YangMills.LocalBox.localDecay_of_coreAnyUnit
