import MassGap.OneCellBlock
import MassGap.AnyUnitAll
import MassGap.GradedDefect

/-! # The mass gap from the one-cell path clause, for groups with flux

**The mass gap is not proved.** `PathCore`, `FluxPaths` and `CoverPaths` are **false** for the published families (`OneCellRefereeWilson.lean`,
`not_pathCore`, `not_fluxPaths`, `not_coverPaths`). So the reductions to the goal below are correct but say nothing. `exists_fluxLabels` is not affected.

* `PathCore`: labels, and the path clause for the weight of every label that is not improbable, in cells of any size;
* `pairDecay_of_paths`: `PairDecay`;
* `exists_fluxLabels`: the labels are a theorem for double covers by `SU(2)`, with no open hypothesis. The label is the magnetic flux of a slice;
* `massGapStrongFor_of_paths`, `SO3_massGapStrong_of_paths`: one group;
* `yangMillsMassGapStrong_of_paths`: all connected simple groups. For general covers the labels are part of the clause. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell
open MeasureTheory Filter Finset Function BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.Transfer.Slab YangMills.LocalBox YangMills.Ultra YangMills.Defect Clustering
open YangMills.FluxReach YangMills.FluxReach.RefereeGraded
open scoped Topology Quaternion

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ} {M : Type} [DecidableEq M]

attribute [local irreducible] block

/-! ## One torus -/

/-- The thermal bound of a block, from the path clause. The clause is needed only if the label occurs. -/
theorem trace_of_paths {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} (Λ : SliceLabels S G M)
    (hβ : 0 ≤ C.beta N p) (hG : MeasurableSet G) (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {Q : ℕ+} (T : S.Tiled Q)
    (hQ : (Q : ℕ) ≤ (C.period p : ℕ)) {R : ℕ} (hR : 2 * R + 4 ≤ (Q : ℕ)) {δ K A τ η : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A) (hτ : 0 ≤ τ) (hη : 0 ≤ η) (hK : 0 ≤ K)
    {s : ℕ} (hs : (C.period p : ℕ) = 2 * s) {κ x : ℝ} (κ0 : 0 < κ) (oκ : offCore C N p G ≤ κ ^ 2) (κ1 : κ < 1) (x1 : x ≤ 1)
    (err : 4 * (4 * (pathError Q R δ K ((Q : ℕ) / 4) + slipFactor Q R K ((Q : ℕ) / 4) * τ + rareFactor Q R A ((Q : ℕ) / 4) * η) + 6 * κ) ≤ x)
    (m : M) (hm : κ ≤ mass C.haar (C.beta N p) (Λ.A m))
    (path : ∀ h : ∃ j, Λ.lab j = m, offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m) ^ 2 →
      PathClause (labelWeight S Λ.lab m h) Q R δ K A τ η) :
    haveI := C.probability
    Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m) ≤
      (1 + x) * ‖block (G := toUGroup g) hβ (Λ.meas m)‖ ^ (side C N p).val := by
  haveI := C.probability; haveI := C.invariantHaar
  haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
  have n0 := (C.denominator N).pos
  have sn : 2 ≤ s * (C.denominator N : ℕ) := (by omega : 2 ≤ s).trans (Nat.le_mul_of_pos_right _ n0)
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = s * C.denominator N := ⟨s * C.denominator N - 1, by omega⟩
  have hl : (side C N p).val = 2 * (k + 1) := by
    show ((side C N p : ℕ+) : ℕ) = _
    rw [hk, PNat.mul_coe, hs, mul_assoc]
  have pm := κ0.trans_le hm
  have o0 : 0 ≤ offCore C N p G := by rw [offCore_eq C N p hG]; exact measureReal_nonneg
  have om : offCore C N p G / mass C.haar (C.beta N p) (Λ.A m) ≤ κ := by
    rw [div_le_iff₀ pm]
    calc _ ≤ κ ^ 2 := oκ
      _ = κ * κ := pow_two κ
      _ ≤ _ := mul_le_mul_of_nonneg_left hm κ0.le
  have om' : offCore C N p G < mass C.haar (C.beta N p) (Λ.A m) := by
    refine oκ.trans_lt (lt_of_lt_of_le ?_ hm); nlinarith
  have om2 : offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m) ^ 2 := oκ.trans (pow_le_pow_left₀ κ0.le hm 2)
  -- a label with more mass than the exceptional set occurs
  have occ : ∃ j, Λ.lab j = m := by
    by_contra h
    have e := Λ.block_approx hG cov m (f := fun _ => (1 : ℂ)) measurable_const fun _ => by simp
    rw [filter_eq_empty_iff.2 fun j _ hj => h ⟨j, hj⟩, sum_empty, sub_zero, setIntegral_const, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg measureReal_nonneg] at e
    exact absurd e (not_le.2 om')
  have E0 : 0 ≤ pathError Q R δ K ((Q : ℕ) / 4) + slipFactor Q R K ((Q : ℕ) / 4) * τ + rareFactor Q R A ((Q : ℕ) / 4) * η :=
    add_nonneg (add_nonneg (by unfold pathError; positivity) (mul_nonneg (slipFactor_nonneg _ _ hK _) hτ)) (mul_nonneg (rareFactor_nonneg _ _ hA _) hη)
  set ξ := 4 * (pathError Q R δ K ((Q : ℕ) / 4) + slipFactor Q R K ((Q : ℕ) / 4) * τ + rareFactor Q R A ((Q : ℕ) / 4) * η) + 6 * κ with hξ
  have ξ0 : 0 ≤ ξ := by positivity
  have back : ((s * C.denominator N : ℕ) : ZMod (side C N p).val) + ((k + 1 : ℕ) : ZMod (side C N p).val) = 0 := by
    rw [← hk, ← Nat.cast_add, ← two_mul, ← hl, ZMod.natCast_self]
  have t := block_trace_le C.haar (l := side C N p) hβ (Λ.meas m) pm (m := k) (by omega) hl ((s * C.denominator N : ℕ) : ZMod (side C N p).val)
    (η := ξ) (by linarith) fun F mF hF => by
      rw [back]
      refine (block_tv_of_paths Λ hG cov T hQ hR hδ hA hτ hη hK hs m occ (path occ om2) pm om'.le mF hF).trans ?_
      rw [hξ]; linarith
  have x0 : 0 ≤ x := by linarith
  have q1 : 1 ≤ (1 + x) * (1 - ξ) ^ 2 := by nlinarith [mul_nonneg x0 (sub_nonneg.2 x1), sq_nonneg ξ, mul_nonneg x0 (sq_nonneg ξ)]
  have Z0 : 0 ≤ Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m) :=
    mul_nonneg (YangMills.partitionFunction_pos C.haar hβ _).le pm.le
  calc _ ≤ (1 + x) * (1 - ξ) ^ 2 * (Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m)) := le_mul_of_one_le_left Z0 q1
    _ = (1 + x) * ((1 - ξ) ^ 2 * (Zl g (side C N p) C.haar (C.beta N p) * mass C.haar (C.beta N p) (Λ.A m))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left t (by linarith)

/-! ## All tori -/

/-- **FALSE** for the published families (`not_pathCore`). **The path clause for the labels.** `R`, `δ`, `a`, `K` are uniform. The order of the others
matters. `τ` bounds the probability of a bad path. `A` bounds the density of the paths and may depend on the period and on `τ`: without a bad event the
density is not bounded. The probability `η` of an exceptional boundary condition comes last: at a fixed period it is reached at small spacing. Labels
that are less probable than the square root of the exceptional set are left out. -/
def PathCore (C : WilsonFamily g) (S : ∀ N p, LocalSectors C N p) (G : ∀ N p, Set (Configuration g (side C N p))) (M : Type) [DecidableEq M] : Prop :=
  ∃ (R : ℕ) (δ a : ℝ) (K : ℕ), 0 < δ ∧ 0 < a ∧ ∀ᶠ p : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, 1 ≤ A ∧ ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
    ∃ Q : ℕ+, a * (C.period p : ℕ) ≤ (Q : ℕ) ∧ (Q : ℕ) ≤ (C.period p : ℕ) ∧ ∃ Λ : SliceLabels (S N p) (G N p) M,
      ∀ m (h : ∃ j, Λ.lab j = m), offCore C N p (G N p) ≤ mass C.haar (C.beta N p) (Λ.A m) ^ 2 →
        PathClause (labelWeight (S N p) Λ.lab m h) Q R δ (K * ((Q : ℕ) : ℝ) ^ K) A τ η

/-- The error for typical boundary conditions is absorbed at large period. -/
theorem path_small (R K : ℕ) {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, ∀ P Q : ℕ, (P : ℝ) = x → a * (P : ℝ) ≤ Q → Q ≤ P →
    64 * pathError Q R δ (K * (Q : ℝ) ^ K) (Q / 4) ≤ Real.exp (-(boxRate R δ * a / 8 * P)) := by
  set b := boxRate R δ with hb
  have b0 : 0 < b := boxRate_pos R hδ
  have ρ : 0 < b * a / 8 := by positivity
  have t1 := eventually_poly_exp (4 * Real.exp b) 4 ρ (show (0 : ℝ) < 1 / 128 by norm_num)
  have t2 := eventually_poly_exp (2 * K * Real.exp δ * Real.exp b) K ρ (show (0 : ℝ) < 1 / 128 by norm_num)
  filter_upwards [t1, t2, eventually_ge_atTop (0 : ℝ)] with x t1 t2 x0 P Q hx aQ hQ
  rw [hx] at aQ ⊢
  set z := Real.exp (-(b * a / 8 * x)) with hz
  have z0 : 0 < z := Real.exp_pos _
  have Qx : (Q : ℝ) ≤ x := by rw [← hx]; exact_mod_cast hQ
  have q4 : a * x / 4 - 1 ≤ ((Q / 4 : ℕ) : ℝ) := by
    have : (Q : ℝ) ≤ 4 * ((Q / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast (by omega : Q ≤ 4 * (Q / 4) + 4)
    linarith
  have e1 : Real.exp (-(b * ((Q / 4 : ℕ) : ℝ))) ≤ Real.exp b * (z * z) := by
    rw [hz, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left q4 b0.le])
  have e2 : 4 * (Q : ℝ) ^ 4 + 2 * (K * (Q : ℝ) ^ K) * Real.exp δ ≤ 4 * x ^ 4 + 2 * (K * x ^ K) * Real.exp δ := by gcongr
  unfold pathError
  rw [← hb]
  have e3 := mul_le_mul e2 e1 (Real.exp_pos _).le (by positivity)
  have e4 : (4 * x ^ 4 + 2 * (K * x ^ K) * Real.exp δ) * (Real.exp b * (z * z)) =
      (4 * Real.exp b * x ^ 4 * z + 2 * K * Real.exp δ * Real.exp b * x ^ K * z) * z := by ring
  rw [e4] at e3
  have e5 := mul_le_mul_of_nonneg_right (add_le_add t1 t2) z0.le
  linarith

/-- **The pair moments settle**, from the path clause for the labels. The open input is `core`. -/
theorem pairDecay_of_paths [Fintype M] (real : Upstream.Realizes C) {S : ∀ N p, LocalSectors C N p}
    {G : ∀ N p, Set (Configuration g (side C N p))} (hG : ∀ N p, MeasurableSet (G N p))
    (tiled : ∀ N p (Q : ℕ+), (Q : ℕ) ≤ (C.period p : ℕ) → (S N p).Tiled Q)
    (core : PathCore C S G M) (cov : CoreCovered C S G) (rare : CoreRare C G) : ∃ m : ℝ, 0 < m ∧ C.PairDecay m := by
  obtain ⟨R, δ, a, K, hδ, ha, box⟩ := core
  set r := boxRate R δ * a / 8 with hr
  have r0 : 0 < r := by have := boxRate_pos R hδ; positivity
  refine ⟨r, r0, fun star' tok n v f hf => ?_⟩
  have reg := real.construction.1
  have even : ∀ p, 2 ∣ (C.period p : ℕ) := by
    obtain ⟨_, tr, _⟩ := real
    exact fun p => dvd_trans (by norm_num) (tr.periodFour p)
  obtain ⟨B₁, b₁⟩ := exists_uniform_smear_bound real (pairTokens star' v) (pairTest f hf 1)
  refine ⟨2 * Real.exp r * (|B₁| + 1), fun s s' hs hss η hη => ?_⟩
  obtain ⟨R₁, hR₁⟩ := exists_time_bound f
  obtain ⟨R₂, hR₂⟩ := exists_time_bound (pairTest f hf s)
  obtain ⟨R₂', hR₂'⟩ := exists_time_bound (pairTest f hf s')
  obtain ⟨ε, hε, hε'⟩ := exists_time_pos hf
  have hg : PosTime (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s hR₁ (Nat.le_succ _)
  have hg' : PosTime (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) := posTime_late hf s' hR₁ (Nat.le_succ _)
  obtain ⟨R₃, hR₃⟩ := exists_time_bound (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨R₃', hR₃'⟩ := exists_time_bound (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ))
  obtain ⟨k₀, hk₀⟩ := exists_stencil reg v
  have ins : ∀ {n : ℕ} {t : WilsonFamily.SeparatedTest n} {R : ℕ},
      (∀ z ∈ tsupport t, ∀ i, |time (z i)| < R) → Inside t R := fun h z hz => h z (subset_tsupport _ hz)
  obtain ⟨B₂, b₂⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s) ((R₁ + 1 : ℕ) : ℝ)) hg 1)
  obtain ⟨B₃, b₃⟩ := exists_uniform_smear_bound real (pairTokens star' (pairTokens star' v))
    (pairTest (lateTest (pairTest f hf s') ((R₁ + 1 : ℕ) : ℝ)) hg' 1)
  have hper : Tendsto (fun p => (C.period p : ℕ)) atTop atTop := C.periodStrict.tendsto_atTop
  have hperR : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hper
  let θ : ℕ → ℝ := fun p => Real.exp (-(r * (C.period p : ℕ)))
  have hθ : Tendsto (fun p => √(θ p)) atTop (𝓝 0) := by
    have h0 : Tendsto θ atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.const_mul_atTop r0 hperR)
    have h := (Real.continuous_sqrt.tendsto 0).comp h0
    rwa [Real.sqrt_zero] at h
  set Y := 8 * (|B₁| + 1) + Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1)) with hY
  have herr : Tendsto (fun p => √(θ p) * Y) atTop (𝓝 0) := by simpa using hθ.mul_const Y
  have hlaws : ∀ w : C.Token, ∀ᶠ N in atTop, ∀ p, LawsAt C star' N p w := fun w => by
    filter_upwards [tok.translate w, tok.reflection w] with N h1 h2 p
    exact ⟨h1 p, h2 p⟩
  have hden : Tendsto (fun N => ((C.denominator N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop
  filter_upwards [box, cov, rare n v f hf 4, b₁, b₂, b₃, hperR.eventually (path_small R K hδ ha),
    herr.eventually_le_const (half_pos hη),
    (hperR.const_mul_atTop ha).eventually_ge_atTop ((2 * R + 4 : ℕ) : ℝ),
    hper.eventually_ge_atTop (2 * R + 4 + 2 * (R₁ + s') + 2 * (R₂ + (R₁ + 1)) + 2 * (R₃ + 1) + 2 * (R₂' + (R₁ + 1)) + 2 * (R₃' + 1) +
      (2 * (R₁ + 1) + 2 * s' + 2 * R₁ + 5))] with p box cov rare c1 c2 c3 errs hη' hQP hP
  set Slip := ∑ q ∈ range ((C.period p : ℕ) + 1), slipFactor q R (K * (q : ℝ) ^ K) (q / 4) with hSlip
  have slip0 : ∀ q : ℕ, 0 ≤ slipFactor q R (K * (q : ℝ) ^ K) (q / 4) := fun q => slipFactor_nonneg _ _ (by positivity) _
  have Slip0 : 0 ≤ Slip := sum_nonneg fun q _ => slip0 q
  have τ0 : 0 < θ p / (128 * (1 + Slip)) := div_pos (Real.exp_pos _) (by positivity)
  obtain ⟨A, hA, box⟩ := box _ τ0
  have x0 : 0 < θ p := Real.exp_pos _
  have x1 : θ p ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ r * (C.period p : ℕ) := by positivity
                                                 linarith)
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = min (θ p / 48) (η / 2 / (2 * Fintype.card M + 2)) := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; exact lt_min (by positivity) (by positivity)
  have ζ1 : ζ ≤ θ p / 48 := by rw [hζ]; exact min_le_left _ _
  have ζ2 : (2 * Fintype.card M + 2) * ζ ≤ η / 2 := by
    have h := min_le_right (θ p / 48) (η / 2 / (2 * Fintype.card M + 2))
    rw [← hζ, le_div_iff₀ (by positivity)] at h
    linarith
  have ζl : ζ ≤ 1 := by linarith
  set Big := ∑ q ∈ range ((C.period p : ℕ) + 1), rareFactor q R A (q / 4) with hBig
  have big0 : ∀ q : ℕ, 0 ≤ rareFactor q R A (q / 4) := fun q => rareFactor_nonneg _ _ hA _
  have Big0 : 0 ≤ Big := sum_nonneg fun q _ => big0 q
  have η0 : 0 < θ p / (128 * (1 + Big)) := by positivity
  refine ((box _ η0).and_eventually (cov.and ((rare (ζ ^ 2) (by positivity)).and (c1.and (c2.and (c3.and (reg.eventually_beta_pos.and
    ((eventually_all.2 fun i => hlaws (v i)).and ((eventually_all.2 fun i => hlaws (pairTokens star' v i)).and
      (((hden.const_mul_atTop hε).eventually_ge_atTop (k₀ : ℝ)).and (hden.eventually_ge_atTop (k₀ : ℝ)))))))))))).mono ?_
  rintro N ⟨⟨Q, aQ, hQ, Λ, path⟩, cov, ⟨b, hb1, hb, hbo⟩, d1, d2, d3, hβ, lv, lq, k1, k2⟩
  have b0 : 0 < b := by linarith
  have b2 : 1 ≤ b ^ 2 := one_le_pow₀ hb1
  set κ := ζ / b ^ 2 with hκ
  have κ0 : 0 < κ := by positivity
  have κζ : κ ≤ ζ := div_le_self ζ0.le b2
  have oκ : offCore C N p (G N p) ≤ κ ^ 2 := by
    rw [hκ, div_pow, le_div_iff₀ (by positivity)]
    calc _ = b ^ 4 * offCore C N p (G N p) := by ring
      _ ≤ _ := hbo
  obtain ⟨t, ht⟩ := even p
  have pr : ((C.period p : ℕ) : ℝ) * C.mesh N * (C.denominator N : ℕ) = (C.period p : ℕ) := by
    have := mesh_mul (C := C) (N := N) 1
    push_cast at this
    linear_combination ((C.period p : ℕ) : ℝ) * this
  have rl : Real.exp (-(r * C.mesh N)) ^ (side C N p).val = θ p := by
    rw [← Real.exp_nat_mul, show ((side C N p).val : ℝ) = (C.period p : ℕ) * (C.denominator N : ℕ) by
      rw [← Nat.cast_mul]; exact congrArg _ (PNat.mul_coe _ _)]
    show _ = Real.exp _
    congr 1
    linear_combination (-r) * pr
  have hRQ : 2 * R + 4 ≤ (Q : ℕ) := by exact_mod_cast hQP.trans aQ
  have er : 64 * pathError Q R δ (K * ((Q : ℕ) : ℝ) ^ K) ((Q : ℕ) / 4) ≤ θ p := errs (C.period p) Q rfl aQ hQ
  have es : 128 * (slipFactor Q R (K * ((Q : ℕ) : ℝ) ^ K) ((Q : ℕ) / 4) * (θ p / (128 * (1 + Slip)))) ≤ θ p := by
    have h1 : slipFactor Q R (K * ((Q : ℕ) : ℝ) ^ K) ((Q : ℕ) / 4) ≤ 1 + Slip := by
      have := single_le_sum (f := fun q : ℕ => slipFactor q R (K * (q : ℝ) ^ K) (q / 4)) (fun q _ => slip0 q)
        (mem_range.2 (Nat.lt_succ_of_le hQ))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 τ0.le
    have h3 : 128 * ((1 + Slip) * (θ p / (128 * (1 + Slip)))) = θ p := by field_simp
    linarith
  have er' : 128 * (rareFactor Q R A ((Q : ℕ) / 4) * (θ p / (128 * (1 + Big)))) ≤ θ p := by
    have h1 : rareFactor Q R A ((Q : ℕ) / 4) ≤ 1 + Big := by
      have := single_le_sum (f := fun q : ℕ => rareFactor q R A (q / 4)) (fun q _ => big0 q)
        (mem_range.2 (Nat.lt_succ_of_le hQ))
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 η0.le
    have h3 : 128 * ((1 + Big) * (θ p / (128 * (1 + Big)))) = θ p := by field_simp
    linarith
  have u := Λ.uncovered (hG N p) cov
  have o0 : 0 ≤ offCore C N p (G N p) := by
    haveI := C.probability
    haveI := YangMills.Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
    rw [offCore_eq C N p (hG N p)]; exact measureReal_nonneg
  have ζq : ζ ^ 2 ≤ ζ := by rw [pow_two]; exact mul_le_of_le_one_left ζ0.le ζl
  have b24 : b ^ 2 ≤ b ^ 4 := pow_le_pow_right₀ hb1 (by norm_num)
  have main := smear_settle (N := N) (p := p) reg (hβ p).le Λ.meas Λ.disj κ0 r0 (fun m hm => by
      rw [rl]
      exact trace_of_paths Λ (hβ p).le (hG N p) cov (tiled N p Q hQ) hQ hRQ hδ hA τ0.le η0.le (by positivity) ht κ0 oκ
        (by linarith) x1 (by linarith) m hm (path m))
    (fun i => lv i p) (fun i => lq i p) hf (s := s) (s' := s') (c := R₁ + 1) hs hss hg hg' (ins hR₁) (ins hR₂) (ins hR₃) (ins hR₂') (ins hR₃')
    le_rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i => hk₀ i N p)
    (fun z hz => hε' z (subset_tsupport _ hz)) k1 (by exact_mod_cast k2) hb (ζ := ζ)
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans (hbo.trans ζq))
    ((mul_le_mul_of_nonneg_left u (by positivity)).trans ((mul_le_mul_of_nonneg_right b24 o0).trans (hbo.trans ζq)))
  refine main.trans ?_
  have g1 : ‖C.smear N p (pairTokens star' v) (pairTest f hf 1)‖ + ζ ≤ |B₁| + 1 := add_le_add (d1.trans (le_abs_self _)) ζl
  have g2 := Real.sqrt_le_sqrt (add_le_add (d2.trans (le_abs_self _)) ζl)
  have g3 := Real.sqrt_le_sqrt (add_le_add (d3.trans (le_abs_self _)) ζl)
  have eκ : 2 * b ^ 2 * κ = 2 * ζ := by rw [hκ]; field_simp
  have ex : Real.exp (-(r * ((s : ℝ) - 1))) = Real.exp r * Real.exp (-(r * s)) := by rw [← Real.exp_add]; congr 1; ring
  rw [eκ, ex]
  have st : 0 ≤ √(θ p) := Real.sqrt_nonneg _
  have f1 := mul_le_mul_of_nonneg_left g1 (show 0 ≤ 2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p) by positivity)
  have f2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add g2 g3) (Nat.cast_nonneg (α := ℝ) (Fintype.card M))) st
  have f3 : √(θ p) * Y = 8 * √(θ p) * (|B₁| + 1) + √(θ p) * (Fintype.card M * (√(|B₂| + 1) + √(|B₃| + 1))) := by rw [hY]; ring
  have f4 : (2 * (Real.exp r * Real.exp (-(r * s))) + 8 * √(θ p)) * (|B₁| + 1) =
      2 * Real.exp r * (|B₁| + 1) * Real.exp (-(r * s)) + 8 * √(θ p) * (|B₁| + 1) := by ring
  rw [f4] at f1
  have hη'' : √(θ p) * Y ≤ η / 2 := hη'
  refine (add_le_add (add_le_add (add_le_add f1 f2) le_rfl) le_rfl).trans ?_
  linarith

/-! ## Double covers by `SU(2)`: the labels are a theorem -/

/-- **The flux sectors have labels**, with no open hypothesis: the magnetic flux of a slice. The proof is that of `labelledCore_of_rule`. -/
theorem exists_fluxLabels (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily g, ∀ p, 4 ≤ (C.period p : ℕ) → ∀ᶠ N : ℕ in atTop,
    (∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, ∃ j, 0 < ((reachSectors C κ δ c N p).sector j).density U) ∧
      ∃ Λ : SliceLabels (reachSectors C κ δ c N p) (fluxCoreBy c C (κ.coverAt δ) N p) (Directions → ZMod 2),
        Λ.A = sliceSet κ (fluxCoreBy c C (κ.coverAt δ) N p) ∧
          ∀ j U, 0 < ((reachSectors C κ δ c N p).sector j).density U → Λ.lab j = spl κ U := by
  classical
  obtain ⟨δ, c, hδ, hδ1, hc, D₀, L₀, hD₀, H⟩ := exists_shifted_class κ
  refine ⟨δ, c, hδ, by omega, fun C => ?_⟩
  have hDn : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  -- one torus
  have one : ∀ p, 4 ≤ (C.period p : ℕ) → ∀ᶠ N : ℕ in atTop,
      (∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, ∃ j, 0 < ((reachSectors C κ δ c N p).sector j).density U) ∧
        ∃ Λ : SliceLabels (reachSectors C κ δ c N p) (fluxCoreBy c C (κ.coverAt δ) N p) (Directions → ZMod 2),
          Λ.A = sliceSet κ (fluxCoreBy c C (κ.coverAt δ) N p) ∧
            ∀ j U, 0 < ((reachSectors C κ δ c N p).sector j).density U → Λ.lab j = spl κ U := fun p hP => by
    filter_upwards [hDn.eventually_ge_atTop (D₀ + 24 + 2 ^ L₀)] with N hN
    have hD : D₀ + 24 + 2 ^ L₀ ≤ (C.denominator N : ℕ) := hN
    have h2L : 0 < 2 ^ L₀ := by positivity
    have hL : L₀ ≤ Nat.log 2 (C.denominator N) ^ 2 := by
      have h1 : L₀ ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
      exact h1.trans (Nat.le_self_pow two_ne_zero _)
    have lD := log_sq_le (D := (C.denominator N : ℕ)) (by omega)
    have h24 : 24 ≤ (C.denominator N : ℕ) := by omega
    have go : ∀ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).good ∧ ∃ φ : Directions → ZMod 2,
        shconf (C.period p) (C.denominator N) κ φ ∈ (fluxRule C κ.toCover N p).cls (Quot.mk _ U) ∧
          ∀ q : Directions, flux (l := side C N p) κ U {q.val.1, q.val.2} = φ q :=
      H (C.period p) (C.denominator N) hP (by omega) _ hL lD
    have fin : Finite {q : Quot (fluxRule C κ.toCover N p).Step //
        ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} := by
      choose φ hφ using fun q : {q : Quot (fluxRule C κ.toCover N p).Step //
          ∃ U ∈ fluxCoreBy c C (κ.coverAt δ) N p, U ∈ (fluxRule C κ.toCover N p).cls q} =>
        (show ∃ φ, shconf (C.period p) (C.denominator N) κ φ ∈ (fluxRule C κ.toCover N p).cls q.1 by
          obtain ⟨U, hU, hUq⟩ := q.2
          obtain ⟨φ, h1, -⟩ := (go U hU).2
          exact ⟨φ, hUq.2 ▸ h1⟩)
      exact Finite.of_injective φ fun a b hab => Subtype.ext ((hφ a).2.symm.trans (hab ▸ (hφ b).2))
    refine ⟨fun U hU => ⟨⟨Quot.mk _ U, hP, ⟨U, hU, (go U hU).1, rfl⟩, fin⟩, (density_pos_iff _ _ _ _).2 ⟨(go U hU).1, rfl⟩⟩, ?_⟩
    -- the label of a class is the flux of any member
    choose V hV hVq using fun j : (reachSectors C κ δ c N p).J => j.2.2.1
    have same : ∀ (j : (reachSectors C κ δ c N p).J) U, U ∈ (fluxRule C κ.toCover N p).cls j.1 → ∀ S, flux (l := side C N p) κ U S = flux (l := side C N p) κ (V j) S :=
      fun j U hU S => flux_of_mk (P := C.period p) (D := C.denominator N) κ h24 (hU.2.trans (hVq j).2.symm) S
    let Λ : SliceLabels (reachSectors C κ δ c N p) (fluxCoreBy c C (κ.coverAt δ) N p) (Directions → ZMod 2) :=
      { lab := fun j => spl κ (V j)
        A := sliceSet κ (fluxCoreBy c C (κ.coverAt δ) N p)
        meas := measurableSet_sliceSet κ hP h24 (isOpen_sparseBy c (κ.coverAt δ) _ _ _) fun U hU => (go U hU).1
        disj := fun m m' hm => Set.disjoint_left.2 (by
          rintro x ⟨U, hU, h1, t, h2⟩ ⟨U', hU', h1', t', h2'⟩
          refine hm (h1.symm.trans (Eq.trans (funext fun q => ?_) h1'))
          unfold spl
          split_ifs with hq
          · rfl
          · exact flux_eq_of_slice (P := C.period p) (D := C.denominator N) κ (by linarith) hP (by omega) hc lD hU hU' (h2.trans h2'.symm)
              (dir_ne q hq))
        mem := fun U hU j hj t => ⟨U, hU, funext fun q => by
          unfold spl
          rw [same j U ((density_pos_iff _ _ _ _).1 hj)], t, rfl⟩ }
    exact ⟨Λ, rfl, fun j U hU => funext fun q => by
      show spl κ (V j) q = _
      unfold spl
      rw [same j U ((density_pos_iff _ _ _ _).1 hU)]⟩
  exact one

/-- The size of a small field for the cover. -/
def coverSmall (κ : DoubleCover g) : ℝ := (exists_fluxLabels κ).choose

/-- The number of defects per block for the cover. -/
def coverDefects (κ : DoubleCover g) : ℕ := (exists_fluxLabels κ).choose_spec.choose

/-- The core of the cover. -/
def coverCore (C : WilsonFamily g) (κ : DoubleCover g) : ∀ N p, Set (Configuration g (side C N p)) :=
  fluxCoreBy (coverDefects κ) C (κ.coverAt (coverSmall κ))

/-- The flux sectors of the cover. -/
def coverSectors (C : WilsonFamily g) (κ : DoubleCover g) : ∀ N p, LocalSectors C N p := reachSectors C κ (coverSmall κ) (coverDefects κ)

/-- **FALSE** for the published families (`not_fluxPaths`). **The path clause for one magnetic flux `m`.** The weight is the sum over the flux classes whose slices have the flux `m`
(`lab` is determined by the second hypothesis: it is the flux of any member of the class). -/
def FluxPaths (C : WilsonFamily g) (κ : DoubleCover g) : Prop :=
  ∃ (R : ℕ) (δ a : ℝ) (K : ℕ), 0 < δ ∧ 0 < a ∧ ∀ᶠ p : ℕ in atTop, ∀ τ : ℝ, 0 < τ → ∃ A : ℝ, 1 ≤ A ∧ ∀ η : ℝ, 0 < η → ∃ᶠ N : ℕ in atTop,
    ∃ Q : ℕ+, a * (C.period p : ℕ) ≤ (Q : ℕ) ∧ (Q : ℕ) ≤ (C.period p : ℕ) ∧
      ∀ lab : (coverSectors C κ N p).J → Directions → ZMod 2,
        (∀ j U, 0 < ((coverSectors C κ N p).sector j).density U → lab j = spl κ U) → ∀ m (h : ∃ j, lab j = m),
          offCore C N p (coverCore C κ N p) ≤ mass C.haar (C.beta N p) (sliceSet κ (coverCore C κ N p) m) ^ 2 →
            PathClause (labelWeight (coverSectors C κ N p) lab m h) Q R δ (K * ((Q : ℕ) : ℝ) ^ K) A τ η

theorem pathCore_of_fluxPaths (κ : DoubleCover g) {C : WilsonFamily g} (h : FluxPaths C κ) :
    PathCore C (coverSectors C κ) (coverCore C κ) (Directions → ZMod 2) := by
  obtain ⟨R, δ, a, K, hδ, ha, box⟩ := h
  refine ⟨R, δ, a, K, hδ, ha, ?_⟩
  filter_upwards [box, C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p box hp
  intro τ hτ
  obtain ⟨A, hA, box⟩ := box τ hτ
  refine ⟨A, hA, fun η hη => ((box η hη).and_eventually ((exists_fluxLabels κ).choose_spec.choose_spec.2.2 C p hp)).mono ?_⟩
  rintro N ⟨⟨Q, aQ, hQ, path⟩, -, Λ, eA, eL⟩
  exact ⟨Q, aQ, hQ, Λ, fun m hm o => path Λ.lab eL m hm (by rw [eA] at o; exact o)⟩

/-- **The pair moments settle for a group with a double cover by `SU(2)`.** `paths` is **false**. `ins` is a theorem for the published family. -/
theorem pairDecay_of_fluxPaths (κ : DoubleCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) (paths : FluxPaths C κ)
    (ins : PowerInsertions C) : ∃ m : ℝ, 0 < m ∧ C.PairDecay m := by
  obtain ⟨hδ, hc, H⟩ := (exists_fluxLabels κ).choose_spec.choose_spec
  have even := Ultra.even_period real
  refine pairDecay_of_paths real (fun N p => haveI := borel_configuration (g := g) (side C N p)
      (isOpen_sparseBy (coverDefects κ) (κ.coverAt (coverSmall κ)) _ _ _).measurableSet)
    (fun N p Q hQ => CellRule.tiled _ _ hQ (even p)) (pathCore_of_fluxPaths κ paths) ?_
    (coreRare_of_power ins (powerRare_fluxCoreBy hc real.construction.1 (fun p => even_iff_two_dvd.2 (even p)) _ (κ.roundAt hδ)))
  filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p hp
  exact (H C p hp).mono fun N h => h.1

/-- **The strong goal for a group with a double cover by `SU(2)`.** `published` is the published theorem. `opens` is **false**, so the theorem is vacuous. -/
theorem massGapStrongFor_of_paths (κ : DoubleCover g)
    (published : ∃ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C ∧ PowerInsertions C)
    (opens : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C → FluxPaths C κ) :
    YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC, ins⟩ := published
  exact ⟨B, C, hC.withMassGap_of_pairDecay (pairDecay_of_fluxPaths κ hC.upstream (opens B C hC) ins)⟩

/-- The strong goal for `SO(3)`. `opens` is **false**, so the theorem is vacuous. -/
theorem SO3_massGapStrong_of_paths
    (published : ∃ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C ∧ PowerInsertions C)
    (opens : ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C → FluxPaths C SO3.cover) :
    YangMillsMassGapStrongFor SO3.group := massGapStrongFor_of_paths SO3.cover published opens

/-! ## All connected simple groups -/

/-- **FALSE** for the published families of an infinite group (`not_coverPaths`). The path clause for a finite cover, with labels from a finite type. The labels are not proved for general covers. -/
def CoverPaths (κ : YangMills.FluxCover g) (C : WilsonFamily g) : Prop :=
  ∃ (M : Type) (_ : Fintype M) (_ : DecidableEq M), PathCore C (AnyUnitAll.fluxSectors C κ)
    (fluxCoreBy (AnyUnitAll.defects κ) C (FluxCover.coverAt κ (AnyUnitAll.small κ))) M

theorem pairDecay_of_coverPaths (κ : YangMills.FluxCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) (ins : PowerInsertions C)
    (h : CoverPaths κ C) : ∃ m : ℝ, 0 < m ∧ C.PairDecay m := by
  obtain ⟨M, _, _, core⟩ := h
  have even := Ultra.even_period real
  obtain ⟨hδ, hc, hr⟩ := (FluxCover.ruleReached κ).choose_spec.choose_spec
  exact pairDecay_of_paths real (S := AnyUnitAll.fluxSectors C κ) (fun N p => haveI := borel_configuration (g := g) (side C N p)
      (isOpen_sparseBy (AnyUnitAll.defects κ) (FluxCover.coverAt κ (AnyUnitAll.small κ)) _ _ _).measurableSet)
    (fun N p Q hQ => CellRule.tiled _ _ hQ (even p)) core (coreCovered_of_reached (coreReached_of_rule (hr C)))
    (coreRare_of_power ins (FluxCover.powerRare κ hc real.construction.1 (fun p => even_iff_two_dvd.2 (even p)) hδ))

/-- **The strong goal for all connected simple groups.** `published` is the published theorem. `covers` is assumed (classical). `one` is
**open**. `flux` is **false** as soon as one such group exists, so the theorem is vacuous. -/
theorem yangMillsMassGapStrong_of_paths (published : GradedAll.PublishedWithPowers) (covers : GradedAll.CoversAssumed)
    (one : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → Ultra.FreeUnit C)
    (flux : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected) (hs : ¬ SimplyConnectedSpace g.image) (B : Strong.Maxwell.Reference g)
      (C : WilsonFamily g), Strong.Realizes B C → PowerInsertions C → CoverPaths (GradedAll.coverOf covers g hg hc hs) C) :
    YangMillsMassGapStrong :=
  AnyUnitAll.yangMillsMassGapStrong_of_method published covers (fun κ C => CoverPaths κ C)
    (fun κ _ _ real ins h => real.withMassGap_of_pairDecay (pairDecay_of_coverPaths κ real.upstream ins h)) one flux

end YangMills.OneCell

#print axioms YangMills.OneCell.pairDecay_of_paths
#print axioms YangMills.OneCell.exists_fluxLabels
#print axioms YangMills.OneCell.SO3_massGapStrong_of_paths
#print axioms YangMills.OneCell.yangMillsMassGapStrong_of_paths
