import YangMills.TrackBH.Weak
import YangMills.TrackH.Main

/-!
# Track BH, part 5: NFP up to the purity threshold, and the flux-sector form of Descent

* `exists_nfp_below`: NFP on `[0.058, U]` for every `U < φ(e^{-3.486}) ≈ 0.0594`, every group.
* `nfp_iff_noFixed_above`: only fixed points at or above that threshold need excluding.
* `exists_descent_iff_sectors`: for `-1 ∈ G`, Descent splits into a twist part and a neutral part.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackBH

variable {d : ℕ}

/-- The limit `L → ∞` of the purity threshold: `φ(e^{-3.486}) ≈ 0.0594`. -/
def purityThreshold : ℝ := Syl.phi (Real.exp (-TrackX.q0))

theorem continuousOn_phi : ContinuousOn Syl.phi (Set.Ici 0) := by
  unfold Syl.phi
  refine (continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun x hx => ?_)).sub
    (ContinuousOn.log (by fun_prop) fun x _ => by positivity)
  have : (0 : ℝ) ≤ x := hx
  positivity

theorem exp_q0_lt : Real.exp (-TrackX.q0) ≤ 1 / 4 := TrackX.barrier_q0.2.1

/-- `SymSpec` alone: below the threshold the binary parameter contracts by a fixed factor. -/
theorem iso_contract {U : ℝ} (hU : U < purityThreshold) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∃ L₁ : ℕ,
    ∀ L, L₁ ≤ L → ∀ Z, Syl.SymSpec Z → 0.058 ≤ iso Z L → iso Z L ≤ U →
      ∃ r, 0 ≤ r ∧ r ≤ 1 / 4 ∧ iso Z L = Syl.phi r ∧ iso Z (2 * L) ≤ Syl.phi (θ * r) := by
  set q := TrackX.q0 with hq
  have hq0 : 0 < q := TrackX.barrier_q0.1
  have he4 := exp_q0_lt
  have hepos := Real.exp_pos (-q)
  -- `B < e^{-q}` with `U ≤ φ(B)`
  obtain ⟨B, hB0, hBlt, hBU⟩ : ∃ B, 0 < B ∧ B < Real.exp (-q) ∧ U ≤ Syl.phi B := by
    have hc : ContinuousWithinAt Syl.phi (Set.Ici 0) (Real.exp (-q)) := continuousOn_phi _ hepos.le
    have h1 : ∀ᶠ x in 𝓝 (Real.exp (-q)), U < Syl.phi x :=
      (hc.continuousAt (Ici_mem_nhds hepos)).eventually_const_lt hU
    have h2 : ∀ᶠ x in 𝓝[<] (Real.exp (-q)), 0 < x ∧ x < Real.exp (-q) ∧ U < Syl.phi x := by
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
        (lt_mem_nhds hepos).filter_mono nhdsWithin_le_nhds] with x a b c using ⟨c, b, a⟩
    obtain ⟨x, a, b, c⟩ := h2.exists
    exact ⟨x, a, b, c.le⟩
  have hBq : B * Real.exp q < 1 := by
    have := mul_lt_mul_of_pos_right hBlt (Real.exp_pos q)
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have hz : Tendsto (fun L : ℕ => q / (L : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat q
  have t1 : Tendsto (fun L : ℕ => Real.exp (-(q + q / L))) atTop (𝓝 (Real.exp (-q))) := by
    have := (Real.continuous_exp.tendsto _).comp ((hz.const_add q).neg)
    simp only [add_zero] at this
    exact this
  have t2 : Tendsto (fun L : ℕ => B * Real.exp (q + 3 * q / (2 * L))) atTop
      (𝓝 (B * Real.exp q)) := by
    have := ((Real.continuous_exp.tendsto _).comp ((hz.const_mul (3 / 2)).const_add q)).const_mul B
    simp only [mul_zero, add_zero] at this
    refine this.congr fun L => ?_
    simp only [Function.comp]
    congr 3
    rw [mul_div_assoc', mul_comm (2 : ℝ) L, ← div_div]; ring
  obtain ⟨θ, hθ1, hθ2⟩ := exists_between hBq
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1
    ((t1.eventually_const_lt hBlt).and ((t2.eventually_lt_const hθ1).and (eventually_ge_atTop 2)))
  refine ⟨θ, lt_trans (by positivity) hθ1, hθ2, L₁, fun L hL Z hZ h1 h2 => ?_⟩
  obtain ⟨c1, c2, hL2⟩ := hL₁ L hL
  have hS := hZ.spec (2 * L) (2 * L) (2 * L) (by omega) (by omega) (by omega)
  obtain ⟨hhalf, hr⟩ := hS.of_A_le hL2 hB0.le (hBlt.le.trans he4) (h2.trans hBU)
  have hA : iso Z L = Syl.phi (Syl.rho (Syl.Pf (fun t => Z t (2 * L) (2 * L) (2 * L)) L)) :=
    hS.A_eq_phi hL2 hhalf.le
  have hr0 := Syl.rho_nonneg (hS.P_le_one hL2)
  set r := Syl.rho (Syl.Pf (fun t => Z t (2 * L) (2 * L) (2 * L)) L)
  have hrp : 0 < r := by
    have := Syl.phi_le_two_mul hr0
    rw [← hA] at this; linarith
  refine ⟨r, hr0, by linarith, hA, ?_⟩
  refine (TrackX.defect_doubling TrackX.barrier_q0 hZ hL2 hrp (hr.trans c1.le) hA.le).trans
    (Syl.phi_mono (by positivity) ?_ (by nlinarith))
  calc r ^ 2 * Real.exp (q + 3 * q / (2 * L)) = r * (r * Real.exp (q + 3 * q / (2 * L))) := by ring
    _ ≤ r * (B * Real.exp (q + 3 * q / (2 * L))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le) hr0
    _ ≤ r * θ := mul_le_mul_of_nonneg_left c2.le hr0
    _ = θ * r := mul_comm _ _

/-- Below the threshold every limit pair strictly decreases, for every gauge group. -/
theorem limitPair_lt_of_lt (G : UGroup d) {U : ℝ} (hU : U < purityThreshold) {u u' : ℝ}
    (h : LimitPair G 0 U u u') : u' < u := by
  obtain ⟨θ, hθ0, hθ1, L₁, hc⟩ := iso_contract hU
  obtain ⟨L, v, v', hL, hv, h1, h2⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually_ge_atTop L₁)
  have hex : ∀ n, ∃ r, r ∈ Set.Icc (0:ℝ) (1 / 4) ∧ v (n + N) = Syl.phi r ∧
      v' (n + N) ≤ Syl.phi (θ * r) := by
    intro n
    obtain ⟨a1, a2, β, -, hβ, a3, a4⟩ := hv (n + N)
    obtain ⟨r, b1, b2, b3, b4⟩ := hc _ (hN (n + N) (by omega)) _ (TrackJ.wilsonZ_symSpec G hβ)
      (by rw [← defect_eq_iso, a3]; exact a1) (by rw [← defect_eq_iso, a3]; exact a2)
    rw [← defect_eq_iso] at b3 b4
    exact ⟨r, ⟨b1, b2⟩, by rw [← a3, b3], by rw [← a4]; exact b4⟩
  choose r hr e1 e2 using hex
  obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hr
  have hshift : Tendsto (fun n => φ n + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have hcont : ∀ x : ℝ, 0 < x → ContinuousAt Syl.phi x := fun x hx =>
    continuousOn_phi.continuousAt (Ici_mem_nhds hx)
  have hphi_le : Continuous fun x : ℝ => 2 * x := by fun_prop
  -- `s > 0`
  have hu : 0.058 ≤ u := ge_of_tendsto' h1 fun n => (hv n).1
  have hs0 : 0 < s := by
    have : u ≤ 2 * s := le_of_tendsto_of_tendsto' (h1.comp hshift)
      ((hphi_le.tendsto s).comp hlim) fun n => by
        simp only [Function.comp]; rw [e1]; exact Syl.phi_le_two_mul (hr _).1
    linarith
  have l1 : u = Syl.phi s := tendsto_nhds_unique (h1.comp hshift)
    (((hcont s hs0).tendsto.comp hlim).congr fun n => (e1 (φ n)).symm)
  have l2 : u' ≤ Syl.phi (θ * s) := le_of_tendsto_of_tendsto' (h2.comp hshift)
    ((hcont (θ * s) (by positivity)).tendsto.comp (hlim.const_mul θ)) fun n => e2 (φ n)
  have h3 : θ * s < s := by nlinarith
  have := Syl.phi_strictMonoOn ⟨by positivity, by linarith [hs.2]⟩ ⟨hs0.le, by linarith [hs.2]⟩ h3
  linarith

/-- **NFP holds on `[0.058, U]` for every `U < φ(e^{-3.486}) ≈ 0.0594`**, for every gauge group. -/
theorem exists_nfp_below (G : UGroup d) {U : ℝ} (hU : U < purityThreshold) :
    ∃ η L₀, 0 < η ∧ NFP G U η L₀ 0 :=
  (exists_nfp_iff G 0 U).2 fun _ _ h => limitPair_lt_of_lt G hU h

/-- **The remaining content of NFP.** Only fixed points `u ≥ φ(e^{-3.486})` must be excluded. -/
theorem nfp_iff_noFixed_above (G : UGroup d) {U : ℝ} (hU : 0.058 ≤ U) :
    (∃ η L₀, 0 < η ∧ NFP G U η L₀ 0) ↔
      (∀ u, purityThreshold ≤ u → u ≤ U → ¬ LimitPair G 0 U u u) ∧
      ∃ L₀, ∀ L, L₀ ≤ L → ∀ β, 0 ≤ β → defect G β L = U → defect G β (2 * L) < U := by
  rw [exists_nfp_iff_noFixed G hU]
  refine and_congr_left fun _ => ⟨fun h u _ _ => h u, fun h u hp => ?_⟩
  have huU : u ≤ U := by
    obtain ⟨L, v, v', -, hv, h1, -⟩ := hp
    exact le_of_tendsto' h1 fun n => (hv n).2.1
  rcases lt_or_ge u purityThreshold with hlt | hge
  · obtain ⟨U', h1, h2⟩ := exists_between hlt
    obtain ⟨L, v, v', hL, hv, a1, a2⟩ := hp
    obtain ⟨N, hN⟩ := eventually_atTop.1 (a1.eventually_lt_const h1)
    have hs : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
    exact lt_irrefl u (limitPair_lt_of_lt G h2 ⟨fun n => L (n + N), fun n => v (n + N),
      fun n => v' (n + N), hL.comp hs, fun n => ⟨(hv _).1, (hN _ (by omega)).le, (hv _).2.2⟩,
      a1.comp hs, a2.comp hs⟩)
  · exact h u hge huU hp

/-! ## Flux sectors (Track H): `-1 ∈ G` -/

/-- **Twist descent**: from a defect at most `U` at `L`, after `M` doublings every centre twist
costs almost no free energy, `Z_twist/Z ≥ 1 - 0.0158`, at all later scales. -/
def TwistDescent (G : UGroup d) (U : ℝ) (M L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U →
    ∀ j, M ≤ j → ∀ m, 1 - 0.0158 ≤ TrackH.twistRatio G β (2 ^ j * L) m

/-- **Neutral descent**: the same for the defect of the zero-electric-flux sector, `D₀ ≤ 0.030`. -/
def NeutralDescent (G : UGroup d) (U : ℝ) (M L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U →
    ∀ j, M ≤ j → TrackH.Dsec G β (2 ^ j * L) 0 ≤ 0.030

theorem descent_of_sectors {G : UGroup d} (h1 : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier)
    {U b b' : ℝ} {M M' L₀ L₀' : ℕ} (ht : TwistDescent G U M L₀ b)
    (hn : NeutralDescent G U M' L₀' b') :
    Descent G U (max M M') (max (max L₀ L₀') 256) (max b b') := by
  intro β hb hβ L hL hd
  have hL0 := (le_max_left _ _).trans hL
  have hL2 : 256 ≤ 2 ^ max M M' * L :=
    ((le_max_right _ _).trans hL).trans (Nat.le_mul_of_pos_left L (by positivity))
  exact ⟨_, le_rfl, (TrackH.seedAt_of_neutral_of_twist_explicit h1 hβ hL2
    (hn β ((le_max_right _ _).trans hb) hβ L ((le_max_right _ _).trans hL0) hd _ (le_max_right _ _))
    (ht β ((le_max_left _ _).trans hb) hβ L ((le_max_left _ _).trans hL0) hd _
      (le_max_left _ _))).2⟩

/-- **For `-1 ∈ G`, Descent is equivalent to twist descent together with neutral descent.** -/
theorem exists_descent_iff_sectors {G : UGroup d}
    (h1 : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (U : ℝ) :
    (∃ M L₀ b, Descent G U M L₀ b) ↔
      (∃ M L₀ b, TwistDescent G U M L₀ b) ∧ ∃ M L₀ b, NeutralDescent G U M L₀ b := by
  constructor
  · rintro ⟨M, L₀, b, h⟩
    have key : ∀ β, b ≤ β → 0 ≤ β → ∀ L, max L₀ 256 ≤ L → defect G β L ≤ U → ∀ j, M + 10 ≤ j →
        2 ≤ 2 ^ j * L ∧ defect G β (2 ^ j * L) ≤ 0.0079 := by
      intro β hb hβ L hL hd j hj
      obtain ⟨i, hi, hs⟩ := seed_of_descent h hb hβ ((le_max_left _ _).trans hL)
        ((le_max_right _ _).trans hL) hd
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 10 + i := ⟨j - 10 - i, by omega⟩
      have e : 2 ^ (k + 10 + i) * L = 2 ^ (k + 10) * (2 ^ i * L) := by ring
      have hS : (0 : ℝ) < ((2 ^ i * L : ℕ) : ℝ) := by
        exact_mod_cast (by have := hs.1; omega : 0 < 2 ^ i * L)
      have hge : 2 ^ i * L ≤ 2 ^ (k + 10) * (2 ^ i * L) := Nat.le_mul_of_pos_left _ (by positivity)
      rw [e]
      refine ⟨by have := hs.1; omega, (TrackA.defect_decay hβ hs hge).trans ?_⟩
      have h8 : (8 : ℝ) ≤ ((2 ^ (k + 10) * (2 ^ i * L) : ℕ) : ℝ) / (100 * ((2 ^ i * L : ℕ) : ℝ)) := by
        rw [le_div_iff₀ (by positivity), Nat.cast_mul (2 ^ (k + 10)) (2 ^ i * L)]
        have : (1024 : ℝ) ≤ ((2 ^ (k + 10) : ℕ) : ℝ) := by
          have : 1024 ≤ 2 ^ (k + 10) := by
            rw [pow_add]; exact Nat.le_mul_of_pos_left _ (by positivity)
          exact_mod_cast this
        have := mul_le_mul_of_nonneg_right this hS.le
        linarith
      have h4 := TrackB.two_exp_neg_four
      have h5 : Real.exp (-8) = Real.exp (-4) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have h6 := Real.exp_pos (-4)
      calc _ ≤ 2 * Real.exp (-8) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h8)) (by norm_num)
        _ ≤ _ := by rw [h5]; nlinarith
    refine ⟨⟨M + 10, max L₀ 256, b, fun β hb hβ L hL hd j hj m => ?_⟩,
      M + 10, max L₀ 256, b, fun β hb hβ L hL hd j hj => ?_⟩
    · obtain ⟨h2, h3⟩ := key β hb hβ L hL hd j hj
      have := TrackH.twistRatio_ge_defect h1 hβ h2 m
      linarith
    · obtain ⟨h2, h3⟩ := key β hb hβ L hL hd j hj
      have := TrackH.Dsec_zero_le h1 hβ h2 (by linarith [Real.log_two_gt_d9])
      linarith
  · rintro ⟨⟨M, L₀, b, ht⟩, M', L₀', b', hn⟩
    exact ⟨_, _, _, descent_of_sectors h1 ht hn⟩

/-- **T3 from UV, twist descent and neutral descent.** All three hypotheses are open for SU(2). -/
theorem su2ScalingSeed_of_sectors_uv {U K β₀ b b' : ℝ} {M M' L₀ L₀' : ℕ} (hK : 0 < K)
    (ht : TwistDescent UGroup.su2 U M L₀ b) (hn : NeutralDescent UGroup.su2 U M' L₀' b')
    (huv : UV U K β₀) : SU2ScalingSeed :=
  su2ScalingSeed_of_descent_uv hK (descent_of_sectors TrackH.neg_one_mem_su2 ht hn) huv

/-- **ℤ₂ control.** Twist descent is false for ℤ₂ when `U > 3 log 2` (Track BF's Peierls bound). -/
theorem not_twistDescent_z2 {U : ℝ} (hU : 3 * Real.log 2 < U) (M L₀ : ℕ) (b : ℝ) :
    ¬ TwistDescent TrackE.z2 U M L₀ b := by
  intro h
  have h256 : 256 ≤ max L₀ 256 := le_max_right _ _
  obtain ⟨β, a1, a2, a3⟩ := (((TrackE.tendsto_defect_z2 (L := max L₀ 256)
    (by omega)).eventually_lt_const hU).and
    ((eventually_ge_atTop b).and (eventually_ge_atTop 1))).exists
  have hL : 256 ≤ 2 ^ M * max L₀ 256 := h256.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h1 := h β a2 (by linarith) _ (le_max_left _ _) a1.le M le_rfl (fun _ => 1)
  have h2 := (TrackBF.twistRatio_z2_le (m := fun _ => 1) (fun h => by simpa using congrFun h 0)
    (by linarith : 0 ≤ β) (by omega : 1 ≤ 2 ^ M * max L₀ 256)).trans (TrackBF.bound_small a3 hL)
  norm_num at h1 h2
  linarith

end YangMills.TrackBH

#print axioms YangMills.TrackBH.exists_nfp_below
#print axioms YangMills.TrackBH.nfp_iff_noFixed_above
#print axioms YangMills.TrackBH.exists_descent_iff_sectors
#print axioms YangMills.TrackBH.su2ScalingSeed_of_sectors_uv
#print axioms YangMills.TrackBH.not_twistDescent_z2
