import YangMills.TrackHE.Tilt
import YangMills.TrackCN.Fix
import YangMills.TrackCA.Compare
import YangMills.TrackBE.Gain

/-!
# Track HE, part 2: weights whose logarithm is almost linear in the trace

`log f = const + β₀ ht + r`, where `ht` is half the trace, `r` oscillates by at most `ω` and has chordal Lipschitz constant `ℓ`.
The influence of one link on another is at most `K = CC(6ω) β₀ + ℓ` per shared plaquette, in the chordal metric (Track CA: `β₀/4`).

* `link_near`: the influence. `plaq_compare_near`: plaquette means on two tori, if `12 K < 1`.
* `near_defect`: the defect of the box `L`.

The comparison and the gauge fixing are those of Tracks C, CA and CN, which follow the vendor files `Dob*`
(MIT, José Cláudio da Silva Junior).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function Set YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace
open Dob Dob.Wilson Dob.Geom Dob.Slab Dob.Seed

noncomputable section

namespace YangMills.TrackHE

open TrackD hiding sens cov_lip link_infl kap kap_nonneg tanh_kap fixed_kerDataW plaq_compare_su2
open YangMills.TrackC YangMills.TrackES YangMills.TrackCN
open TrackF (ht cont_ht)

/-- `B h = const - β₀ ht - r`: at coupling `B` the weight `exp (-B h)` is `exp (β₀ ht + r)` up to a constant. -/
structure Near (h r : S2 → ℝ) (B β₀ ω ℓ : ℝ) : Prop where
  cont : Continuous r
  eq : ∃ k, ∀ x, B * h x = k - β₀ * ht x - r x
  osc : ∀ x y, r x - r y ≤ ω
  lip : ∀ x y, |r x - r y| ≤ ℓ * dq x y
  B0 : 0 < B
  b0 : 0 ≤ β₀
  b1 : 6 * β₀ ≤ 2
  l0 : 0 ≤ ℓ

variable {h r : S2 → ℝ} {B β₀ ω ℓ : ℝ}

theorem Near.w0 (N : Near h r B β₀ ω ℓ) : 0 ≤ ω := by simpa using N.osc 1 1

theorem Near.K_nonneg (N : Near h r B β₀ ω ℓ) : 0 ≤ CC (6 * ω) * β₀ + ℓ :=
  add_nonneg (mul_nonneg (CC_pos (by have := N.w0; positivity)).le N.b0) N.l0

/-! ### The holonomy as a function of one link -/

theorem dq_mul_left (g x y : S2) : dq (g * x) (g * y) = dq x y := by
  unfold dq; rw [qt_mul, qt_mul, ← mul_sub, norm_mul, norm_qt, one_mul]

theorem dq_mul_right (g x y : S2) : dq (x * g) (y * g) = dq x y := by
  unfold dq; rw [qt_mul, qt_mul, ← sub_mul, norm_mul, norm_qt, mul_one]

theorem dq_inv (x y : S2) : dq x⁻¹ y⁻¹ = dq x y := by
  unfold dq; rw [qt_inv, qt_inv, ← star_sub, Quaternion.norm_star]

theorem dq_hol {X : Type*} [Lattice4D X] [DecidableEq X] (hne : ∀ (x : X) μ, Lattice4D.shift x μ ≠ x) (p : Plaquette X)
    (U : GaugeConfig UGroup.su2 X) (j : Link X) (t : S2) :
    dq (plaquetteHolonomy (update U j t) p) (plaquetteHolonomy U p) ≤ dq t (U j) := by
  have hd : p.dir1 ≠ p.dir2 := p.h_lt.ne
  unfold plaquetteHolonomy
  set l1 : Link X := ⟨p.site, p.dir1⟩ with e1
  set l2 : Link X := ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ with e2
  set l3 : Link X := ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ with e3
  set l4 : Link X := ⟨p.site, p.dir2⟩ with e4
  have h12 : l1 ≠ l2 := fun h => hd (congrArg Link.dir h)
  have h13 : l1 ≠ l3 := fun h => hne _ _ (congrArg Link.site h).symm
  have h14 : l1 ≠ l4 := fun h => hd (congrArg Link.dir h)
  have h23 : l2 ≠ l3 := fun h => hd (congrArg Link.dir h).symm
  have h24 : l2 ≠ l4 := fun h => hne _ _ (congrArg Link.site h)
  have h34 : l3 ≠ l4 := fun h => hd (congrArg Link.dir h)
  show dq (update U j t l1 * update U j t l2 * (update U j t l3)⁻¹ * (update U j t l4)⁻¹)
    (U l1 * U l2 * (U l3)⁻¹ * (U l4)⁻¹) ≤ dq t (U j)
  by_cases j1 : j = l1
  · subst j1
    rw [update_self, update_of_ne h12.symm, update_of_ne h13.symm, update_of_ne h14.symm, dq_mul_right, dq_mul_right,
      dq_mul_right]
  by_cases j2 : j = l2
  · subst j2
    rw [update_self, update_of_ne h12, update_of_ne h23.symm, update_of_ne h24.symm, dq_mul_right, dq_mul_right,
      dq_mul_left]
  by_cases j3 : j = l3
  · subst j3
    rw [update_self, update_of_ne h13, update_of_ne h23, update_of_ne h34.symm, dq_mul_right, dq_mul_left, dq_inv]
  by_cases j4 : j = l4
  · subst j4
    rw [update_self, update_of_ne h14, update_of_ne h24, update_of_ne h34, dq_mul_left, dq_inv]
  · rw [update_of_ne (Ne.symm j1), update_of_ne (Ne.symm j2), update_of_ne (Ne.symm j3), update_of_ne (Ne.symm j4)]
    unfold dq; rw [sub_self, norm_zero]; exact norm_nonneg _

/-! ### The influence of a link -/

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

theorem ht_hol {X : Type*} [Lattice4D X] (U : GaugeConfig UGroup.su2 X) (p : Plaquette X) :
    ht (plaquetteHolonomy U p) = 1 - plaqTerm U p := by
  unfold ht plaqTerm; push_cast; ring

/-- The one-link law: a linear part, bounded by `6 β₀`, and a tilt. -/
theorem link_law (N : Near h r B β₀ ω ℓ) (hT : 1 < T) (hS : ∀ k, 1 < S k) {b : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    (i : Link (RTorus T S)) :
    ∃ (a : GaugeConfig UGroup.su2 (RTorus T S) → ℍ[ℝ]) (g : GaugeConfig UGroup.su2 (RTorus T S) → S2 → ℝ),
      (∀ U, ‖a U‖ ≤ 6 * β₀) ∧ (∀ U, Continuous (g U)) ∧ (∀ U s s', g U s - g U s' ≤ 6 * ω) ∧
      (∀ U f, ∫ s, f s * kerH (G := UGroup.su2) h b i U s ∂sig = mean (a U) (g U) f) ∧
      (∀ U j t, j ≠ i → ‖a (update U j t) - a U‖ ≤ β₀ * (mult i j : ℝ) * dq t (U j)) ∧
      ∀ U j t, j ≠ i → ∀ s, |g (update U j t) s - g U s| ≤ ℓ * (mult i j : ℝ) * dq t (U j) := by
  classical
  have hB := N.B0
  have hω := N.w0
  set τ := b / B with hτ
  have t0 : 0 ≤ τ := by positivity
  have t1 : τ ≤ 1 := (div_le_one hB).2 hbB
  have hne := rt_shift_ne hT hS
  let Q : Finset (Plaquette (RTorus T S)) := Finset.univ.filter fun p => i ∈ plaqSupp p
  have hQ : ∀ p : Plaquette (RTorus T S), p ∈ Q → i ∈ plaqSupp p := fun p hp => (Finset.mem_filter.mp hp).2
  have hQc : (Q.card : ℝ) ≤ 6 := by exact_mod_cast card_plaq_mem_le i
  have hs := fun (p : Plaquette (RTorus T S)) (hp : i ∈ plaqSupp p) => staple hne p i hp
  let q : Plaquette (RTorus T S) → GaugeConfig UGroup.su2 (RTorus T S) → ℍ[ℝ] := fun p =>
    if hp : i ∈ plaqSupp p then (hs p hp).choose else fun _ => 0
  have q1 : ∀ p ∈ Q, ∀ U, ‖q p U‖ = 1 := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.1
  have q2 : ∀ p ∈ Q, ∀ U s, plaqTerm (update U i s) p = 1 - ⟪q p U, qt s⟫_ℝ := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.2.1
  have q3 : ∀ p ∈ Q, ∀ U j t, j ≠ i → ‖q p (update U j t) - q p U‖
      ≤ if j ∈ plaqSupp p then dq t (U j) else 0 := fun p hp => by
    simp only [q, dif_pos (hQ p hp)]; exact (hs p (hQ p hp)).choose_spec.2.2
  obtain ⟨k, hk⟩ := N.eq
  have hh : ∀ x, b * h x = τ * k - τ * β₀ * ht x - τ * r x := fun x => by
    have : b * h x = τ * (B * h x) := by rw [hτ]; field_simp
    rw [this, hk]; ring
  let g : GaugeConfig UGroup.su2 (RTorus T S) → S2 → ℝ := fun U s => τ * ∑ p ∈ Q, r (plaquetteHolonomy (update U i s) p)
  have cg : ∀ U, Continuous (g U) := fun U => continuous_const.mul (continuous_finsetSum _ fun p _ =>
    N.cont.comp ((continuous_holonomy p).comp (continuous_const.update i continuous_id)))
  have tb : 0 ≤ τ * β₀ := mul_nonneg t0 N.b0
  have tb1 : τ * β₀ ≤ β₀ := mul_le_of_le_one_left N.b0 t1
  refine ⟨fun U => (τ * β₀) • ∑ p ∈ Q, q p U, g, fun U => ?_, cg, fun U s s' => ?_, fun U f => ?_, fun U j t hj => ?_,
    fun U j t hj s => ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg tb, mul_comm]
    refine mul_le_mul ((norm_sum_le _ _).trans ?_) tb1 tb (by norm_num)
    rw [Finset.sum_congr rfl fun p hp => q1 p hp U, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hQc
  · simp only [g]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have h1 : ∑ p ∈ Q, (r (plaquetteHolonomy (update U i s) p) - r (plaquetteHolonomy (update U i s') p)) ≤ 6 * ω := by
      refine (Finset.sum_le_sum fun p _ => N.osc _ _).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hQc hω
    calc _ ≤ τ * (6 * ω) := mul_le_mul_of_nonneg_left h1 t0
      _ ≤ _ := mul_le_of_le_one_left (by positivity) t1
  · have hV : ∀ s, -locH h b i (update U i s) = -(τ * k * Q.card) + (g U s + ⟪(τ * β₀) • ∑ p ∈ Q, q p U, qt s⟫_ℝ) := by
      intro s
      unfold locH
      rw [Finset.mul_sum]
      have e1 : ∀ p ∈ Q, b * pt h (update U i s) p =
          τ * k - τ * β₀ * ⟪q p U, qt s⟫_ℝ - τ * r (plaquetteHolonomy (update U i s) p) := fun p hp => by
        unfold pt; rw [hh, ht_hol, q2 p hp]; ring
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, real_inner_smul_left, sum_inner]
      simp only [g, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      ring
    have e2 : ∀ s, kerH (G := UGroup.su2) h b i U s =
        Real.exp (g U s) * Real.exp ⟪(τ * β₀) • ∑ p ∈ Q, q p U, qt s⟫_ℝ /
          vN ((τ * β₀) • ∑ p ∈ Q, q p U) fun s => Real.exp (g U s) := by
      intro s
      rw [kerH_eq_local]
      unfold condK condZ vN
      simp only [hV, Real.exp_add]
      rw [integral_const_mul, mul_div_mul_left _ _ (Real.exp_pos _).ne']
    simp only [e2]
    unfold mean
    simp only [← mul_div_assoc]
    rw [integral_div]
    congr 1
    unfold vN; congr 1; funext s; ring
  · rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg tb, mul_assoc β₀]
    refine mul_le_mul tb1 ?_ (norm_nonneg _) N.b0
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p hp => q3 p hp U j t hj).trans ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
    exact le_rfl
  · simp only [g]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg t0]
    have h1 : |∑ p ∈ Q, (r (plaquetteHolonomy (update (update U j t) i s) p) - r (plaquetteHolonomy (update U i s) p))|
        ≤ ℓ * (mult i j : ℝ) * dq t (U j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun p =>
        if j ∈ plaqSupp p then ℓ * dq t (U j) else 0) fun p hp => ?_).trans ?_)
      · rw [update_comm hj]
        split_ifs with hjp
        · refine (N.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ N.l0)
          have := dq_hol hne p (update U i s) j t
          rwa [update_of_ne hj] at this
        · have e : r (plaquetteHolonomy (update (update U i s) j t) p) = r (plaquetteHolonomy (update U i s) p) :=
            pt_update_of_not_mem (h := r) p (update U i s) j t hjp
          rw [e, sub_self, abs_zero]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]
        refine le_of_eq ?_
        unfold mult; ring
    calc _ ≤ 1 * _ := mul_le_mul t1 h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _

/-- **Influence of a link on Lipschitz observables of another.** -/
theorem link_near (N : Near h r B β₀ ω ℓ) (hT : 1 < T) (hS : ∀ k, 1 < S k) {b : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    {i j : Link (RTorus T S)} (hj : j ≠ i) (U : GaugeConfig UGroup.su2 (RTorus T S)) (t : S2)
    {f : S2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ s s', |f s - f s'| ≤ M * dq s s') :
    |∫ s, f s * kerH (G := UGroup.su2) h b i (update U j t) s ∂sig - ∫ s, f s * kerH (G := UGroup.su2) h b i U s ∂sig|
      ≤ (CC (6 * ω) * β₀ + ℓ) * (mult i j : ℝ) * M * dq t (U j) := by
  obtain ⟨a, g, h1, h2, h3, h4, h5, h6⟩ := link_law N hT hS hb hbB i
  have hn : ∀ V, ‖a V‖ ^ 2 ≤ 4 := fun V => by
    have := pow_le_pow_left₀ (norm_nonneg _) ((h1 V).trans N.b1) 2
    linarith
  rw [h4, h4]
  have hlin : ∀ (c : ℝ) (f : S2 → ℝ) V, mean (a V) (g V) (fun s => c * f s) = c * mean (a V) (g V) f := fun c f V => by
    unfold mean
    rw [← mul_div_assoc, ← vN_smul]; congr 2; funext s; ring
  rcases hM.eq_or_lt with rfl | hM
  · have hc : f = fun _ => f 1 * 1 := funext fun s => by
      have := hf s 1
      rw [zero_mul] at this
      rw [mul_one]
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    have h1' : ∀ V, mean (a V) (g V) (fun _ => 1) = 1 := fun V => by
      unfold mean; simp only [one_mul]; exact div_self (vN_exp_pos _ (h2 V)).ne'
    rw [hc, hlin (f 1) (fun _ => 1), hlin (f 1) (fun _ => 1), h1', h1']; simp
  · have hL : Lip1 fun s => M⁻¹ * f s := fun s s' => by
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM]; exact hf s s'
    have hs := sens_tilt hL (h2 U) (h2 (update U j t)) (h3 U) (h6 U j t hj) (hn U) (hn (update U j t))
    have e2 : ∀ V, mean (a V) (g V) f = M * mean (a V) (g V) fun s => M⁻¹ * f s := fun V => by
      rw [hlin]; field_simp
    rw [e2, e2 U, ← mul_sub, abs_mul, abs_of_pos hM]
    have hC := (CC_pos (show 0 ≤ 6 * ω by have := N.w0; positivity)).le
    calc _ ≤ M * (CC (6 * ω) * (β₀ * (mult i j : ℝ) * dq t (U j)) + ℓ * (mult i j : ℝ) * dq t (U j)) :=
          mul_le_mul_of_nonneg_left (hs.trans (add_le_add (mul_le_mul_of_nonneg_left (h5 U j t hj) hC) le_rfl)) hM.le
      _ = _ := by ring

/-- Metric Dobrushin data for the gauge-fixed kernels. -/
theorem fixed_kerDataNear (C : Coord (RTorus T S)) (hh : Term (G := UGroup.su2) h) (N : Near h r B β₀ ω ℓ) (hT : 1 < T)
    (hS : ∀ k, 1 < S k) {b K : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hK : CC (6 * ω) * β₀ + ℓ ≤ K) (hK1 : K < 1)
    (J : Finset (Link (RTorus T S))) (hJ : ∀ i ∈ J, ¬ C.Frozen i) :
    KerDataW dq (haarG UGroup.su2) (fun i => fixH (G := UGroup.su2) C h b i) J (C.fixCoef (Real.artanh K)) := by
  have hK0 : 0 ≤ K := N.K_nonneg.trans hK
  have h0 := fixed_kerDataH (G := UGroup.su2) C hh hb J hJ
  refine ⟨h0.cont, h0.nonneg, h0.norm, h0.indep, fun i hi x j t hji f M _ hM hf => ?_,
    (fixed_kerDataH (G := UGroup.su2) C hh (Real.artanh_nonneg hK0) J hJ).cnonneg⟩
  unfold fixH Coord.fixCoef
  by_cases hj : C.Frozen j
  · simp [C.freeze_update_frozen x hj, hj]
  · rw [C.freeze_update _ hj, if_neg (by tauto), Real.tanh_artanh ⟨by linarith, hK1⟩]
    have h := link_near N hT hS hb hbB hji (C.freeze x) t hM hf
    have e : C.freeze x j = x j := by simp [Coord.freeze, hj]
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _)) hM) (dq_nonneg _ _))

set_option maxHeartbeats 1000000 in
/-- Plaquette means of `h` on the tori `2L` and `L`. -/
theorem plaq_compare_near (hh : Term h) (ch : Cls h) (N : Near h r B β₀ ω ℓ) {L : ℕ} [NeZero L] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]
    {β K Mh s : ℝ} (hβ : 0 ≤ β) (hβB : β ≤ B) (hKn : CC (6 * ω) * β₀ + ℓ ≤ K) (hK1 : K < 1) (hMh : 0 ≤ Mh)
    (hLh : ∀ x y, |h x - h y| ≤ Mh * dq x y) (hs : 1 ≤ s) (hθ : 12 * K * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k)
    (p₀ : Plaquette (RTorus (2 * L) S)) :
    |∫ U, pt h U p₀ ∂(gibbs h (RTorus (2 * L) S) β)
      - ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β)|
      ≤ 8 * Mh * (s⁻¹) ^ (R - 1) := by
  classical
  have hK0 : 0 ≤ K := N.K_nonneg.trans hKn
  have hκ : Real.tanh (Real.artanh K) = K := Real.tanh_artanh ⟨by linarith, hK1⟩
  have hκ0 : 0 ≤ Real.artanh K := Real.artanh_nonneg hK0
  have hT2 : 1 < 2 * L := by omega
  haveI := hh.isProb (X := RTorus (2 * L) S) β
  haveI := hh.isProb (X := RTorus L S) β
  have hL1 : 1 < L := by omega
  have hS1 : ∀ k, 1 < S k := fun k => by have := hS k; omega
  have hs0 : s ≠ 0 := by positivity
  have hsinv0 : 0 < s⁻¹ := inv_pos.mpr (by linarith)
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  let C : Coord (RTorus (2 * L) S) := boxC p₀.site R
  have hsz : ∀ μ, 2 * R + 1 ≤ C.sz μ := by
    intro μ
    induction μ using Fin.cases with
    | zero => show 2 * R + 1 ≤ 2 * L; omega
    | succ k => exact hS k
  have hc0 : ∀ μ, C.c μ p₀.site = R := fun μ =>
    boxC_center p₀.site (by omega) (fun k => by have := hS k; omega) μ
  have hk0 : ∀ ℓ ∈ plaqSupp p₀, ∀ μ, C.c μ ℓ.site = R ∨ C.c μ ℓ.site = R + 1 := by
    intro ℓ hℓ μ
    have h1 := hc0 μ
    have h2 := hsz μ
    rcases coord_of_mem C hℓ μ with h | h | h <;> omega
  have hkk : ∀ ℓ : Link (RTorus (2 * L) S), kk p₀.site.1 R ℓ = C.c 0 ℓ.site := fun ℓ => rfl
  let J : Finset (Link (RTorus (2 * L) S)) :=
    Finset.univ.filter fun ℓ => Inside C R ℓ ∧ ¬ C.Frozen ℓ
  have hJF : ∀ i ∈ J, ¬ C.Frozen i := fun i hi => (Finset.mem_filter.mp hi).2.2
  have hJI : ∀ i ∈ J, Inside C R i := fun i hi => (Finset.mem_filter.mp hi).2.1
  let w : Link (RTorus (2 * L) S) → ℝ := fun ℓ =>
    if C.Frozen ℓ then 1 else (s⁻¹) ^ depth C R ℓ.site
  let δ : Link (RTorus (2 * L) S) → ℝ :=
    fun ℓ => if ℓ ∈ plaqSupp p₀ ∧ ¬ C.Frozen ℓ then Mh else 0
  let μ₂ := (gibbs h (RTorus (2 * L) S) β).map (C.gfix (G := UGroup.su2))
  let ν₀ := (gibbs h (RTorus L S) β).map (slabMap (G := UGroup.su2) p₀.site.1 R)
  haveI : IsProbabilityMeasure ν₀ :=
    Measure.isProbabilityMeasure_map (continuous_slabMap _ _).measurable.aemeasurable
  let ν := ν₀.map (C.gfix (G := UGroup.su2))
  have hgm : ∀ ρ : Measure (GaugeConfig UGroup.su2 (RTorus (2 * L) S)), AEMeasurable (C.gfix (G := UGroup.su2)) ρ :=
    fun ρ => C.continuous_gfix.measurable.aemeasurable
  haveI : IsProbabilityMeasure μ₂ := Measure.isProbabilityMeasure_map (hgm _)
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hgm _)
  have hJ : J.Nonempty := by
    have hin : ∀ ν : Fin 4, Inside C R ⟨p₀.site, ν⟩ := fun ν μ => by
      have := hc0 μ
      show 1 ≤ C.c μ p₀.site ∧ C.c μ p₀.site ≤ 2 * R - 1
      omega
    by_cases h : C.dirAt p₀.site = p₀.dir1
    · refine ⟨⟨p₀.site, p₀.dir2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _, ?_⟩⟩
      intro hf; exact p₀.h_lt.ne (h.symm.trans hf.1)
    · exact ⟨⟨p₀.site, p₀.dir1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin _,
        fun hf => h hf.1⟩⟩
  have hK := fixed_kerDataNear C hh N hT2 hS1 hβ hβB hKn hK1 J hJF
  have hwpos : ∀ j, 0 < w j := by
    intro j; simp only [w]; split_ifs
    · exact one_pos
    · exact pow_pos hsinv0 _
  have hwb : ∀ j ∉ J, 1 ≤ w j := by
    intro j hj
    simp only [w]
    split_ifs with hF
    · exact le_rfl
    · have hI : ¬ Inside C R j := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hF⟩)
      unfold Inside at hI
      push Not at hI
      obtain ⟨μ, hμ⟩ := hI
      have h0 : dep R (C.c μ j.site) = 0 := by
        unfold dep
        by_cases h1 : 1 ≤ C.c μ j.site
        · have := hμ h1; omega
        · omega
      have : depth C R j.site = 0 := by
        have := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ j.site)) (Finset.mem_univ μ)
        unfold depth; omega
      rw [this, pow_zero]
  have hstep : ∀ i ∈ J, ∀ j, C.fixCoef (Real.artanh K) i j ≠ 0 → w j ≤ s * w i := by
    intro i hi j hc
    have hjF : ¬ C.Frozen j := by
      intro hf; apply hc; unfold Coord.fixCoef; rw [if_pos (Or.inr hf)]
    obtain ⟨p, hp, hpj⟩ := mem_of_fixCoef_ne hc
    simp only [w, if_neg hjF, if_neg (hJF i hi)]
    have hd : depth C R i.site ≤ depth C R j.site + 1 := by
      obtain ⟨μ, -, hμ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun μ : Fin 4 => dep R (C.c μ j.site))
      have h1 := Finset.inf'_le (fun μ : Fin 4 => dep R (C.c μ i.site)) (Finset.mem_univ μ)
      have h2 := inside_neighbor C hsz (hJI i hi) hp hpj μ
      have h3 : dep R (C.c μ i.site) ≤ dep R (C.c μ j.site) + 1 := by unfold dep; omega
      unfold depth; rw [hμ]; exact h1.trans h3
    calc (s⁻¹) ^ depth C R j.site = s * (s⁻¹) ^ (depth C R j.site + 1) := by
          rw [pow_succ, mul_left_comm, mul_inv_cancel₀ hs0, mul_one]
      _ ≤ s * (s⁻¹) ^ depth C R i.site :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hsinv0.le hsinv1 hd) (by linarith)
  have hθ' : ∀ i ∈ J, ∑ j, C.fixCoef (Real.artanh K) i j * w j ≤ (12 * Real.tanh (Real.artanh K) * s) * w i := by
    intro i hi
    calc ∑ j, C.fixCoef (Real.artanh K) i j * w j ≤ ∑ j, C.fixCoef (Real.artanh K) i j * (s * w i) := by
          apply Finset.sum_le_sum; intro j _
          by_cases hc : C.fixCoef (Real.artanh K) i j = 0
          · rw [hc, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (hstep i hi j hc) (hK.cnonneg i j)
      _ = (∑ j, C.fixCoef (Real.artanh K) i j) * (s * w i) := by rw [Finset.sum_mul]
      _ ≤ (12 * Real.tanh (Real.artanh K)) * (s * w i) :=
          mul_le_mul_of_nonneg_right (sum_fixCoef_le C hsz hκ0 (hJI i hi) (hJF i hi))
            (mul_nonneg (by linarith) (hwpos i).le)
      _ = (12 * Real.tanh (Real.artanh K) * s) * w i := by ring
  have hμ : ∀ i ∈ J, ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG UGroup.su2) (fixH C h β i) i g x ∂μ₂ = ∫ x, g x ∂μ₂ :=
    fun i hi g hg => fix_invariantH C hh ch β (hJF i hi) _ (fun f hf => hh.gibbs_invariant i hf) hg
  have hν : ∀ i ∈ J, ∀ g : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ, Continuous g →
      ∫ x, Kop (haarG UGroup.su2) (fixH C h β i) i g x ∂ν = ∫ x, g x ∂ν :=
    fun i hi g hg => fix_invariantH C hh ch β (hJF i hi) _ (fun f hf =>
      slab_invariantH hh hβ hRL hL1 hS1 _ (by rw [hkk]; exact (hJI i hi 0).1)
        (by rw [hkk]; exact (hJI i hi 0).2) hf) hg
  -- the observable, read off the frozen configuration
  let g₀ : GaugeConfig UGroup.su2 (RTorus (2 * L) S) → ℝ := fun U => pt h (C.freeze U) p₀
  have hg : Continuous g₀ := (hh.cont_pt p₀).comp C.continuous_freeze
  have hgf : ∀ U, g₀ (C.gfix U) = pt h U p₀ := fun U => by
    show pt h (C.freeze (C.gfix U)) p₀ = _
    rw [C.freeze_gfix, pt_gfix C ch]
  have hδ0 : ∀ j, 0 ≤ δ j := by intro j; simp only [δ]; split_ifs <;> [exact hMh; exact le_rfl]
  have hosc : LipBound dq g₀ δ := by
    intro x j t
    show |pt h (C.freeze (update x j t)) p₀ - pt h (C.freeze x) p₀| ≤ δ j * dq t (x j)
    by_cases hF : C.Frozen j
    · rw [C.freeze_update_frozen x hF, sub_self, abs_zero]
      exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
    · rw [C.freeze_update x hF]
      by_cases hj : j ∈ plaqSupp p₀
      · simp only [δ, if_pos (And.intro hj hF)]
        have h1 := dq_hol (rt_shift_ne hT2 hS1) p₀ (C.freeze x) j t
        have e : C.freeze x j = x j := by simp [Coord.freeze, hF]
        rw [e] at h1
        exact (hLh _ _).trans (mul_le_mul_of_nonneg_left h1 hMh)
      · rw [pt_update_of_not_mem p₀ _ j t hj, sub_self, abs_zero]
        exact mul_nonneg (hδ0 j) (dq_nonneg _ _)
  have key := compare_metric (d := dq) (k := fun i => fixH C h β i) (c := C.fixCoef (Real.artanh K))
    (θ := 12 * Real.tanh (Real.artanh K) * s) dq_le_two (haarG UGroup.su2) hJ hK (by rw [hκ]; exact hθ) hθ' hwpos hwb μ₂ ν hμ hν hg hδ0 hosc
  have hμg : ∫ x, g₀ x ∂μ₂ = ∫ U, pt h U p₀ ∂(gibbs h (RTorus (2 * L) S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
  have hνg : ∫ x, g₀ x ∂ν
      = ∫ U, pt h U (homP cov p₀) ∂(gibbs h (RTorus L S) β) := by
    rw [integral_map (hgm _) hg.aestronglyMeasurable]; simp only [hgf]
    rw [integral_map (continuous_slabMap _ _).measurable.aemeasurable
      (hh.cont_pt p₀).aestronglyMeasurable]
    congr 1; funext U
    rw [← pt_pullback cov_shift]
    apply pt_congr; intro ℓ hℓ
    have : kk p₀.site.1 R ℓ ≤ 2 * R := by
      rw [hkk]; rcases hk0 ℓ hℓ 0 with h | h <;> omega
    simp only [slabMap, if_pos this]
  rw [hμg, hνg] at key
  refine key.trans ?_
  have hP : Phi w δ ≤ 4 * Mh * (s⁻¹) ^ (R - 1) := by
    unfold Phi
    rw [← Finset.sum_subset (Finset.subset_univ (plaqSupp p₀)) (f := fun j => w j * δ j)
      (fun j _ hj => by simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ _ => hj h.1), mul_zero])]
    calc ∑ j ∈ plaqSupp p₀, w j * δ j ≤ ∑ j ∈ plaqSupp p₀, (s⁻¹) ^ (R - 1) * Mh := by
          apply Finset.sum_le_sum; intro j hj
          by_cases hF : C.Frozen j
          · simp only [δ, if_neg (fun h : j ∈ plaqSupp p₀ ∧ ¬ C.Frozen j => h.2 hF), mul_zero]
            positivity
          · simp only [δ, if_pos (And.intro hj hF), w, if_neg hF]
            apply mul_le_mul_of_nonneg_right _ hMh
            apply pow_le_pow_of_le_one hsinv0.le hsinv1
            unfold depth
            apply Finset.le_inf'
            intro μ _
            unfold dep
            rcases hk0 j hj μ with h | h <;> rw [h] <;> omega
      _ = (plaqSupp p₀).card * ((s⁻¹) ^ (R - 1) * Mh) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((s⁻¹) ^ (R - 1) * Mh) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast card_plaqSupp_le p₀
      _ = 4 * Mh * (s⁻¹) ^ (R - 1) := by ring
  linarith

theorem Fh_bound_near (hh : Term (G := UGroup.su2) h) (ch : Cls (G := UGroup.su2) h) (N : Near h r B β₀ ω ℓ) {L : ℕ} [NeZero L]
    {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] {K Mh s : ℝ} (hKn : CC (6 * ω) * β₀ + ℓ ≤ K) (hK1 : K < 1) (hMh : 0 ≤ Mh)
    (hLh : ∀ x y, |h x - h y| ≤ Mh * dq x y) (hs : 1 ≤ s) (hθ : 12 * K * s < 1)
    {R : ℕ} (hR : 2 ≤ R) (hRL : 2 * R + 1 ≤ L) (hS : ∀ k, 2 * R + 1 ≤ S k) :
    |Fh (G := UGroup.su2) h L S B| ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) * (8 * Mh * (s⁻¹) ^ (R - 1))) * B := by
  have hbd : ∀ b ∈ Ico (0 : ℝ) B, ‖∑ p : Plaquette (RTorus (2 * L) S),
        (∫ U, pt h U p ∂(gibbs (G := UGroup.su2) h (RTorus (2 * L) S) b)
          - ∫ U, pt h U (homP cov p) ∂(gibbs (G := UGroup.su2) h (RTorus L S) b))‖
        ≤ (Fintype.card (Plaquette (RTorus (2 * L) S)) : ℝ) * (8 * Mh * (s⁻¹) ^ (R - 1)) := by
    intro b hb
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ =>
      plaq_compare_near hh ch N hb.1 hb.2.le hKn hK1 hMh hLh hs hθ hR hRL hS p).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun b _ => (hh.hasDerivAt_Fh (L := L) (S := S) b).hasDerivWithinAt) hbd B ⟨N.B0.le, le_rfl⟩
  rw [Fh_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this
  exact this

theorem abs_ht_sub_le (x y : S2) : |ht x - ht y| ≤ dq x y := by
  have e : ∀ z : S2, ht z = ⟪(1 : ℍ[ℝ]), qt z⟫_ℝ := fun z => by
    unfold ht; rw [trace_eq, real_inner_comm, inner_one_left]; ring
  rw [e, e, ← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  rw [norm_one, one_mul]; rfl

/-- **The defect of a weight that is almost Wilson's.** `log f - β₀ ht` oscillates by at most `ω` and has Lipschitz constant `ℓ`. -/
theorem near_defect {f : S2 → ℝ} (hc : Continuous f) (hf : ∀ x, 0 < f x) (cf : TrackF.IsClass f) {β₀ ω ℓ K s : ℝ} (hβ : 0 ≤ β₀)
    (hβ1 : 6 * β₀ ≤ 2) (hl : 0 ≤ ℓ)
    (ho : ∀ x y, (Real.log (f x) - β₀ * ht x) - (Real.log (f y) - β₀ * ht y) ≤ ω)
    (hL : ∀ x y, |(Real.log (f x) - β₀ * ht x) - (Real.log (f y) - β₀ * ht y)| ≤ ℓ * dq x y)
    (hK : CC (6 * ω) * β₀ + ℓ ≤ K) (hK1 : K < 1) (hs : 1 ≤ s) (hθ : 12 * K * s < 1) {L : ℕ} (hL6 : 6 ≤ L) :
    |TrackF.defectW UGroup.su2 f L| ≤ 6 * (2 * (L : ℝ)) ^ 4 * (8 * (β₀ + ℓ) * (s⁻¹) ^ ((L - 1) / 2 - 1)) := by
  haveI : NeZero L := ⟨by omega⟩
  have hω : 0 ≤ ω := by simpa using ho 1 1
  have clog : Continuous fun x => Real.log (f x) := hc.log fun x => (hf x).ne'
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn (s := (Set.univ : Set S2)) ⟨1, trivial⟩ clog.continuousOn
  have hp' : ∀ x, Real.log (f x) ≤ Real.log (f p) := fun x => hp (Set.mem_univ x)
  set B := β₀ + ω + 1 with hB
  have hB0 : 0 < B := by positivity
  set h : S2 → ℝ := fun x => (Real.log (f p) - Real.log (f x)) / B with hh
  have hBh : ∀ x, B * h x = Real.log (f p) - Real.log (f x) := fun x => by simp only [hh]; field_simp
  have hT : Term (G := UGroup.su2) h := by
    refine ⟨(continuous_const.sub clog).div_const _, fun x => div_nonneg (sub_nonneg.2 (hp' x)) hB0.le, fun x => ?_⟩
    simp only [hh]
    rw [div_le_iff₀ hB0]
    have h1 := ho p x
    have h2 := (abs_le.1 ((abs_ht_sub_le p x).trans (dq_le_two p x))).2
    have h3 := mul_le_mul_of_nonneg_left h2 hβ
    rw [hB]; linarith
  have ch : Cls (G := UGroup.su2) h := fun g u => by simp only [hh, cf g u]
  have N : Near h (fun x => Real.log (f x) - β₀ * ht x) B β₀ ω ℓ :=
    ⟨clog.sub (continuous_const.mul cont_ht), ⟨Real.log (f p), fun x => by rw [hBh]; ring⟩, ho, hL, hB0, hβ, hβ1, hl⟩
  have hLh : ∀ x y, |h x - h y| ≤ (β₀ + ℓ) / B * dq x y := fun x y => by
    have e : h x - h y = -((β₀ * (ht x - ht y)) + ((Real.log (f x) - β₀ * ht x) - (Real.log (f y) - β₀ * ht y))) / B := by
      simp only [hh]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hB0, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hB0.le
    rw [abs_mul, abs_of_nonneg hβ, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_ht_sub_le x y) hβ) (hL x y)
  have he : ∀ x, f x = Real.exp (Real.log (f p)) * Real.exp (-(B * h x)) := fun x => by
    rw [← Real.exp_add, hBh]
    ring_nf
    exact (Real.exp_log (hf x)).symm
  have hS' : ∀ k, 2 * ((L - 1) / 2) + 1 ≤ Ssp L k := by
    intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [defectW_eq (G := UGroup.su2) hT he L]
  refine (Fh_bound_near hT ch N hK hK1 (Mh := (β₀ + ℓ) / B) (by positivity) hLh hs hθ (R := (L - 1) / 2) (by omega) (by omega)
    hS').trans (le_of_eq ?_)
  rw [Dob.Seed.card_plaq_seed]
  field_simp

end YangMills.TrackHE

#print axioms YangMills.TrackHE.near_defect
