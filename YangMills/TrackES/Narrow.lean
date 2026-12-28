import YangMills.TrackES.Gibbs

/-!
# Track ES, part 2: every narrow weight has a small defect, uniformly

* `osc_half`: a weight of width `κ` has `log f` oscillating by at most `κ π²/2` (Track F has `κ π²`).
* `narrow_defect`: every continuous positive weight of width at most `1/50`, on every group with a covering torus, has
  defect at most `10⁻⁷` on every box `L ≥ 1024`. `narrow_defect_small`: at most `δ` on every box `L ≥ L₁(δ)`.
  Strong coupling only; no class function or positive-definiteness is assumed.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology Function
open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Dob.Wilson Dob.Geom Dob.Seed YangMills.TrackF

noncomputable section

namespace YangMills.TrackES

section osc

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- **Oscillation with the sharp constant.** Sum the second differences from a maximum outwards. -/
theorem osc_half {T : MaxTorus G} {f : G → ℝ} {κ : ℝ} (h : Curv T f κ) (hκ : 0 ≤ κ)
    (hc : Continuous f) (hf : ∀ x, 0 < f x) (x y : G) :
    Real.log (f x) - Real.log (f y) ≤ κ * Real.pi ^ 2 / 2 := by
  have hL : Continuous fun x => Real.log (f x) := hc.log fun x => (hf x).ne'
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G), trivial⟩ hL.continuousOn
  have hmax : ∀ z, Real.log (f z) ≤ Real.log (f x0) := fun z => hx0 (Set.mem_univ z)
  obtain ⟨u, s, hs, hk⟩ := T.cover (y * x0⁻¹)
  have h4 : s ^ 2 ≤ Real.pi ^ 2 := sq_le_sq' (abs_le.1 hs).1 (abs_le.1 hs).2
  have hγ : T.γ 0 = 1 := by have := T.map_add 0 0; rw [add_zero] at this; exact left_eq_mul.1 this
  set b : ℝ → ℝ := fun t => Real.log (f (u * T.γ t * u⁻¹ * x0)) with hb
  have b0 : b 0 = Real.log (f x0) := by simp [hb, hγ]
  have bs : b s = Real.log (f y) := by simp only [hb]; rw [← hk, inv_mul_cancel_right]
  have hsec : ∀ t r, -(κ * r ^ 2) ≤ b (r + t) + b (-r + t) - 2 * b t := by
    intro t r
    have := h u r (u * T.γ t * u⁻¹ * x0)
    have e : ∀ r, u * T.γ r * u⁻¹ * (u * T.γ t * u⁻¹ * x0) = u * T.γ (r + t) * u⁻¹ * x0 := by
      intro r; rw [T.map_add]; group
    rwa [e, e] at this
  have key : ∀ n : ℕ, Real.log (f x0) - Real.log (f y) ≤
      κ * Real.pi ^ 2 / 2 + κ * Real.pi ^ 2 / 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    set r := s / ((n : ℝ) + 1) with hr
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have d1 : ∀ k : ℕ, -(((k : ℝ) + 1) * (κ * r ^ 2)) ≤ b (((k : ℝ) + 1) * r) - b (k * r) := by
      intro k
      induction k with
      | zero =>
        have h1 := hsec 0 r
        have h2 : b (-r + 0) ≤ b 0 := by rw [b0]; exact hmax _
        have e : ((0 : ℕ) : ℝ) * r = 0 := by simp
        rw [e]
        have e' : (((0 : ℕ) : ℝ) + 1) * r = r + 0 := by push_cast; ring
        rw [e']; push_cast; linarith
      | succ k ih =>
        have h1 := hsec (((k : ℝ) + 1) * r) r
        rw [show -r + ((k : ℝ) + 1) * r = k * r by ring] at h1
        push_cast
        rw [show ((k : ℝ) + 1 + 1) * r = r + ((k : ℝ) + 1) * r by ring]
        linarith
    have d2 : ∀ k : ℕ, -((k : ℝ) * (k + 1) / 2 * (κ * r ^ 2)) ≤ b (k * r) - b 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := d1 k
        push_cast
        nlinarith
    have h1 := d2 (n + 1)
    have e : ((n + 1 : ℕ) : ℝ) * r = s := by rw [hr]; push_cast; field_simp
    rw [e, bs, b0] at h1
    have e2 : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1) / 2 * (κ * r ^ 2)
        = κ * s ^ 2 / 2 * (1 + 1 / ((n : ℝ) + 1)) := by rw [hr]; push_cast; field_simp
    rw [e2] at h1
    have h5 : κ * s ^ 2 / 2 * (1 + 1 / ((n : ℝ) + 1)) ≤ κ * Real.pi ^ 2 / 2 * (1 + 1 / ((n : ℝ) + 1)) := by
      gcongr
    linarith
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (κ * Real.pi ^ 2 / 2)
  have ht2 := ht.const_add (κ * Real.pi ^ 2 / 2)
  rw [mul_zero, add_zero] at ht2
  linarith [ge_of_tendsto' ht2 key, hmax x]

end osc

variable {d : ℕ} {G : UGroup d}

/-! ## From a weight to a potential -/

theorem prod_eq {X : Type} [Lattice4D X] [Fintype X] {f h : G.carrier → ℝ} {c β : ℝ}
    (hf : ∀ x, f x = Real.exp c * Real.exp (-(β * h x))) :
    ∫ U, ∏ p : Plaquette X, f (plaquetteHolonomy U p) ∂(haarConfigG G (Site := X))
      = Real.exp (Fintype.card (Plaquette X) * c) * Zh h X β := by
  unfold Zh
  rw [← integral_const_mul]
  congr 1; funext U
  simp only [hf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
    ← Real.exp_nat_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  rfl

/-- Lattice isomorphisms that keep the directions preserve the partition function. -/
theorem Zh_iso {X Y : Type} [Lattice4D X] [Lattice4D Y] [Fintype X] [Fintype Y] (φ : X ≃ Y)
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ) (h : G.carrier → ℝ) (β : ℝ) :
    Zh h X β = Zh h Y β := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Link Y => haarG G) (LSymm.linkMap φ (Equiv.refl _))
  have h1 := hmp.integral_comp' (g := fun V : GaugeConfig G Y => Real.exp (-(β * act h V)))
  unfold Zh haarConfigG
  refine Eq.trans ?_ h1
  congr 1; funext U
  set V := MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (LSymm.linkMap φ (Equiv.refl _)) U with hV
  have hUV : U = fun ℓ => V (LSymm.linkMap φ (Equiv.refl _) ℓ) := by
    funext ℓ
    exact (Equiv.piCongrLeft_apply_apply (fun _ => G.carrier) (LSymm.linkMap φ (Equiv.refl _)) U ℓ).symm
  have ha : act h U = act h V := by
    unfold act
    rw [← (plaqEquiv X).symm.sum_comp, ← (plaqEquiv Y).symm.sum_comp, Fintype.sum_prod_type,
      Fintype.sum_prod_type, ← φ.sum_comp]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ => ?_
    rw [hUV]
    simp only [pt, plaquetteHolonomy, plaqEquiv, LSymm.linkMap, Equiv.coe_fn_mk, Equiv.refl_apply,
      Equiv.coe_fn_symm_mk, hφ]
  rw [ha]

theorem ZW_eq {f h : G.carrier → ℝ} {c β : ℝ} (hf : ∀ x, f x = Real.exp c * Real.exp (-(β * h x)))
    {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] :
    ZW G f 1 (Fin.cons n S : Fin 4 → ℕ)
      = Real.exp (Fintype.card (Plaquette (RTorus n S)) * c) * Zh h (RTorus n S) β := by
  have hN : ∀ μ, 0 < (Fin.cons n S : Fin 4 → ℕ) μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne _)
  have hc : Fintype.card (Plaquette (RTorus n S)) = Fintype.card (Plaquette (QTorus (Fin.cons n S : Fin 4 → ℕ))) := by
    rw [card_plaquette, card_plaquette, Fintype.card_congr (rq n S)]
  unfold ZW
  rw [dif_pos hN, hc, Zh_iso (rq n S) rq_shift h β, ← prod_eq hf]
  simp only [twist, ite_self, one_mul]

/-- The defect does not see the normalization of the weight. -/
theorem defectW_eq {f h : G.carrier → ℝ} (hh : Term h) {c β : ℝ}
    (hf : ∀ x, f x = Real.exp c * Real.exp (-(β * h x))) (L : ℕ) [NeZero L] :
    defectW G f L = Fh h L (Ssp L) β := by
  have e1 : ZW G f 1 ![L, 2 * L, 2 * L, 2 * L] = _ := ZW_eq (n := L) (S := Ssp L) hf
  have e2 : ZW G f 1 ![2 * L, 2 * L, 2 * L, 2 * L] = _ := ZW_eq (n := 2 * L) (S := Ssp L) hf
  have hc : (Fintype.card (Plaquette (RTorus (2 * L) (Ssp L))) : ℝ)
      = 2 * Fintype.card (Plaquette (RTorus L (Ssp L))) := by
    rw [card_plaquette, card_plaquette]
    simp only [Fintype.card_prod, ZMod.card]
    push_cast; ring
  unfold defectW E8.seed0 Fh
  beta_reduce
  rw [e1, e2, Real.log_mul (Real.exp_pos _).ne' (hh.Zh_pos β).ne',
    Real.log_mul (Real.exp_pos _).ne' (hh.Zh_pos β).ne', Real.log_exp, Real.log_exp, hc]
  ring

/-! ## The uniform bound -/

/-- The bound for the box `2 R + 1` or `2 R + 2`. -/
def err (R : ℕ) : ℝ := 615 * ((R : ℝ) + 1) ^ 4 * (10 / 11 : ℝ) ^ (R - 1)

theorem err_succ {R : ℕ} (hR : 511 ≤ R) : err (R + 1) ≤ err R := by
  have h : (511 : ℝ) ≤ R := by exact_mod_cast hR
  have e : (10 / 11 : ℝ) ^ (R + 1 - 1) = (10 / 11 : ℝ) ^ (R - 1) * (10 / 11) := by
    rw [← pow_succ]; congr 1; omega
  unfold err
  rw [e]
  have h1 : ((R : ℝ) + 1 + 1) ^ 4 * (10 / 11) ≤ ((R : ℝ) + 1) ^ 4 := by
    have : (R : ℝ) + 1 + 1 ≤ 513 / 512 * ((R : ℝ) + 1) := by linarith
    calc ((R : ℝ) + 1 + 1) ^ 4 * (10 / 11) ≤ (513 / 512 * ((R : ℝ) + 1)) ^ 4 * (10 / 11) := by gcongr
      _ = ((513 / 512) ^ 4 * (10 / 11)) * ((R : ℝ) + 1) ^ 4 := by ring
      _ ≤ 1 * ((R : ℝ) + 1) ^ 4 := by gcongr; norm_num
      _ = _ := one_mul _
  have h2 : (0 : ℝ) < (10 / 11 : ℝ) ^ (R - 1) := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]

theorem err_le {R : ℕ} (hR : 511 ≤ R) : err R ≤ 1 / 10 ^ 7 := by
  induction R, hR using Nat.le_induction with
  | base =>
    have h : (10 / 11 : ℝ) ^ 510 ≤ (0.386 : ℝ) ^ 51 := by
      rw [show 510 = 10 * 51 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) 51
    calc err 511 = 615 * 512 ^ 4 * (10 / 11 : ℝ) ^ 510 := by unfold err; norm_num
      _ ≤ 615 * 512 ^ 4 * (0.386 : ℝ) ^ 51 := by gcongr
      _ ≤ _ := by norm_num
  | succ R hR ih => exact (err_succ hR).trans ih

theorem err_tendsto : Tendsto err atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4
    (show |(10 / 11 : ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)).comp (tendsto_add_atTop_nat 1)
  have := ht.const_mul (615 * (11 / 10) ^ 2)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  simp only [Function.comp, err, Nat.add_sub_cancel]
  push_cast
  rw [pow_succ, pow_succ]; ring

/-- **Every narrow weight has a small defect**, with a bound that depends on the box only. -/
theorem narrow_bound {T : MaxTorus G.carrier} {f : G.carrier → ℝ} (hc : Continuous f)
    (hf : ∀ x, 0 < f x) (hT : Curv T f (1 / 50)) {L : ℕ} (hL : 6 ≤ L) :
    |defectW G f L| ≤ err ((L - 1) / 2) := by
  haveI : NeZero L := ⟨by omega⟩
  have hpi := Real.pi_lt_d4
  have hp0 := Real.pi_gt_three
  have hL' : Continuous fun x => Real.log (f x) := hc.log fun x => (hf x).ne'
  obtain ⟨x0, -, hx0⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : G.carrier), trivial⟩ hL'.continuousOn
  set β : ℝ := 1 / 50 * Real.pi ^ 2 / 4 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 0.0494 := by rw [hβ]; nlinarith
  set h : G.carrier → ℝ := fun x => (Real.log (f x0) - Real.log (f x)) / β with hh
  have hT' : Term h := by
    refine ⟨(continuous_const.sub hL').div_const _,
      fun x => div_nonneg (sub_nonneg.2 (hx0 (Set.mem_univ x))) hβ0.le, fun x => ?_⟩
    simp only [hh]
    rw [div_le_iff₀ hβ0]
    refine (osc_half hT (by norm_num) hc hf x0 x).trans (le_of_eq ?_)
    rw [hβ]; ring
  have he : ∀ x, f x = Real.exp (Real.log (f x0)) * Real.exp (-(β * h x)) := fun x => by
    rw [← Real.exp_add]
    simp only [hh]
    rw [mul_div_cancel₀ _ hβ0.ne']
    ring_nf
    exact (Real.exp_log (hf x)).symm
  set R := (L - 1) / 2 with hR
  have hS : ∀ k, 1 < Ssp L k := by intro k; fin_cases k <;> simp [Ssp] <;> omega
  rw [defectW_eq hT' he L]
  refine (hT'.Fh_bound (s := 11 / 10) (R := R) hβ0.le (by norm_num) (by linarith) (by omega)
    (by omega) hS).trans ?_
  rw [card_plaq_seed]
  have h1 : (L : ℝ) ≤ 2 * ((R : ℝ) + 1) := by exact_mod_cast (by omega : L ≤ 2 * (R + 1))
  have h2 : (2 * (L : ℝ)) ^ 4 ≤ (4 * ((R : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
  rw [show ((11 / 10 : ℝ))⁻¹ = 10 / 11 by norm_num]
  have hq : (0 : ℝ) < (10 / 11 : ℝ) ^ (R - 1) := by positivity
  calc 6 * (2 * (L : ℝ)) ^ 4 * (8 * (10 / 11 : ℝ) ^ (R - 1)) * β
      ≤ 6 * (4 * ((R : ℝ) + 1)) ^ 4 * (8 * (10 / 11 : ℝ) ^ (R - 1)) * 0.0494 := by gcongr
    _ = (6 * 256 * 8 * 0.0494) * (((R : ℝ) + 1) ^ 4 * (10 / 11 : ℝ) ^ (R - 1)) := by ring
    _ ≤ 615 * (((R : ℝ) + 1) ^ 4 * (10 / 11 : ℝ) ^ (R - 1)) := by gcongr; norm_num
    _ = err R := by unfold err; ring

/-- **Explicit form**: defect at most `10⁻⁷` on every box of side at least 1024. -/
theorem narrow_defect {T : MaxTorus G.carrier} {f : G.carrier → ℝ} (hc : Continuous f)
    (hf : ∀ x, 0 < f x) {κ : ℝ} (hκ : κ ≤ 1 / 50) (hT : Curv T f κ) {L : ℕ} (hL : 1024 ≤ L) :
    defectW G f L ≤ 1 / 10 ^ 7 :=
  (le_abs_self _).trans ((narrow_bound hc hf (hT.mono hκ) (by omega)).trans (err_le (by omega)))

/-- **Any accuracy**: one box size serves all narrow weights. -/
theorem narrow_defect_small {δ : ℝ} (hδ : 0 < δ) : ∃ L₁ : ℕ, ∀ {d : ℕ} (G : UGroup d)
    (T : MaxTorus G.carrier) (f : G.carrier → ℝ), Continuous f → (∀ x, 0 < f x) → Curv T f (1 / 50) →
    ∀ L, L₁ ≤ L → |defectW G f L| ≤ δ := by
  obtain ⟨R₀, h⟩ := eventually_atTop.1 (err_tendsto.eventually (ge_mem_nhds hδ))
  exact ⟨2 * R₀ + 6, fun G T f hc hf hT L hL =>
    (narrow_bound hc hf hT (by omega)).trans (h _ (by omega))⟩

end YangMills.TrackES

#print axioms YangMills.TrackES.narrow_defect
#print axioms YangMills.TrackES.narrow_defect_small
