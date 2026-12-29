import YangMills.TrackBB.Partial

/-!
# Track BB, the convergence criterion for complex activities

A finite family of continuous `φ p : (I → S) → ℂ`, `φ p` depending on the coordinates in `A p` only,
`|φ p| ≤ R`, `|A p| ≤ k + 1`, each coordinate in at most `K` of the `A p`. If
`2 K R ≤ δ cos(δ/2)^k` for some `δ ≤ 2`, then `∫ exp (Σ φ p) ≠ 0`, with every coordinate frozen or
integrated (`good_all`), and one factor `g` costs at most `cos(δ/2)^{-(k+1)} sup |g|` (`insert_bound`).

The proof is an induction on the set of integrated coordinates, of Dobrushin type: no sum over
polymers is taken. The sector estimate one coordinate at a time follows A. Barvinok
("Computing the partition function of a polynomial on the Boolean cube").
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Function

namespace YangMills.TrackBB

variable {I : Type*} [Fintype I] [DecidableEq I] {S : Type*}
variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S]
variable (σ : Measure S) [IsProbabilityMeasure σ]

/-- Non-zero, and changing one frozen coordinate multiplies by `e^w`, `|w| ≤ δ`. -/
def Good (δ : ℝ) (Λ : Finset I) (f : (I → S) → ℂ) : Prop :=
  ∀ V, PI σ Λ f V ≠ 0 ∧ ∀ j ∉ Λ, ∀ x, ∃ w : ℂ, ‖w‖ ≤ δ ∧
    PI σ Λ f (update V j x) = Complex.exp w * PI σ Λ f V

variable {σ} {δ : ℝ}

theorem Good.sector {Λ : Finset I} {f : (I → S) → ℂ} (hf : Continuous f) (hδ : δ ≤ 2)
    (h : Good σ δ Λ f) {j : I} (hj : j ∉ Λ) (V : I → S) :
    Real.cos (δ / 2) * ∫ x, ‖PI σ Λ f (update V j x)‖ ∂σ ≤ ‖PI σ (insert j Λ) f V‖ := by
  rw [PI_insert σ hj hf]
  refine YangMills.TrackBB.sector σ
    ((continuous_PI σ Λ hf).comp (continuous_const.update j continuous_id)) hδ fun x y => ?_
  obtain ⟨w, hw, e⟩ := (h (update V j y)).2 j hj x
  exact ⟨w, hw, by simpa using e⟩

theorem Good.insert_ne {Λ : Finset I} {f : (I → S) → ℂ} (hf : Continuous f) (hδ : δ ≤ 2)
    (hc : 0 < Real.cos (δ / 2)) (h : Good σ δ Λ f) {j : I} (hj : j ∉ Λ) (V : I → S) :
    PI σ (insert j Λ) f V ≠ 0 := by
  have h1 := h.sector hf hδ hj V
  have hcont : Continuous fun x => ‖PI σ Λ f (update V j x)‖ :=
    ((continuous_PI σ Λ hf).comp (continuous_const.update j continuous_id)).norm
  have h2 : 0 < ∫ x, ‖PI σ Λ f (update V j x)‖ ∂σ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ => norm_nonneg _) (integrable_cont σ hcont)]
    have : Function.support (fun x => ‖PI σ Λ f (update V j x)‖) = Set.univ := by
      ext x; simpa using (h (update V j x)).1
    rw [this]; simp
  exact norm_pos_iff.1 ((mul_pos hc h2).trans_le h1)

theorem chain {f : (I → S) → ℂ} (hf : Continuous f) (hδ : δ ≤ 2)
    (hc : 0 ≤ Real.cos (δ / 2)) {Λ B : Finset I} (hd : Disjoint B Λ)
    (h : ∀ C, C ⊂ B → Good σ δ (C ∪ Λ) f) (V : I → S) :
    Real.cos (δ / 2) ^ B.card * PI σ B (fun W => ‖PI σ Λ f W‖) V ≤ ‖PI σ (B ∪ Λ) f V‖ := by
  have hN : Continuous fun W => ‖PI σ Λ f W‖ := (continuous_PI σ Λ hf).norm
  induction B using Finset.induction_on generalizing V with
  | empty => rw [PI_empty]; simp
  | insert j B hj ih =>
    rw [Finset.disjoint_insert_left] at hd
    have hg := h B (Finset.ssubset_insert hj)
    have hjB : j ∉ B ∪ Λ := by simp [hj, hd.1]
    have ih' := fun V => ih hd.2 (fun C hC => h C (hC.trans (Finset.ssubset_insert hj))) V
    rw [Finset.insert_union, Finset.card_insert_of_notMem hj, PI_insert σ hj hN]
    refine le_trans ?_ (hg.sector hf hδ hjB V)
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [← integral_const_mul]
    have hu : Continuous fun x : S => update V j x := continuous_const.update j continuous_id
    exact integral_mono (integrable_cont σ (((continuous_PI σ B hN).comp hu).const_mul _))
      (integrable_cont σ ((continuous_PI σ _ hf).comp hu).norm) fun x => ih' _

/-- **Inserting a local factor.** -/
theorem insert_bound {f g : (I → S) → ℂ} (hf : Continuous f) (hg : Continuous g) (hδ : δ ≤ 2)
    (hc : 0 < Real.cos (δ / 2)) {A Λ : Finset I} (hA : Dep A g) {M : ℝ} (hM : ∀ U, ‖g U‖ ≤ M)
    {k : ℕ} (hk : (Λ ∩ A).card ≤ k) (h : ∀ C, C ⊂ Λ → Good σ δ C f) (V : I → S) :
    Real.cos (δ / 2) ^ k * ‖PI σ Λ (fun U => g U * f U) V‖ ≤ M * ‖PI σ Λ f V‖ := by
  set c := Real.cos (δ / 2)
  have hc1 : c ≤ 1 := Real.cos_le_one _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM V)
  set B := Λ ∩ A with hB
  set Λ' := Λ \ A with hΛ'
  have hd : Disjoint B Λ' := by
    rw [Finset.disjoint_left]; intro x hx hx'
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have hU : Λ = B ∪ Λ' := by
    ext x; simp only [hB, hΛ', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd' : Disjoint Λ' A := Finset.sdiff_disjoint
  have hcont : Continuous fun U => g U * f U := hg.mul hf
  have h1 : ‖PI σ Λ (fun U => g U * f U) V‖ ≤ M * PI σ B (fun W => ‖PI σ Λ' f W‖) V := by
    rw [hU, PI_union σ hd hcont]
    unfold PI
    rw [← integral_const_mul]
    have hp : Continuous fun U : I → S => B.piecewise U V :=
      (continuous_piecewise₂ _).comp (continuous_id.prodMk continuous_const)
    refine (norm_integral_le_integral_norm _).trans (integral_mono
      (integrable_cont _ ((continuous_PI σ Λ' hcont).comp hp).norm)
      (integrable_cont _ (((continuous_PI σ Λ' hf).comp hp).norm.const_mul M)) fun U => ?_)
    change ‖PI σ Λ' (fun U => g U * f U) _‖ ≤ M * ‖PI σ Λ' f _‖
    rw [PI_mul_of_dep σ hA hd', norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have h2 := chain (σ := σ) (Λ := Λ') (B := B) hf hδ hc.le hd (fun C hC => h _ (by
    rw [hU]
    refine ⟨Finset.union_subset_union_left hC.1, fun hs => hC.2 fun x hx => ?_⟩
    rcases Finset.mem_union.1 (hs (Finset.mem_union_left _ hx)) with h | h
    · exact h
    · exact absurd h (Finset.disjoint_left.1 hd hx))) V
  rw [← hU] at h2
  have hPI0 : 0 ≤ PI σ B (fun W => ‖PI σ Λ' f W‖) V := integral_nonneg fun _ => norm_nonneg _
  calc c ^ k * ‖PI σ Λ (fun U => g U * f U) V‖
      ≤ c ^ B.card * (M * PI σ B (fun W => ‖PI σ Λ' f W‖) V) :=
        mul_le_mul (pow_le_pow_of_le_one hc.le hc1 hk) h1 (norm_nonneg _) (by positivity)
    _ = M * (c ^ B.card * PI σ B (fun W => ‖PI σ Λ' f W‖) V) := by ring
    _ ≤ M * ‖PI σ Λ f V‖ := mul_le_mul_of_nonneg_left h2 hM0

/-! ## The induction -/

variable {P : Type*} [Fintype P]

/-- Continuous, local, bounded by `R`. -/
def Adm (A : P → Finset I) (R : ℝ) (φ : P → (I → S) → ℂ) : Prop :=
  ∀ p, Continuous (φ p) ∧ Dep (A p) (φ p) ∧ ∀ U, ‖φ p U‖ ≤ R

/-- The weight `exp (Σ φ p)`. -/
def wt (φ : P → (I → S) → ℂ) (U : I → S) : ℂ := Complex.exp (∑ p, φ p U)

theorem continuous_wt {φ : P → (I → S) → ℂ} (h : ∀ p, Continuous (φ p)) : Continuous (wt φ) :=
  Complex.continuous_exp.comp (continuous_finsetSum _ fun p _ => h p)

/-- **The criterion.** -/
theorem good_all {A : P → Finset I} {R : ℝ} {k K : ℕ} (hδ : δ ≤ 2)
    (hc : 0 < Real.cos (δ / 2)) (hk : ∀ p, (A p).card ≤ k + 1)
    (hK : ∀ j, (Finset.univ.filter fun p => j ∈ A p).card ≤ K) (hR0 : 0 ≤ R)
    (hR : 2 * K * R ≤ δ * Real.cos (δ / 2) ^ k) (Λ : Finset I) :
    ∀ φ : P → (I → S) → ℂ, Adm A R φ → Good σ δ Λ (wt φ) := by
  set c := Real.cos (δ / 2) with hcdef
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
  -- non-vanishing on `Λ`, for every admissible family
  have hN : ∀ φ : P → (I → S) → ℂ, Adm A R φ → ∀ V, PI σ Λ (wt φ) V ≠ 0 := by
    intro φ hφ V
    have hcont := continuous_wt fun p => (hφ p).1
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · rw [PI_empty]; exact Complex.exp_ne_zero _
    · have := (ih _ (Finset.erase_ssubset hj) φ hφ).insert_ne hcont hδ hc
        (Finset.notMem_erase j Λ) V
      rwa [Finset.insert_erase hj] at this
  intro φ hφ V
  refine ⟨hN φ hφ V, fun j hj x => ?_⟩
  -- interpolate between the configuration at `V j` and at `x`
  let ψ : P → (I → S) → ℂ := fun p U => φ p (update U j x)
  let Δ : P → (I → S) → ℂ := fun p U => ψ p U - φ p U
  let θ : ℝ → P → (I → S) → ℂ := fun s p U => φ p U + s * Δ p U
  have hup : Continuous fun U : I → S => update U j x := continuous_id.update j continuous_const
  have hψc : ∀ p, Continuous (ψ p) := fun p => (hφ p).1.comp hup
  have hΔc : ∀ p, Continuous (Δ p) := fun p => (hψc p).sub (hφ p).1
  have hψd : ∀ p, Dep (A p) (ψ p) := fun p U i t hi => by
    simp only [ψ]
    by_cases hij : i = j
    · subst hij; rw [update_idem]
    · rw [update_comm hij, (hφ p).2.1 _ _ _ hi]
  have hΔd : ∀ p, Dep (A p) (Δ p) := fun p U i t hi => by
    simp only [Δ]; rw [hψd p U i t hi, (hφ p).2.1 U i t hi]
  have hΔb : ∀ p U, ‖Δ p U‖ ≤ 2 * R := fun p U => by
    refine (norm_sub_le _ _).trans ?_
    have h1 := (hφ p).2.2 U
    have h2 := (hφ p).2.2 (update U j x)
    simp only [ψ]; linarith
  have hΔ0 : ∀ p, j ∉ A p → ∀ U, Δ p U = 0 := fun p hp U => by
    simp only [Δ, ψ]; rw [(hφ p).2.1 U j x hp, sub_self]
  have hθ : ∀ s ∈ Set.Icc (0 : ℝ) 1, Adm A R (θ s) := fun s hs p => by
    refine ⟨(hφ p).1.add (continuous_const.mul (hΔc p)), fun U i t hi => ?_, fun U => ?_⟩
    · simp only [θ]; rw [(hφ p).2.1 U i t hi, hΔd p U i t hi]
    · have e : θ s p U = ((1 - s : ℝ) : ℂ) * φ p U + ((s : ℝ) : ℂ) * ψ p U := by
        simp only [θ, Δ]; push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs.1, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s)]
      have h1 := mul_le_mul_of_nonneg_left ((hφ p).2.2 U) (by linarith [hs.2] : 0 ≤ 1 - s)
      have h2 := mul_le_mul_of_nonneg_left ((hφ p).2.2 (update U j x)) hs.1
      simp only [ψ]; linarith
  let a : (I → S) → ℂ := fun U => ∑ p, φ p U
  let b : (I → S) → ℂ := fun U => ∑ p, Δ p U
  have hac : Continuous a := continuous_finsetSum _ fun p _ => (hφ p).1
  have hbc : Continuous b := continuous_finsetSum _ fun p _ => hΔc p
  have hw : ∀ (s : ℝ) U, wt (θ s) U = Complex.exp (a U + s * b U) := fun s U => by
    simp only [wt, θ, a, b]; rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hp : Continuous fun U : I → S => Λ.piecewise U V :=
    (continuous_piecewise₂ _).comp (continuous_id.prodMk continuous_const)
  have hder : ∀ (g : (I → S) → ℂ), Continuous g → ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => PI σ Λ (fun U => g U * wt (θ s) U) V)
        (PI σ Λ (fun U => g U * b U * wt (θ s) U) V) s := fun g hg s => by
    have := (hasDerivAt_expInt (Measure.pi fun _ : I => σ) (hg.comp hp) (hac.comp hp)
      (hbc.comp hp) (s : ℂ)).comp_ofReal
    simp only [PI, hw]; exact this
  have hF : ∀ s : ℝ, HasDerivAt (fun s : ℝ => PI σ Λ (wt (θ s)) V)
      (PI σ Λ (fun U => b U * wt (θ s) U) V) s := fun s => by
    simpa using hder (fun _ => 1) continuous_const s
  have hF' : Continuous fun s : ℝ => PI σ Λ (fun U => b U * wt (θ s) U) V :=
    continuous_iff_continuousAt.2 fun s => (hder b hbc s).continuousAt
  obtain ⟨w, hwδ, hwe⟩ := exp_path (δ := δ) hF hF' (fun s hs => hN _ (hθ s hs) V) (fun s hs => by
    have hcont := continuous_wt fun p => (hθ s hs p).1
    have hterm : ∀ p ∈ Finset.univ.filter (fun p => j ∈ A p),
        c ^ k * ‖PI σ Λ (fun U => Δ p U * wt (θ s) U) V‖ ≤ 2 * R * ‖PI σ Λ (wt (θ s)) V‖ := by
      intro p hpj
      have hpj' : j ∈ A p := by simpa using hpj
      refine insert_bound hcont (hΔc p) hδ hc (hΔd p) (hΔb p) ?_ (fun C hC => ih C hC _ (hθ s hs)) V
      have h1 : Λ ∩ A p ⊆ (A p).erase j := fun i hi => by
        rw [Finset.mem_inter] at hi
        exact Finset.mem_erase.2 ⟨fun e => hj (e ▸ hi.1), hi.2⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem hpj'] at h2
      have := hk p
      omega
    have hsum : PI σ Λ (fun U => b U * wt (θ s) U) V
        = ∑ p ∈ Finset.univ.filter (fun p => j ∈ A p), PI σ Λ (fun U => Δ p U * wt (θ s) U) V := by
      unfold PI
      have hi : ∀ p ∈ Finset.univ.filter (fun p => j ∈ A p), Integrable
          (fun U => (fun U => Δ p U * wt (θ s) U) (Λ.piecewise U V)) (Measure.pi fun _ : I => σ) :=
        fun p _ => integrable_cont _ (((hΔc p).mul hcont).comp hp)
      rw [← integral_finsetSum _ hi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      simp only [b]
      rw [Finset.sum_mul]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hpn => ?_).symm
      rw [hΔ0 p (by simpa using hpn), zero_mul]
    have hck : 0 < c ^ k := pow_pos hc k
    have hn := norm_nonneg (PI σ Λ (wt (θ s)) V)
    refine le_of_mul_le_mul_left ?_ hck
    rw [hsum]
    calc c ^ k * ‖∑ p ∈ Finset.univ.filter (fun p => j ∈ A p),
            PI σ Λ (fun U => Δ p U * wt (θ s) U) V‖
        ≤ c ^ k * ∑ p ∈ Finset.univ.filter (fun p => j ∈ A p),
            ‖PI σ Λ (fun U => Δ p U * wt (θ s) U) V‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hck.le
      _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => j ∈ A p), 2 * R * ‖PI σ Λ (wt (θ s)) V‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ K * (2 * R * ‖PI σ Λ (wt (θ s)) V‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK j) (by positivity)
      _ = 2 * K * R * ‖PI σ Λ (wt (θ s)) V‖ := by ring
      _ ≤ δ * c ^ k * ‖PI σ Λ (wt (θ s)) V‖ := mul_le_mul_of_nonneg_right hR hn
      _ = c ^ k * (δ * ‖PI σ Λ (wt (θ s)) V‖) := by ring)
  refine ⟨w, hwδ, ?_⟩
  have e0 : PI σ Λ (wt (θ 0)) V = PI σ Λ (wt φ) V := by
    congr 1; funext U; simp [wt, θ]
  have e1 : PI σ Λ (wt (θ 1)) V = PI σ Λ (wt φ) (update V j x) := by
    unfold PI
    congr 1; funext U
    have : Λ.piecewise U (update V j x) = update (Λ.piecewise U V) j x := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [Finset.piecewise, hj]
      · by_cases hiΛ : i ∈ Λ <;> simp [Finset.piecewise, hi, hiΛ]
    rw [this]; simp [wt, θ, Δ, ψ]
  rw [← e1, ← e0]; exact hwe

end YangMills.TrackBB
