import YangMills.TrackBF.Peierls

/-!
# Track BF.3: the ℤ₂ defect is at least `3 log 2 - 10⁻²⁹` for `β ≥ 1` and every `L ≥ 256`

* `Ztw_perm`: spatial axis symmetry of the twisted ℤ₂ partition function.
* `twistRatio_z2_le`: the Peierls bound for all seven nonzero twists.
* `z2_defect_lower`: `3 log 2 - 7 ε ≤ defect z2 β L`, `ε = 8 L⁴ (6 e^(-2β))^(2L)`, `β ≥ 0`, `L ≥ 2`.
* `z2_no_seed`: `1 ≤ β → ∀ L, ¬ SeedAt z2 β L`.
* `z2_not_stepDrop`: the step-scaling input of Track BH is false for ℤ₂ when `U > 3 log 2`.
* `z2_step_dichotomy`: for every `U`, step drop on `[0.058, U]` and a scale with defect `≤ U` at every
  coupling cannot both hold for ℤ₂.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackE (z2)
open YangMills.TrackH
open scoped Classical

namespace YangMills.TrackBF

/-! ## Spatial axis symmetry -/

section Perm

variable {N : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4))

/-- Relabelling of plaquettes, with the two directions sorted again. -/
def plq (p : Plaquette (QTorus N)) : Plaquette (QTorus (N ∘ π)) :=
  if h : π.symm p.dir1 < π.symm p.dir2 then ⟨qperm N π p.site, π.symm p.dir1, π.symm p.dir2, h⟩
  else ⟨qperm N π p.site, π.symm p.dir2, π.symm p.dir1,
    lt_of_le_of_ne (not_lt.1 h) fun e => p.h_lt.ne (π.symm.injective e).symm⟩

theorem plq_inj : Function.Injective (plq (N := N) π) := by
  rintro ⟨x, a, b, h⟩ ⟨y, c, d, h'⟩ e
  unfold plq at e
  split_ifs at e with h1 h2 h2 <;> simp only [Plaquette.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
  · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨-, rfl, rfl⟩ := e; exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨-, rfl, rfl⟩ := e; exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨rfl, rfl, rfl⟩ := e; rfl

theorem cob_plq (τ : Link (QTorus (N ∘ π)) → ZMod 2) (p : Plaquette (QTorus N)) :
    cob τ (plq π p) = cob (fun ℓ => τ ⟨qperm N π ℓ.site, π.symm ℓ.dir⟩) p := by
  have hs := fun μ => qperm_shift N π p.site μ
  unfold plq
  split_ifs with h
  · show _ + _ + _ + _ = _ + τ ⟨qperm N π (Lattice4D.shift _ _), _⟩ +
      τ ⟨qperm N π (Lattice4D.shift _ _), _⟩ + _
    rw [hs, hs]
  · show _ + _ + _ + _ = _ + τ ⟨qperm N π (Lattice4D.shift _ _), _⟩ +
      τ ⟨qperm N π (Lattice4D.shift _ _), _⟩ + _
    rw [hs, hs]; ring

variable [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ π) μ)]

theorem plq_bij : Function.Bijective (plq (N := N) π) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨plq_inj π, by
    rw [card_plaquette, card_plaquette, Fintype.card_congr (qperm N π)]⟩

omit [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ π) μ)] in
/-- Relabelling of link fields. -/
def relab : (Link (QTorus (N ∘ π)) → ZMod 2) ≃ (Link (QTorus N) → ZMod 2) where
  toFun τ ℓ := τ (LSymm.linkMap (qperm N π) π.symm ℓ)
  invFun σ ℓ := σ ((LSymm.linkMap (qperm N π) π.symm).symm ℓ)
  left_inv τ := funext fun ℓ => congrArg τ (Equiv.apply_symm_apply _ ℓ)
  right_inv σ := funext fun ℓ => congrArg σ (Equiv.symm_apply_apply _ ℓ)

theorem Wt_perm (β : ℝ) (s : Plaquette (QTorus (N ∘ π)) → ZMod 2)
    (τ : Link (QTorus (N ∘ π)) → ZMod 2) :
    Wt β (fun p => s (plq π p)) (relab π τ) = Wt β s τ := by
  have h : ∑ p, (1 - sgn ((s + cob τ) p)) =
      ∑ p, (1 - sgn (((fun p => s (plq π p)) + cob (relab π τ)) p)) := by
    rw [← (plq_bij π).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Pi.add_apply, Pi.add_apply, cob_plq]
    rfl
  unfold Wt
  rw [h]

theorem Sw_perm (β : ℝ) (s : Plaquette (QTorus (N ∘ π)) → ZMod 2) :
    Sw β (fun p => s (plq π p)) = Sw β s := by
  unfold Sw
  exact (Finset.sum_equiv (relab π) (by simp) fun τ _ => (Wt_perm π β s τ).symm).symm

end Perm

theorem swap_succ : ∀ k i : Fin 3,
    Equiv.swap (0 : Fin 3).succ k.succ i.succ = (Equiv.swap 0 k i).succ := by decide

theorem swap_zero : ∀ k : Fin 3, Equiv.swap (0 : Fin 3).succ k.succ 0 = 0 := by decide

theorem coord_congr {N : Fin 4 → ℕ} (x : QTorus N) {μ ν : Fin 4} (h : μ = ν) :
    x μ = 0 ↔ x ν = 0 := by subst h; rfl

theorem stack1_plq {N : Fin 4 → ℕ} (k i : Fin 3) (p : Plaquette (QTorus N)) :
    stack1 (Equiv.swap 0 k i) 0 (plq (Equiv.swap (0 : Fin 3).succ k.succ) p) =
      stack1 i (0 : QTorus N) p := by
  obtain ⟨x, a, b, h⟩ := p
  set π := Equiv.swap (0 : Fin 3).succ k.succ with hπ
  have h0 : π 0 = 0 := swap_zero k
  have hs : ∀ j : Fin 3, π j.succ = (Equiv.swap 0 k j).succ := swap_succ k
  have hsym : π.symm = π := Equiv.symm_swap _ _
  have hz : ∀ c, π c = 0 ↔ c = 0 := fun c => by rw [← π.injective.eq_iff (a := c), h0]
  have hc : ∀ c, π c = (Equiv.swap 0 k i).succ ↔ c = i.succ := fun c => by
    rw [← hs, π.injective.eq_iff]
  have hb : b ≠ 0 := ((Fin.zero_le a).trans_lt h).ne'
  have x0 : qperm N π x 0 = 0 ↔ x 0 = 0 := coord_congr x h0
  have xi : qperm N π x (Equiv.swap 0 k i).succ = 0 ↔ x i.succ = 0 :=
    coord_congr x (by show π _ = _; rw [hs, Equiv.swap_apply_self])
  unfold plq stack1
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> simp only [hsym, hz, hc] at * <;> try rfl
  · exact absurd ⟨h2.1, h2.2.1, x0.1 h2.2.2.1, xi.1 h2.2.2.2⟩ h3
  · exact absurd ⟨h3.1, h3.2.1, x0.2 h3.2.2.1, xi.2 h3.2.2.2⟩ h2
  · exact absurd h2.1 hb
  · exfalso
    obtain ⟨rfl, -⟩ := h3
    have h1' : ¬ π 0 < π b := h1
    rw [show π 0 = 0 from swap_zero k] at h1'
    exact hb (π.injective ((le_antisymm (not_lt.1 h1') (Fin.zero_le _)).trans (swap_zero k).symm))

theorem st_plq {N : Fin 4 → ℕ} (k : Fin 3) (m : K3) (p : Plaquette (QTorus N)) :
    st (N ∘ Equiv.swap (0 : Fin 3).succ k.succ) (m ∘ Equiv.swap 0 k)
      (plq (Equiv.swap (0 : Fin 3).succ k.succ) p) = st N m p := by
  simp only [st, stack, Finset.sum_apply, Pi.smul_apply]
  refine ((Equiv.sum_comp (Equiv.swap 0 k) _).symm.trans ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Equiv.swap_apply_self]
  exact congrArg _ (stack1_plq k i p)

/-- **Spatial axis symmetry** of the twisted ℤ₂ partition function. -/
theorem Ztw_perm (β : ℝ) (N : Fin 4 → ℕ) (hN : ∀ μ, 0 < N μ) (k : Fin 3) (m : K3) :
    Ztw z2 β (N ∘ Equiv.swap (0 : Fin 3).succ k.succ) (m ∘ Equiv.swap 0 k) = Ztw z2 β N m := by
  haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
  haveI : ∀ μ, NeZero ((N ∘ Equiv.swap (0 : Fin 3).succ k.succ) μ) := fun μ => ⟨(hN _).ne'⟩
  rw [Ztw_z2, Ztw_z2, ← Sw_perm, Fintype.card_congr (qperm N (Equiv.swap (0 : Fin 3).succ k.succ))]
  exact congrArg _ (congrArg (Sw β) (funext fun p => st_plq k m p))

theorem box_swap (L : ℕ) (k : Fin 3) :
    box L L ∘ Equiv.swap (0 : Fin 3).succ k.succ = box L L := by
  funext μ; fin_cases k <;> fin_cases μ <;> rfl

/-- **Peierls bound for every nonzero twist**, `β ≥ 0`, `L ≥ 1`. -/
theorem twistRatio_z2_le {m : K3} (hm : m ≠ 0) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 1 ≤ L) :
    twistRatio z2 β L m ≤ 8 * (L : ℝ) ^ 4 * (6 * Real.exp (-(2 * β))) ^ (2 * L) := by
  obtain ⟨k, hk⟩ : ∃ k, m k = 1 := by
    by_contra hc
    push Not at hc
    exact hm (funext fun k => (z_cases (m k)).resolve_right (hc k))
  have h := Ztw_perm β (box L L) (fun μ => by fin_cases μ <;> simp <;> omega) k m
  rw [box_swap] at h
  have h2 := twistRatio_z2_le₀ (m := m ∘ Equiv.swap 0 k) (by simp [hk]) hβ hL
  rwa [twistRatio, h] at h2

/-! ## The defect -/

/-- **Lower bound on the ℤ₂ defect**, `β ≥ 0`, `L ≥ 2`. -/
theorem z2_defect_lower {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 2 ≤ L) :
    3 * Real.log 2 - 7 * (8 * (L : ℝ) ^ 4 * (6 * Real.exp (-(2 * β))) ^ (2 * L)) ≤
      defect z2 β L := by
  set ε := 8 * (L : ℝ) ^ 4 * (6 * Real.exp (-(2 * β))) ^ (2 * L) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hZ := (Zq_pos (G := z2) hβ (box L L)).ne'
  have h1 : qsec z2 β L 0 = 8⁻¹ * ∑ m, twistRatio z2 β L m := by
    unfold qsec Zsec twistRatio
    simp only [chi_zero_left, one_mul]
    rw [← Finset.sum_div, mul_div_assoc]
  have h0 : twistRatio z2 β L 0 = 1 := by unfold twistRatio; rw [Ztw_zero, div_self hZ]
  have h2 : ∑ m ∈ Finset.univ.erase (0 : K3), twistRatio z2 β L m ≤
      ∑ m ∈ Finset.univ.erase (0 : K3), ε :=
    Finset.sum_le_sum fun m hm => twistRatio_z2_le (Finset.ne_of_mem_erase hm) hβ (by omega)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_K3,
    nsmul_eq_mul, show ((8 - 1 : ℕ) : ℝ) = 7 by norm_num] at h2
  have h3 : qsec z2 β L 0 ≤ 8⁻¹ * (1 + 7 * ε) := by
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K3)), h0]; linarith
  have h4 : Real.exp (-defect z2 β L) ≤ qsec z2 β L 0 := by
    rw [exp_neg_defect neg_one_mem_z2 hβ hL]
    calc _ ≤ ∑ e, qsec z2 β L 0 * qsec z2 β L e := Finset.sum_le_sum fun e _ => by
          have a := qsec_nonneg neg_one_mem_z2 hβ hL e
          have b := qsec_le_neutral (G := z2) hβ L e
          calc _ ≤ qsec z2 β L e ^ 2 * 1 := mul_le_mul_of_nonneg_left
                (exp_neg_Dsec_le_one neg_one_mem_z2 hβ hL e) (sq_nonneg _)
            _ ≤ _ := by rw [mul_one, sq]; exact mul_le_mul_of_nonneg_right b a
      _ = _ := by rw [← Finset.mul_sum, sum_qsec hβ, mul_one]
  have h5 : Real.exp (-defect z2 β L) ≤ Real.exp (7 * ε - 3 * Real.log 2) := by
    refine h4.trans (h3.trans ?_)
    have e8 : Real.exp (3 * Real.log 2) = 8 := by
      rw [show 3 * Real.log 2 = Real.log (2 ^ 3) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by norm_num)]; norm_num
    rw [Real.exp_sub, e8, div_eq_inv_mul]
    linarith [Real.add_one_le_exp (7 * ε)]
  linarith [Real.exp_le_exp.1 h5]

theorem small_aux : ∀ L : ℕ, 256 ≤ L → 8 * (L : ℝ) ^ 4 * (2 / 3) ^ L ≤ 1 / 10 ^ 30 := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (256 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ≤ 257 / 256 * n := by linarith
    have h2 : ((n : ℝ) + 1) ^ 4 ≤ (257 / 256 * n) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
    have h3 : (0 : ℝ) < (2 / 3) ^ n := by positivity
    have h4 : (257 / 256 * (n : ℝ)) ^ 4 * (2 / 3) ≤ (n : ℝ) ^ 4 := by
      rw [mul_pow]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4]
    push_cast
    calc 8 * ((n : ℝ) + 1) ^ 4 * (2 / 3) ^ (n + 1)
        = 8 * (((n : ℝ) + 1) ^ 4 * (2 / 3)) * (2 / 3) ^ n := by ring
      _ ≤ 8 * (n : ℝ) ^ 4 * (2 / 3) ^ n := by gcongr; linarith
      _ ≤ 1 / 10 ^ 30 := ih

theorem bound_small {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 256 ≤ L) :
    8 * (L : ℝ) ^ 4 * (6 * Real.exp (-(2 * β))) ^ (2 * L) ≤ 1 / 10 ^ 30 := by
  refine le_trans ?_ (small_aux L hL)
  rw [pow_mul]
  have h1 : (6 * Real.exp (-(2 * β))) ^ 2 ≤ 2 / 3 := by
    have e : (6 * Real.exp (-(2 * β))) ^ 2 = 36 * Real.exp (-(4 * β)) := by
      rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
    have h2 : Real.exp (-(4 * β)) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have h3 : (54 : ℝ) ≤ Real.exp 4 := by
      have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      have h4 := Real.exp_one_gt_d9
      calc (54 : ℝ) ≤ (2.7182818283 : ℝ) ^ 4 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h4.le 4
    have h5 : Real.exp (-4) ≤ 1 / 54 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
    rw [e]; linarith
  gcongr


/-- **For `β ≥ 1` the ℤ₂ defect is at least `3 log 2 - 10⁻²⁹` at every `L ≥ 256`.** -/
theorem z2_defect_lower_explicit {β : ℝ} (hβ : 1 ≤ β) {L : ℕ} (hL : 256 ≤ L) :
    3 * Real.log 2 - 1 / 10 ^ 29 ≤ defect z2 β L := by
  have h1 := z2_defect_lower (by linarith : 0 ≤ β) (by omega : 2 ≤ L)
  have h2 := bound_small hβ hL
  norm_num at h2 ⊢
  linarith

/-- **At every `β ≥ 1` the ℤ₂ theory has no seed at any scale.** -/
theorem z2_no_seed {β : ℝ} (hβ : 1 ≤ β) (L : ℕ) : ¬ SeedAt z2 β L := fun hs => by
  have h1 := z2_defect_lower_explicit hβ hs.1
  have h2 := hs.2
  have := Real.log_two_gt_d9
  norm_num at h1 h2 this
  linarith

/-- The requested form. -/
theorem exists_z2_no_seed : ∃ β : ℝ, 0 ≤ β ∧ ∀ L, ¬ SeedAt z2 β L :=
  ⟨1, zero_le_one, z2_no_seed le_rfl⟩

/-- **The ℤ₂ analogue of T2 is false.** -/
theorem z2_not_allCouplings : ¬ ∀ β : ℝ, 0 ≤ β → ∃ L, SeedAt z2 β L := fun h => by
  obtain ⟨L, hL⟩ := h 1 zero_le_one
  exact z2_no_seed le_rfl L hL

/-- The range of T1 for ℤ₂ ends before `β = 1`. -/
theorem z2_seedUpTo_lt {β₁ : ℝ} (h : SeedUpTo z2 β₁) : β₁ < 1 := by
  by_contra hc
  obtain ⟨L, hL⟩ := h 1 zero_le_one (not_lt.1 hc)
  exact z2_no_seed le_rfl L hL

/-! ## Step scaling -/

/-- The step-scaling input for a general group: while the defect lies in `[0.058, U]` at a scale
`L ≥ L₀`, it drops by at least `η` when the box doubles. (Track BH's `NFP`, unfolded.) -/
def StepDrop {d : ℕ} (G : UGroup d) (U η : ℝ) (L₀ : ℕ) : Prop :=
  ∀ L, L₀ ≤ L → ∀ β, 0 ≤ β → 0.058 ≤ defect G β L → defect G β L ≤ U →
    defect G β (2 * L) ≤ defect G β L - η

/-- If the drop holds and some coupling `β ≥ 1` has ℤ₂ defect at most `U` at a scale
`L ≥ max L₀ 256`, contradiction. -/
theorem z2_stepDrop_absurd {U η : ℝ} {L₀ : ℕ} (hη : 0 < η) (h : StepDrop z2 U η L₀) {β : ℝ}
    (hβ : 1 ≤ β) {L : ℕ} (hL₀ : L₀ ≤ L) (hL : 256 ≤ L) (hU : defect z2 β L ≤ U) : False := by
  have hl2 := Real.log_two_gt_d9
  have low : ∀ k : ℕ, (2 : ℝ) ≤ defect z2 β (2 ^ k * L) := fun k => by
    have := z2_defect_lower_explicit hβ (hL.trans (Nat.le_mul_of_pos_left L (pow_pos two_pos k)))
    norm_num at this hl2 ⊢; linarith
  have key : ∀ k : ℕ, defect z2 β (2 ^ k * L) ≤ U - k * η := by
    intro k
    induction k with
    | zero => simpa using hU
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * η := by positivity
      have := h (2 ^ k * L) (hL₀.trans (Nat.le_mul_of_pos_left L (pow_pos two_pos k))) β
        (by linarith) (le_trans (by norm_num) (low k)) (by linarith)
      rw [← mul_assoc, ← pow_succ'] at this
      push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (U / η)
  rw [div_lt_iff₀ hη] at hk
  linarith [key k, low k]

/-- **The step-scaling input is false for ℤ₂ when `U > 3 log 2`**, for every `η > 0` and `L₀`. -/
theorem z2_not_stepDrop {U η : ℝ} (hU : 3 * Real.log 2 < U) (hη : 0 < η) (L₀ : ℕ) :
    ¬ StepDrop z2 U η L₀ := fun h => by
  obtain ⟨β, h1, h2⟩ := (((TrackE.tendsto_defect_z2 (L := max L₀ 256) (by omega)).eventually_lt_const
    hU).and (eventually_ge_atTop 1)).exists
  exact z2_stepDrop_absurd hη h h2 (le_max_left _ _) (le_max_right _ _) h1.le

/-- **Dichotomy, every `U`**: the drop on `[0.058, U]` and a scale with defect at most `U` at
every coupling cannot both hold for ℤ₂. -/
theorem z2_step_dichotomy {U η : ℝ} (hη : 0 < η) (L₀ : ℕ) :
    ¬ (StepDrop z2 U η L₀ ∧ ∀ β, 0 ≤ β → ∃ L, max L₀ 256 ≤ L ∧ defect z2 β L ≤ U) := by
  rintro ⟨h, hU⟩
  obtain ⟨L, hL, hd⟩ := hU 1 zero_le_one
  exact z2_stepDrop_absurd hη h le_rfl ((le_max_left _ _).trans hL) ((le_max_right _ _).trans hL) hd

end YangMills.TrackBF

#print axioms YangMills.TrackBF.twistRatio_z2_le
#print axioms YangMills.TrackBF.z2_defect_lower
#print axioms YangMills.TrackBF.z2_defect_lower_explicit
#print axioms YangMills.TrackBF.z2_no_seed
#print axioms YangMills.TrackBF.exists_z2_no_seed
#print axioms YangMills.TrackBF.z2_not_allCouplings
#print axioms YangMills.TrackBF.z2_seedUpTo_lt
#print axioms YangMills.TrackBF.z2_not_stepDrop
#print axioms YangMills.TrackBF.z2_step_dichotomy
