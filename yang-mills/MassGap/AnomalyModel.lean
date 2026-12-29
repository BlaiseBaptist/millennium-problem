import MassGap.ThresholdLimit

/-! # Track AN: the action identity and a strict sign do not exclude a plateau

**The mass gap is not proved.** This file is about real functions of four sides and one parameter `β ≥ 0`. It is not a gauge theory.

`Zb β a b c d` is a product over the momenta of a lattice field, as `W` of `ThresholdModel.lean`, with the factor `2 (e₁ + β e₂) / (1 + 3 β)`. Here `e₁` and `e₂` are the first two
elementary symmetric functions of the four numbers `1 - cos p`. The parameter `β` is the only one. It plays the part of the coupling: `-∂_β log Zb` is the mean action.

* `near_Zb`: the function is symmetric in the sides and is a trace in each direction, without error;
* `hasDerivAt_log`, `act_nonneg`, `act_antitone`: the mean action is explicit, it is nonnegative, and it falls as `β` grows (so `log Zb` is convex, as for a gauge theory);
* `energy_strictAnti`: every one-particle energy falls strictly as `β` grows;
* `excess_pos`: on every pair of tori the mean action of the long one exceeds twice that of the short one, strictly;
* `Zb_defect_ge`: at every `β ≥ 0` and every size the defect is at least `0.12`. So the box test never passes;
* `lowest_le`: the lowest energy is at most `1.37 / s` on the cross-section with the sides `4 s`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Anomaly
open Real Finset Syl
open YangMills.Threshold

/-! ## The factor of one momentum -/

/-- The first two symmetric functions. -/
def e1 (x y z w : ℝ) : ℝ := x + y + z + w
@[inherit_doc e1] def e2 (x y z w : ℝ) : ℝ := x * y + x * z + x * w + y * z + y * w + z * w

/-- The factor. -/
def fac (β x y z w : ℝ) : ℝ := 2 * ((e1 x y z w + β * e2 x y z w) / (1 + 3 * β))

/-- The mean action of one momentum. -/
def sact (β x y z w : ℝ) : ℝ := 3 / (1 + 3 * β) - e2 x y z w / (e1 x y z w + β * e2 x y z w)

theorem gapc_pos {n k : ℕ} (h : k < n) : 0 < gapc n k := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk : (2 * k + 1 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * n)
  have h1 : (2 * k + 1) * π / (2 * n) ≤ π := by rw [div_le_iff₀ (by positivity)]; nlinarith [pi_pos]
  have := cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 (by positivity)
  rw [cos_zero] at this
  unfold gapc; linarith

theorem gapc_le (n k : ℕ) : gapc n k ≤ 2 := by unfold gapc; linarith [neg_one_le_cos ((2 * k + 1) * π / (2 * n))]

section one
variable {β x y z w : ℝ}

theorem den_pos (hβ : 0 ≤ β) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) : 0 < e1 x y z w + β * e2 x y z w := by
  unfold e1 e2; positivity

theorem fac_pos (hβ : 0 ≤ β) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) : 0 < fac β x y z w := by
  have := den_pos hβ hx hy hz hw
  unfold fac; positivity

theorem e2_le (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) (hx' : x ≤ 2) (hy' : y ≤ 2) (hz' : z ≤ 2) (hw' : w ≤ 2) :
    e2 x y z w ≤ 3 * e1 x y z w := by
  have p : ∀ u v : ℝ, 0 < u → 0 < v → u ≤ 2 → v ≤ 2 → u * v ≤ u + v := fun u v u0 v0 u2 v2 => by
    nlinarith [mul_nonneg u0.le (sub_nonneg.2 v2), mul_nonneg v0.le (sub_nonneg.2 u2)]
  unfold e1 e2
  linarith [p x y hx hy hx' hy', p x z hx hz hx' hz', p x w hx hw hx' hw', p y z hy hz hy' hz', p y w hy hw hy' hw', p z w hz hw hz' hw']

theorem sact_eq (hβ : 0 ≤ β) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    sact β x y z w = (3 * e1 x y z w - e2 x y z w) / ((1 + 3 * β) * (e1 x y z w + β * e2 x y z w)) := by
  have := den_pos hβ hx hy hz hw
  unfold sact; field_simp; ring

theorem hasDerivAt_fac (hβ : 0 ≤ β) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hw : 0 < w) :
    HasDerivAt (fun b => log (fac b x y z w)) (-sact β x y z w) β := by
  have d := den_pos hβ hx hy hz hw
  have c : 0 < 1 + 3 * β := by positivity
  have h1 : HasDerivAt (fun b => e1 x y z w + b * e2 x y z w) (e2 x y z w) β := by
    simpa using ((hasDerivAt_id' β).mul_const (e2 x y z w)).const_add (e1 x y z w)
  have h2 : HasDerivAt (fun b : ℝ => 1 + 3 * b) 3 β := by simpa using ((hasDerivAt_id' β).const_mul 3).const_add 1
  have h := ((h1.div h2 c.ne').const_mul 2).log (fac_pos hβ hx hy hz hw).ne'
  refine h.congr_deriv ?_
  unfold sact; simp only [Pi.div_apply]
  generalize e1 x y z w = p at *
  generalize e2 x y z w = q at *
  have d' : p + β * q ≠ 0 := d.ne'
  have c' : 1 + 3 * β ≠ 0 := c.ne'
  rw [div_sub_div _ _ c' d', ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
  field_simp; ring

end one

/-! ## The model -/

/-- **The model.** -/
def Zb (β : ℝ) (a b c d : ℕ) : ℝ := ∏ i ∈ range a, ∏ j ∈ range b, ∏ k ∈ range c, ∏ l ∈ range d, fac β (gapc a i) (gapc b j) (gapc c k) (gapc d l)

/-- **The mean action.** -/
def act (β : ℝ) (a b c d : ℕ) : ℝ := ∑ p ∈ range a ×ˢ modes b c d, sact β (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2)

theorem Zb_eq (β : ℝ) (a b c d : ℕ) :
    Zb β a b c d = ∏ p ∈ range a ×ˢ modes b c d, fac β (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2) := by
  unfold Zb modes; simp_rw [prod_product]

theorem mem_pos {a b c d : ℕ} {p : ℕ × ℕ × ℕ × ℕ} (h : p ∈ range a ×ˢ modes b c d) :
    0 < gapc a p.1 ∧ 0 < gapc b p.2.1 ∧ 0 < gapc c p.2.2.1 ∧ 0 < gapc d p.2.2.2 := by
  simp only [modes, mem_product, mem_range] at h
  exact ⟨gapc_pos h.1, gapc_pos h.2.1, gapc_pos h.2.2.1, gapc_pos h.2.2.2⟩

theorem Zb_01 (β : ℝ) (a b c d : ℕ) : Zb β a b c d = Zb β b a c d := by
  unfold Zb; rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by unfold fac e1 e2; ring

theorem Zb_12 (β : ℝ) (a b c d : ℕ) : Zb β a b c d = Zb β a c b d := by
  unfold Zb; refine prod_congr rfl fun _ _ => ?_
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by unfold fac e1 e2; ring

theorem Zb_23 (β : ℝ) (a b c d : ℕ) : Zb β a b c d = Zb β a b d c := by
  unfold Zb; refine prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => ?_
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => by unfold fac e1 e2; ring

theorem Zb_pos {β : ℝ} (hβ : 0 ≤ β) (a b c d : ℕ) : 0 < Zb β a b c d := by
  rw [Zb_eq]
  exact prod_pos fun p hp => by obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp; exact fac_pos hβ h1 h2 h3 h4

/-- **The exact identity: the derivative of `log Z` is minus the mean action.** -/
theorem hasDerivAt_log {β : ℝ} (hβ : 0 ≤ β) (a b c d : ℕ) : HasDerivAt (fun t => log (Zb t a b c d)) (-act β a b c d) β := by
  have h : HasDerivAt (fun t => ∑ p ∈ range a ×ˢ modes b c d, log (fac t (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2)))
      (∑ p ∈ range a ×ˢ modes b c d, -sact β (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2)) β :=
    HasDerivAt.fun_sum fun p hp => by obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp; exact hasDerivAt_fac hβ h1 h2 h3 h4
  rw [sum_neg_distrib] at h
  by_cases h0 : 0 < β
  · refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h0] with t ht
    rw [Zb_eq, log_prod fun p hp => by obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp; exact (fac_pos ht.le h1 h2 h3 h4).ne']
  · obtain rfl : β = 0 := le_antisymm (not_lt.1 h0) hβ
    refine h.congr_of_eventuallyEq ?_
    have ev : ∀ᶠ t in nhds (0 : ℝ), ∀ p ∈ range a ×ˢ modes b c d, fac t (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2) ≠ 0 := by
      rw [Filter.eventually_all_finset]
      intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp
      have c : ContinuousAt (fun t : ℝ => fac t (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2)) 0 := by
        unfold fac; exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      exact c.eventually_ne (fac_pos le_rfl h1 h2 h3 h4).ne'
    filter_upwards [ev] with t ht
    rw [Zb_eq, log_prod ht]

/-- The mean action is not negative. -/
theorem act_nonneg {β : ℝ} (hβ : 0 ≤ β) (a b c d : ℕ) : 0 ≤ act β a b c d := by
  refine sum_nonneg fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp
  rw [sact_eq hβ h1 h2 h3 h4]
  have := den_pos hβ h1 h2 h3 h4
  have := e2_le h1 h2 h3 h4 (gapc_le _ _) (gapc_le _ _) (gapc_le _ _) (gapc_le _ _)
  exact div_nonneg (by linarith) (by positivity)

/-- The mean action falls in `β`: `log Z` is convex. -/
theorem act_antitone {β γ : ℝ} (hβ : 0 ≤ β) (h : β ≤ γ) (a b c d : ℕ) : act γ a b c d ≤ act β a b c d := by
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := mem_pos hp
  rw [sact_eq hβ h1 h2 h3 h4, sact_eq (hβ.trans h) h1 h2 h3 h4]
  have d1 := den_pos hβ h1 h2 h3 h4
  have := e2_le h1 h2 h3 h4 (gapc_le _ _) (gapc_le _ _) (gapc_le _ _) (gapc_le _ _)
  have q : 0 ≤ e2 (gapc a p.1) (gapc b p.2.1) (gapc c p.2.2.1) (gapc d p.2.2.2) := by unfold e2; positivity
  refine div_le_div_of_nonneg_left (by linarith) (by positivity) ?_
  have : 0 ≤ 1 + 3 * γ := by linarith
  gcongr

/-! ## The energies -/

/-- The symmetric functions of the three spatial numbers. -/
def s1 (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := gapc b x.1 + gapc c x.2.1 + gapc d x.2.2
@[inherit_doc s1] def s2 (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := gapc b x.1 * gapc c x.2.1 + gapc b x.1 * gapc d x.2.2 + gapc c x.2.1 * gapc d x.2.2

/-- `cosh E - 1`. -/
def low (β : ℝ) (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := (s1 b c d x + β * s2 b c d x) / (1 + β * s1 b c d x)

/-- **The energy of a mode.** -/
def enb (β : ℝ) (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := arcosh (1 + low β b c d x)

/-- The vacuum factor of a mode, for one time step. -/
def vac (β : ℝ) (b c d : ℕ) (x : ℕ × ℕ × ℕ) : ℝ := (1 + β * s1 b c d x) / (1 + 3 * β)

section modes
variable {β : ℝ} {b c d : ℕ} {x : ℕ × ℕ × ℕ}

theorem s_pos (hx : x ∈ modes b c d) : 0 < s1 b c d x ∧ 0 < s2 b c d x ∧ s2 b c d x < s1 b c d x ^ 2 := by
  simp only [modes, mem_product, mem_range] at hx
  have h1 := gapc_pos hx.1; have h2 := gapc_pos hx.2.1; have h3 := gapc_pos hx.2.2
  unfold s1 s2
  exact ⟨by positivity, by positivity, by nlinarith [mul_pos h1 h2, mul_pos h1 h3, mul_pos h2 h3, sq_pos_of_pos h1, sq_pos_of_pos h2, sq_pos_of_pos h3]⟩

theorem low_pos (hβ : 0 ≤ β) (hx : x ∈ modes b c d) : 0 < low β b c d x := by
  obtain ⟨h1, h2, -⟩ := s_pos hx
  unfold low; positivity

theorem vac_pos (hβ : 0 ≤ β) (hx : x ∈ modes b c d) : 0 < vac β b c d x := by
  obtain ⟨h1, -, -⟩ := s_pos hx
  unfold vac; positivity

theorem enb_pos (hβ : 0 ≤ β) (hx : x ∈ modes b c d) : 0 < enb β b c d x := arcosh_pos (by linarith [low_pos hβ hx])

theorem cosh_enb (hβ : 0 ≤ β) (hx : x ∈ modes b c d) : cosh (enb β b c d x) = 1 + low β b c d x := cosh_arcosh (by linarith [low_pos hβ hx])

theorem hasDerivAt_low (hβ : 0 ≤ β) (hx : x ∈ modes b c d) :
    HasDerivAt (fun t => low t b c d x) ((s2 b c d x - s1 b c d x ^ 2) / (1 + β * s1 b c d x) ^ 2) β := by
  obtain ⟨h1, -, -⟩ := s_pos hx
  have c0 : 1 + β * s1 b c d x ≠ 0 := by positivity
  have p : HasDerivAt (fun t => s1 b c d x + t * s2 b c d x) (s2 b c d x) β := by simpa using ((hasDerivAt_id' β).mul_const (s2 b c d x)).const_add (s1 b c d x)
  have q : HasDerivAt (fun t => 1 + t * s1 b c d x) (s1 b c d x) β := by simpa using ((hasDerivAt_id' β).mul_const (s1 b c d x)).const_add 1
  refine (p.div q c0).congr_deriv ?_
  congr 1; ring

/-- The derivative of an energy, and its sign. -/
theorem hasDerivAt_enb (hβ : 0 ≤ β) (hx : x ∈ modes b c d) : ∃ e < 0, HasDerivAt (fun t => enb t b c d x) e β := by
  obtain ⟨h1, -, h3⟩ := s_pos hx
  have l := low_pos hβ hx
  refine ⟨_, ?_, (hasDerivAt_arcosh (show 1 + low β b c d x ∈ Set.Ioi 1 by simpa using l)).comp β ((hasDerivAt_low hβ hx).const_add 1)⟩
  exact mul_neg_of_pos_of_neg (inv_pos.2 (sqrt_pos.2 (by nlinarith))) (div_neg_of_neg_of_pos (by linarith) (by positivity))

end modes

/-- **Every energy falls strictly in `β`.** -/
theorem energy_strictAnti {b c d : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ modes b c d) : StrictAntiOn (fun β => enb β b c d x) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (fun β hβ => ?_) fun β hβ => ?_
  · obtain ⟨e, -, h⟩ := hasDerivAt_enb hβ hx
    exact h.continuousAt.continuousWithinAt
  · rw [interior_Ici] at hβ
    obtain ⟨e, e0, h⟩ := hasDerivAt_enb (le_of_lt hβ) hx
    rw [h.deriv]; exact e0

theorem enb_zero (b c d : ℕ) (x : ℕ × ℕ × ℕ) : enb 0 b c d x = en b c d x := by simp [enb, low, en, s1]

theorem enb_le_en {β : ℝ} (hβ : 0 ≤ β) {b c d : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ modes b c d) : enb β b c d x ≤ en b c d x := by
  rw [← enb_zero]; exact (energy_strictAnti hx).antitoneOn (Set.mem_Ici.2 le_rfl) hβ hβ

/-! ## The trace -/

theorem Zb_modes {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) :
    Zb β t b c d = ∏ x ∈ modes b c d, vac β b c d x ^ t * (2 * cosh (t * enb β b c d x)) := by
  rw [Zb_eq, prod_product, prod_comm]
  refine prod_congr rfl fun x hx => ?_
  rw [← cheb_prod ht, cosh_enb hβ hx]
  have e : vac β b c d x ^ t = ∏ _i ∈ range t, vac β b c d x := by rw [prod_const, card_range]
  rw [e, ← prod_mul_distrib]
  obtain ⟨h1, -, -⟩ := s_pos hx
  refine prod_congr rfl fun i _ => ?_
  have c1 : 1 + β * s1 b c d x ≠ 0 := by positivity
  have c2 : 1 + 3 * β ≠ 0 := by positivity
  have g : cos ((2 * i + 1) * π / (2 * t)) = 1 - gapc t i := by unfold gapc; ring
  rw [g]
  unfold fac low vac
  field_simp
  unfold e1 e2 s1 s2; ring

theorem Zb_spec {β : ℝ} (hβ : 0 ≤ β) (b c d : ℕ) : ∃ (ι : Type) (_ : Fintype ι) (μ : ι → ℝ) (j0 : ι), (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ μ j0) ∧ 0 < μ j0 ∧
    ∀ t, t ≠ 0 → Zb β t b c d = ∑ i, μ i ^ t := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J, J = modes b c d := ⟨_, rfl⟩
  have V : 0 < ∏ x ∈ J, vac β b c d x := prod_pos fun x hx => vac_pos hβ (hJ ▸ hx)
  refine ⟨↥J.powerset, inferInstance, fun s => (∏ x ∈ J, vac β b c d x) * ((∏ x ∈ s.1, exp (enb β b c d x)) * ∏ x ∈ J \ s.1, exp (-enb β b c d x)),
    ⟨J, mem_powerset_self J⟩, fun s => by positivity, fun s => ?_, by positivity, fun t ht => ?_⟩
  · have hs := mem_powerset.1 s.2
    refine mul_le_mul_of_nonneg_left ?_ V.le
    simp only [Finset.sdiff_self, prod_empty, mul_one]
    rw [← prod_sdiff hs, mul_comm]
    refine mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => (exp_pos _).le) fun x hx => exp_le_exp.2 ?_) (by positivity)
    linarith [enb_pos hβ (hJ ▸ (mem_sdiff.1 hx).1 : x ∈ modes b c d)]
  · rw [Zb_modes hβ ht, ← hJ, Finset.sum_coe_sort J.powerset
      (fun s => ((∏ x ∈ J, vac β b c d x) * ((∏ x ∈ s, exp (enb β b c d x)) * ∏ x ∈ J \ s, exp (-enb β b c d x))) ^ t)]
    have e : ∀ x, 2 * cosh (t * enb β b c d x) = exp (enb β b c d x) ^ t + exp (-enb β b c d x) ^ t := fun x => by
      rw [cosh_eq, ← exp_nat_mul, ← exp_nat_mul]; ring_nf
    rw [prod_mul_distrib, prod_pow]
    simp_rw [e, prod_add, mul_sum, mul_pow, prod_pow]

/-- **All that the descent uses, without error.** -/
theorem near_Zb {β : ℝ} (hβ : 0 ≤ β) (lo hi : ℕ) : FluxSeed.Near (Zb β) 0 lo hi where
  s01 := Zb_01 β
  s12 := Zb_12 β
  s23 := Zb_23 β
  spec b c d _ _ _ _ _ _ := by
    obtain ⟨ι, _, μ, j0, m0, top, mp, h⟩ := Zb_spec hβ b c d
    exact ⟨fun t => Zb β t b c d, ⟨ι, μ, j0, m0, top, mp, fun t ht => by dsimp only; rw [h t (by omega)]; exact hasSum_fintype _⟩, fun t _ _ => by simp⟩

/-! ## The defect -/

/-- **The defect is a sum over the modes.** The vacuum factors cancel. -/
theorem defect_eq' {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) :
    A4 (Zb β) t b c d = ∑ x ∈ modes b c d, phi (exp (-(2 * (t * enb β b c d x)))) := by
  have l : ∀ s : ℕ, s ≠ 0 → log (Zb β s b c d) = ∑ x ∈ modes b c d, (s * log (vac β b c d x) + log (2 * cosh (s * enb β b c d x))) := fun s hs => by
    have q : ∀ x, 0 < 2 * cosh (s * enb β b c d x) := fun x => by have := cosh_pos (s * enb β b c d x); positivity
    rw [Zb_modes hβ hs, log_prod fun x hx => (mul_pos (pow_pos (vac_pos hβ hx) s) (q x)).ne']
    exact sum_congr rfl fun x hx => by rw [log_mul (pow_pos (vac_pos hβ hx) s).ne' (q x).ne', log_pow]
  simp only [A4, Af]
  rw [l t ht, l (2 * t) (by omega), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← phi_cosh]; push_cast; ring_nf

/-- The defect is at least that of the massless field `W`. -/
theorem W_defect_le_Zb {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : t ≠ 0) (b c d : ℕ) : A4 W t b c d ≤ A4 (Zb β) t b c d := by
  rw [defect_eq ht, defect_eq' hβ ht]
  refine sum_le_sum fun x hx => phi_mono (exp_pos _).le (exp_le_exp.2 ?_) (exp_le_one_iff.2 ?_)
  · have := mul_le_mul_of_nonneg_left (enb_le_en hβ hx) (Nat.cast_nonneg (α := ℝ) t); linarith
  · have := mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (enb_pos hβ hx).le; linarith

/-- **No box ever passes**, at any `β ≥ 0`. -/
theorem Zb_defect_ge {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hs : 1 ≤ s) : 0.12 ≤ A4 (Zb β) s (2 * s) (2 * s) (2 * s) :=
  (W_defect_ge hs).trans (W_defect_le_Zb hβ (by omega) _ _ _)

/-- **The sign is strict.** The derivative of the defect is the difference of two mean actions, and it is positive on every pair of tori. -/
theorem excess_pos {β : ℝ} (hβ : 0 ≤ β) {t b c d : ℕ} (ht : 1 ≤ t) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    HasDerivAt (fun γ => A4 (Zb γ) t b c d) (act β (2 * t) b c d - 2 * act β t b c d) β ∧ 0 < act β (2 * t) b c d - 2 * act β t b c d := by
  have h : HasDerivAt (fun γ => A4 (Zb γ) t b c d) (act β (2 * t) b c d - 2 * act β t b c d) β := by
    simp only [A4, Af]
    exact (((hasDerivAt_log hβ t b c d).const_mul 2).sub (hasDerivAt_log hβ (2 * t) b c d)).congr_deriv (by ring)
  refine ⟨h, ?_⟩
  have t0 : (0 : ℝ) < t := by exact_mod_cast ht
  choose! e e0 he using fun x (hx : x ∈ modes b c d) => hasDerivAt_enb hβ hx
  have m : ∀ x ∈ modes b c d, HasDerivAt (fun γ => 2 * log (2 * cosh (t * enb γ b c d x)) - log (2 * cosh (2 * (t * enb γ b c d x))))
      (2 * t * e x * (tanh (t * enb β b c d x) - tanh (2 * (t * enb β b c d x)))) β := fun x hx => by
    have a := (he x hx).const_mul (t : ℝ)
    have p1 := cosh_pos (t * enb β b c d x)
    have p2 := cosh_pos (2 * (t * enb β b c d x))
    refine (((a.cosh.const_mul 2).log (by positivity)).const_mul 2 |>.sub (((a.const_mul 2).cosh.const_mul 2).log (by positivity))).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  have M := HasDerivAt.fun_sum m
  have w : HasDerivWithinAt (fun γ => A4 (Zb γ) t b c d)
      (∑ x ∈ modes b c d, 2 * t * e x * (tanh (t * enb β b c d x) - tanh (2 * (t * enb β b c d x)))) (Set.Ici β) β := by
    refine M.hasDerivWithinAt.congr (fun γ hγ => ?_) ?_
    · rw [defect_eq' (hβ.trans hγ) (by omega)]; exact sum_congr rfl fun x _ => (phi_cosh _).symm
    · rw [defect_eq' hβ (by omega)]; exact sum_congr rfl fun x _ => (phi_cosh _).symm
  rw [(uniqueDiffWithinAt_Ici β).eq_deriv _ h.hasDerivWithinAt w]
  refine sum_pos (fun x hx => ?_) ⟨(0, 0, 0), by simp only [modes, mem_product, mem_range]; omega⟩
  have E := mul_pos t0 (enb_pos hβ hx)
  have T : tanh (t * enb β b c d x) < tanh (2 * (t * enb β b c d x)) := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos _) (cosh_pos _), ← sub_pos]
    have := sinh_sub (2 * (t * enb β b c d x)) (t * enb β b c d x)
    have r : 2 * (t * enb β b c d x) - t * enb β b c d x = t * enb β b c d x := by ring
    rw [r] at this
    have := sinh_pos_iff.2 E
    linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (e0 x hx)) (by linarith)

/-- **The lowest energy is of order one over the size**, for every `β`. -/
theorem lowest_le {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} (hs : 1 ≤ s) : s * enb β (2 * s) (2 * s) (2 * s) (0, 0, 0) ≤ 1.37 := by
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have mem : ((0, 0, 0) : ℕ × ℕ × ℕ) ∈ modes (2 * s) (2 * s) (2 * s) := by simp only [modes, mem_product, mem_range]; omega
  refine (mul_le_mul_of_nonneg_left (enb_le_en hβ mem) (by linarith)).trans ?_
  obtain ⟨E, hE⟩ : ∃ E, E = en (2 * s) (2 * s) (2 * s) (0, 0, 0) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := hE ▸ en_nonneg _ _ _ _
  have a := cosh_en (2 * s) (2 * s) (2 * s) (0, 0, 0)
  dsimp only at a
  rw [← hE, gapc_mom] at a
  have b := one_sub_sq_div_two_le_cos (x := mom s 0)
  have c : 1 + E ^ 2 / 2 ≤ cosh E := by
    have h1 := self_le_sinh_iff.2 (show 0 ≤ E / 2 by positivity)
    have h2 := cosh_two_mul (E / 2)
    rw [cosh_sq, mul_div_cancel₀ E two_ne_zero] at h2
    nlinarith
  have p := mul_mom hs 0
  push_cast at p
  rw [← hE]
  have pi := pi_lt_d4
  have q : (2 * (s * E)) ^ 2 ≤ 3 * (2 * s * mom s 0) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show E ^ 2 ≤ 3 * mom s 0 ^ 2 by linarith) (show (0 : ℝ) ≤ 4 * s ^ 2 by positivity)]
  rw [p] at q
  have : (2 * (s * E)) ^ 2 ≤ 2.74 ^ 2 := q.trans (by nlinarith [pi_pos])
  have := abs_le_of_sq_le_sq' this (by norm_num)
  linarith [this.2]

/-- **The no-go.** One parameter, the symmetry and the traces, the exact action identity, a nonnegative mean action that falls in `β`, and a strict sign of the action difference on every
pair of tori do not give one passing box: not for any `β ≥ 0`, and with any threshold below `0.12`. -/
theorem identity_and_sign_not_enough : ∃ (Z S : ℝ → ℕ → ℕ → ℕ → ℕ → ℝ), ∀ β : ℝ, 0 ≤ β →
    (∀ hi, FluxSeed.Near (Z β) 0 1 hi) ∧
    (∀ a b c d, HasDerivAt (fun γ => log (Z γ a b c d)) (-S β a b c d) β ∧ 0 ≤ S β a b c d ∧ ∀ γ, β ≤ γ → S γ a b c d ≤ S β a b c d) ∧
    (∀ t b c d, 1 ≤ t → 1 ≤ b → 1 ≤ c → 1 ≤ d → 0 < S β (2 * t) b c d - 2 * S β t b c d) ∧
    ∀ s, 1 ≤ s → 0.12 ≤ A4 (Z β) s (2 * s) (2 * s) (2 * s) :=
  ⟨Zb, act, fun _ hβ => ⟨near_Zb hβ 1, fun a b c d => ⟨hasDerivAt_log hβ a b c d, act_nonneg hβ a b c d, fun _ h => act_antitone hβ h a b c d⟩,
    fun _ _ _ _ ht hb hc hd => (excess_pos hβ ht hb hc hd).2, fun _ hs => Zb_defect_ge hβ hs⟩⟩

end YangMills.Anomaly

#print axioms YangMills.Anomaly.identity_and_sign_not_enough
#print axioms YangMills.Anomaly.energy_strictAnti
#print axioms YangMills.Anomaly.lowest_le
