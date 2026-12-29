import MassGap.Purity.SylInd

/-! # The box test with four spectral forms that agree only up to an error

**The mass gap is not proved.** This file is about real functions of four sides.

The descent of `Purity/SylInd.lean` needs one function that is symmetric in the four sides and is the trace of a nonnegative spectrum in each
direction. The partition function of the flux class zero of `SO(3)` is symmetric. Its spectral form in a given direction needs an operator that
depends on the direction, and the trace of that operator is the partition function only up to the weight of long monopole lines. `Near` states
this. `inv_near` shows that the descent survives if the error is below `exp(-(period)) / (side)^2`. One good box is again enough. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxSeed
open Real Set Syl

/-- `W` is symmetric. In each direction it is close, within `ε` in the logarithm, to the trace of a nonnegative spectrum. The spectrum may depend
on the direction and on the other sides. Only sides between `lo` and `hi` matter. -/
structure Near (W : ℕ → ℕ → ℕ → ℕ → ℝ) (ε : ℝ) (lo hi : ℕ) : Prop where
  s01 : ∀ a b c d, W a b c d = W b a c d
  s12 : ∀ a b c d, W a b c d = W a c b d
  s23 : ∀ a b c d, W a b c d = W a b d c
  spec : ∀ b c d, lo ≤ b → b ≤ hi → lo ≤ c → c ≤ hi → lo ≤ d → d ≤ hi →
    ∃ f : ℕ → ℝ, Spec f ∧ ∀ t, lo ≤ t → t ≤ hi → |log (W t b c d) - log (f t)| ≤ ε

/-- `phi` grows at least with slope one on `[0, 1/4]`. -/
theorem phi_add {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : a + x ≤ 1 / 4) : phi a + x ≤ phi (a + x) := by
  have mono : MonotoneOn (fun r => phi r - r) (Icc 0 (1 / 4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro r hr
      exact ((hasDerivAt_phi hr.1).sub (hasDerivAt_id' r)).continuousAt.continuousWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      exact ((hasDerivAt_phi hr.1.le).sub (hasDerivAt_id' r)).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have h0 := hr.1
      have h1 := hr.2
      have hd : deriv (fun r => phi r - r) r = _ := ((hasDerivAt_phi hr.1.le).sub (hasDerivAt_id' r)).deriv
      rw [hd, sub_nonneg, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have := mono ⟨ha, by linarith⟩ ⟨by linarith, h⟩ (by linarith : a ≤ a + x)
  simp only at this
  linarith

section Descent
variable {W : ℕ → ℕ → ℕ → ℕ → ℝ} {ε : ℝ} {lo hi : ℕ}

theorem Near.swap12 (h : Near W ε lo hi) (t b c d : ℕ) : A4 W t b c d = A4 W t c b d := by
  simp only [A4, Af]; rw [h.s12 t b c d, h.s12 (2 * t) b c d]

theorem Near.rot3 (h : Near W ε lo hi) (t b c d : ℕ) : A4 W t b c d = A4 W t d b c := by
  simp only [A4, Af]
  rw [h.s23 t b c d, h.s12 t b d c, h.s23 (2 * t) b c d, h.s12 (2 * t) b d c]

set_option maxHeartbeats 1000000 in
/-- **One side gets longer by at most two.** The spectra in the direction of that side are used, at the lengths `s` and `2 s` in direction `0`. -/
theorem Near.cross (h : Near W ε lo hi) (ε0 : 0 ≤ ε) {s w c d : ℕ} (hs : 2 ≤ s) (ls : lo ≤ s) (hw1 : 2 * s ≤ w) (hw2 : w ≤ 2 * s + 2) (hw : w ≤ hi)
    (c1 : lo ≤ c) (c2 : c ≤ hi) (d1 : lo ≤ d) (d2 : d ≤ hi) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρb : (ρ + 18 * ε) * exp (cc / 3 / s) ≤ bb) (hA : A4 W s (2 * s) c d ≤ phi ρ) :
    A4 W s w c d ≤ phi ((ρ + 18 * ε) * exp (cc / 3 / s)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hq := bb_le_quarter
  have hc0 := cc_pos
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (w : ℝ) / (2 * s) := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by
    rw [hv, le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hw1
  have hv2 : v - 1 ≤ 1 / s := by
    rw [hv, div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hs0]
    have : (w : ℝ) ≤ 2 * s + 2 := by exact_mod_cast hw2
    nlinarith
  have hv3 : v ≤ 3 / 2 := by
    have : 1 / (s : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
    linarith
  set E := exp (cc / 3 / s) with hE
  have hE' : exp ((v - 1) * (cc / 3)) ≤ E := by
    refine exp_le_exp.2 ((mul_le_mul_of_nonneg_right hv2 (by linarith)).trans (le_of_eq ?_)); ring
  have hE1 : 1 ≤ exp ((v - 1) * (cc / 3)) := one_le_exp (mul_nonneg (by linarith) (by linarith))
  have hE2 : 1 ≤ E := hE1.trans hE'
  have hρ1 : ρ + 18 * ε ≤ bb := (le_mul_of_one_le_right (by positivity) hE2).trans hρb
  -- the two spectra
  obtain ⟨f, Sf, nf⟩ := h.spec (2 * s) c d (by omega) (by omega) c1 c2 d1 d2
  obtain ⟨k, Sk, nk⟩ := h.spec s c d ls (by omega) c1 c2 d1 d2
  have f1 := abs_le.1 (nf s ls (by omega))
  have f2 := abs_le.1 (nf (2 * s) (by omega) (by omega))
  have f3 := abs_le.1 (nf w (by omega) hw)
  have k2 := abs_le.1 (nk (2 * s) (by omega) (by omega))
  have k3 := abs_le.1 (nk w (by omega) hw)
  rw [h.s01 w (2 * s)] at f3
  rw [h.s01 (2 * s) s] at k2
  rw [h.s01 w s] at k3
  simp only [A4, Af] at hA ⊢
  have hA' : Af f s ≤ phi (ρ + 3 * ε) := by
    refine le_trans ?_ (phi_add hρ0 (by positivity) (by linarith))
    unfold Af
    linarith [f1.1, f1.2, f2.1, f2.2]
  obtain ⟨hhalf, hr⟩ := Sf.of_A_le hs (by positivity) (by linarith) hA'
  obtain ⟨r, hrd⟩ : ∃ r, r = rho (Pf f s) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrd]; exact rho_nonneg (Sf.P_le_one hs)
  have hAeq : Af f s = phi r := by rw [hrd]; exact Sf.A_eq_phi hs hhalf.le
  rw [← hrd] at hr
  have l1 := Sk.log_le (by omega : 2 ≤ 2 * s) hw1
  have l2 := Sf.loss hs hw1 hhalf (by rw [← hrd]; linarith)
  rw [← hrd] at l2
  push_cast at l1 l2
  rw [← hv] at l1 l2
  have comb : 2 * log (W s w c d) - log (W (2 * s) w c d) ≤ 2 * v * log (1 + r) - log (1 + r ^ (2 * v)) + 12 * ε := by
    have a1 : v * Af f s = v * phi r := by rw [hAeq]
    unfold Af phi at a1
    have m1 := mul_le_mul_of_nonneg_left (show log (k (2 * s)) ≤ log (W s (2 * s) c d) + ε by linarith [k2.1]) (by linarith : 0 ≤ v)
    have m2 := mul_le_mul_of_nonneg_left (show log (W s (2 * s) c d) ≤ log (f s) + ε by linarith [f1.2]) (by linarith : 0 ≤ v)
    have m3 : v * ε ≤ 3 / 2 * ε := mul_le_mul_of_nonneg_right hv3 ε0
    nlinarith [k3.2, f3.1]
  refine comb.trans ?_
  have big : (ρ + 3 * ε) * exp ((v - 1) * (cc / 3)) + 12 * ε ≤ (ρ + 18 * ε) * E := by
    have b1 := mul_le_mul_of_nonneg_left hE' (show 0 ≤ ρ + 3 * ε by positivity)
    have b2 : ε ≤ ε * E := le_mul_of_one_le_right ε0 hE2
    nlinarith
  have fin : 2 * v * log (1 + r) - log (1 + r ^ (2 * v)) ≤ phi ((ρ + 3 * ε) * exp ((v - 1) * (cc / 3))) := by
    rcases hr0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow (by positivity)]
      simp only [add_zero, log_one, mul_zero, sub_zero]
      exact phi_nonneg (by positivity) (by linarith)
    · have e1 : r * exp ((v - 1) * (cc / 3)) ≤ (ρ + 3 * ε) * exp ((v - 1) * (cc / 3)) :=
        mul_le_mul_of_nonneg_right hr (exp_pos _).le
      have hB := barrier hpos hv1 hq (by linarith : 0 ≤ cc / 3) (e1.trans (by linarith)) (hC_num hpos (by linarith))
      exact hB.trans (phi_mono (by positivity) e1 (by linarith))
  calc _ ≤ phi ((ρ + 3 * ε) * exp ((v - 1) * (cc / 3))) + 12 * ε := by linarith
    _ ≤ _ := phi_add (by positivity) (by positivity) (by linarith)
    _ ≤ _ := phi_mono (by positivity) big (by linarith)

/-- **One time step.** -/
theorem Near.time (h : Near W ε lo hi) (ε0 : 0 ≤ ε) {s b c d : ℕ} (hs : 2 ≤ s) (ls : lo ≤ s) (hs2 : 2 * (s + 1) ≤ hi)
    (b1 : lo ≤ b) (b2 : b ≤ hi) (c1 : lo ≤ c) (c2 : c ≤ hi) (d1 : lo ≤ d) (d2 : d ≤ hi) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ + 3 * ε ≤ 1 / 8) (hA : A4 W s b c d ≤ phi ρ) :
    A4 W (s + 1) b c d ≤ phi ((ρ + 3 * ε) ^ (((s + 1 : ℕ) : ℝ) / s) + 3 * ε) := by
  obtain ⟨f, Sf, nf⟩ := h.spec b c d b1 b2 c1 c2 d1 d2
  have f1 := abs_le.1 (nf s ls (by omega))
  have f2 := abs_le.1 (nf (2 * s) (by omega) (by omega))
  have f3 := abs_le.1 (nf (s + 1) (by omega) (by omega))
  have f4 := abs_le.1 (nf (2 * (s + 1)) (by omega) hs2)
  simp only [A4, Af] at hA ⊢
  have hA' : Af f s ≤ phi (ρ + 3 * ε) := by
    refine le_trans ?_ (phi_add hρ0 (by positivity) (by linarith))
    unfold Af; linarith [f1.1, f2.2]
  have t := Sf.time_step hs (by positivity) (by linarith) hA'
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have u1 : 1 ≤ ((s + 1 : ℕ) : ℝ) / s := by
    rw [le_div_iff₀ hs0, one_mul]; push_cast; linarith
  have p1 : (ρ + 3 * ε) ^ (((s + 1 : ℕ) : ℝ) / s) ≤ ρ + 3 * ε := by
    rcases (show 0 ≤ ρ + 3 * ε by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, zero_rpow (by linarith)]
    · exact (rpow_le_rpow_of_exponent_ge hpos (by linarith) u1).trans_eq (rpow_one _)
  refine le_trans ?_ (phi_add (by positivity) (by positivity) (by linarith))
  unfold Af at t; linarith [f3.2, f4.1]

/-- The bound carried by the induction: as in `SylInd`, with a little room. -/
def Bd (L s : ℕ) : ℝ := exp (-((0.01 / L) * s + 0.01 + cc + cc / s))

/-- The invariant. -/
def InvN (W : ℕ → ℕ → ℕ → ℕ → ℝ) (L s : ℕ) : Prop :=
  ∀ b c d, 2 * L ≤ b → b ≤ 2 * s → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d → d ≤ 2 * s → A4 W s b c d ≤ phi (Bd L s)

/-- The error allowed at the sizes up to `hi`. -/
def Small (ε : ℝ) (L hi : ℕ) : Prop := 60 * ε * (hi : ℝ) ^ 2 ≤ exp (-((0.01 / L) * hi + 8))

set_option maxHeartbeats 2000000 in
theorem inv_step_near (h : Near W ε lo hi) (ε0 : 0 ≤ ε) {L s : ℕ} (hL : 256 ≤ L) (lL : lo ≤ L) (hLs : L ≤ s) (hs2 : 2 * (s + 1) ≤ hi)
    (sm : Small ε L hi) (hI : InvN W L s) : InvN W L (s + 1) := by
  have hs : 256 ≤ s := hL.trans hLs
  have hs0 : (256 : ℝ) ≤ s := by exact_mod_cast hs
  have hs00 : (0 : ℝ) < s := by linarith
  have hL0 : (256 : ℝ) ≤ L := by exact_mod_cast hL
  have hL00 : (0 : ℝ) < L := by linarith
  have hc0 := cc_pos
  have hcc : cc = 3.4835 := rfl
  have hq := bb_le_quarter
  have hh : 2 * ((s : ℝ) + 1) ≤ hi := by exact_mod_cast hs2
  set e := exp (cc / 3 / s) with he
  have he1 : 1 ≤ e := one_le_exp (by positivity)
  have hpos : 0 < e := exp_pos _
  set ρ0 := Bd L s with hρ
  have hρ0 : 0 < ρ0 := exp_pos _
  obtain ⟨R, hR⟩ : ∃ R, R = exp (-((0.01 / L) * s + 0.01 + cc)) := ⟨_, rfl⟩
  have R0 : 0 < R := hR ▸ exp_pos _
  have hρ3 : ρ0 * e * e * e = R := by
    simp only [hρ, Bd, he, hR, ← exp_add]; congr 1; field_simp; ring
  have ee : e * e * e = exp (cc / s) := by
    simp only [he, ← exp_add]; congr 1; ring
  have e3 : e * e * e ≤ 1.02 := by
    rw [ee]
    have x1 : cc / s ≤ 0.0137 := by
      rw [div_le_iff₀ hs00, hcc]; nlinarith
    refine (exp_le_exp.2 x1).trans ?_
    have := exp_bound_div_one_sub_of_interval (x := 0.0137) (by norm_num) (by norm_num)
    exact this.trans (by norm_num)
  have ms : (0.01 : ℝ) ≤ (0.01 / L) * s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL00]
    have : (L : ℝ) ≤ s := by exact_mod_cast hLs
    nlinarith
  -- the next bound and the room
  obtain ⟨T, hT⟩ : ∃ T, T = exp (-((0.01 / L) * (s + 1) + 0.01 + cc + 0.01 / s + cc / s)) := ⟨_, rfl⟩
  have T0 : 0 < T := hT ▸ exp_pos _
  have hRT : R ^ (((s + 1 : ℕ) : ℝ) / s) = T := by
    rw [hR, ← exp_mul, hT]; congr 1; push_cast; field_simp; ring
  have smT : 60 * ε * (2 * ((s : ℝ) + 1)) ^ 2 ≤ T := by
    have a1 : 60 * ε * (2 * ((s : ℝ) + 1)) ^ 2 ≤ 60 * ε * (hi : ℝ) ^ 2 := by gcongr
    refine a1.trans (sm.trans ?_)
    rw [hT]
    refine exp_le_exp.2 (neg_le_neg ?_)
    have a2 : (0.01 / (L : ℝ)) * (s + 1) ≤ (0.01 / L) * hi := by gcongr; linarith
    have a3 : 0.01 / (s : ℝ) ≤ 1 := by rw [div_le_iff₀ hs00]; linarith
    have a4 : cc / (s : ℝ) ≤ 1 := by rw [div_le_iff₀ hs00, hcc]; linarith
    rw [hcc] at a4 ⊢; linarith
  have TR : T ≤ R := by
    rw [hT, hR]; refine exp_le_exp.2 (neg_le_neg ?_)
    have : (0.01 / (L : ℝ)) * s ≤ (0.01 / L) * (s + 1) := by gcongr; linarith
    have : 0 ≤ 0.01 / (s : ℝ) := by positivity
    have : 0 ≤ cc / (s : ℝ) := by positivity
    linarith
  have Rb : R ≤ bb * 0.991 := by
    have : R ≤ bb * exp (-0.01) := by
      rw [hR]; unfold bb; rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    refine this.trans (mul_le_mul_of_nonneg_left ?_ bb_pos.le)
    have := exp_bound_div_one_sub_of_interval (x := 0.01) (by norm_num) (by norm_num)
    have l : (1.01 : ℝ) ≤ exp 0.01 := by have := add_one_le_exp (0.01 : ℝ); linarith
    rw [exp_neg]
    refine (inv_anti₀ (by norm_num) l).trans (by norm_num)
  have big : 4 * ((s : ℝ) + 1) ^ 2 * (60 * ε) ≤ T := by linarith [smT, show 60 * ε * (2 * ((s : ℝ) + 1)) ^ 2 = 4 * ((s : ℝ) + 1) ^ 2 * (60 * ε) by ring]
  have e60 : 60 * ε ≤ 0.001 * T := by
    have : (1000 : ℝ) ≤ 4 * ((s : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (show 0 ≤ 60 * ε by positivity)]
  -- the three crossings
  set ρ1 := (ρ0 + 18 * ε) * e with h1
  set ρ2 := (ρ1 + 18 * ε) * e with h2
  set ρ3 := (ρ2 + 18 * ε) * e with h3
  have p1 : 0 ≤ ρ1 := by positivity
  have p2 : 0 ≤ ρ2 := by positivity
  have r3 : ρ3 ≤ R + 57 * ε := by
    have x1 : ρ3 = R + 18 * ε * (e * e * e) + 18 * ε * (e * e) + 18 * ε * e := by rw [← hρ3, h3, h2, h1]; ring
    have x2 : e * e ≤ e * e * e := le_mul_of_one_le_right (by positivity) he1
    have x3 : e ≤ e * e := le_mul_of_one_le_right hpos.le he1
    nlinarith [mul_le_mul_of_nonneg_left (e3) ε0, mul_le_mul_of_nonneg_left (x2.trans e3) ε0, mul_le_mul_of_nonneg_left ((x3.trans x2).trans e3) ε0]
  have b3 : ρ3 ≤ bb := by nlinarith [bb_pos]
  have g2 : ρ2 ≤ ρ3 := (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) he1)
  have g1 : ρ1 ≤ ρ2 := (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) he1)
  have g0 : ρ0 ≤ ρ1 := (le_add_of_nonneg_right (by positivity)).trans (le_mul_of_one_le_right (by positivity) he1)
  have st1 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s → 2 * L ≤ d → d ≤ 2 * s → A4 W s b c d ≤ phi ρ1 := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hb : b ≤ 2 * s
    · exact (hI b c d hb1 hb hc1 hc2 hd1 hd2).trans (phi_mono hρ0.le g0 (by linarith))
    · push Not at hb
      exact h.cross ε0 (by omega) (by omega) hb.le hb2 (by omega) (by omega) (by omega) (by omega) (by omega) hρ0.le (by linarith)
        (hI (2 * s) c d (by omega) le_rfl hc1 hc2 hd1 hd2)
  have st2 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d → d ≤ 2 * s → A4 W s b c d ≤ phi ρ2 := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hc : c ≤ 2 * s
    · exact (st1 b c d hb1 hb2 hc1 hc hd1 hd2).trans (phi_mono p1 g1 (by linarith))
    · push Not at hc
      rw [h.swap12]
      refine h.cross ε0 (by omega) (by omega) hc.le hc2 (by omega) (by omega) (by omega) (by omega) (by omega) p1 (by linarith) ?_
      rw [← h.swap12]
      exact st1 b (2 * s) d hb1 hb2 (by omega) le_rfl hd1 hd2
  have st3 : ∀ b c d, 2 * L ≤ b → b ≤ 2 * s + 2 → 2 * L ≤ c → c ≤ 2 * s + 2 → 2 * L ≤ d → d ≤ 2 * s + 2 → A4 W s b c d ≤ phi ρ3 := by
    intro b c d hb1 hb2 hc1 hc2 hd1 hd2
    by_cases hd : d ≤ 2 * s
    · exact (st2 b c d hb1 hb2 hc1 hc2 hd1 hd).trans (phi_mono p2 g2 (by linarith))
    · push Not at hd
      rw [h.rot3]
      refine h.cross ε0 (by omega) (by omega) hd.le hd2 (by omega) (by omega) (by omega) (by omega) (by omega) p2 b3 ?_
      rw [← h.rot3]
      exact st2 b c (2 * s) hb1 hb2 hc1 hc2 (by omega) le_rfl
  intro b c d hb1 hb2 hc1 hc2 hd1 hd2
  have p3 : 0 ≤ ρ3 := by positivity
  have bq := bb_le
  have key := h.time ε0 (by omega) (by omega) hs2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) p3 (by nlinarith)
    (st3 b c d hb1 (by omega) hc1 (by omega) hd1 (by omega))
  have B1 : Bd L (s + 1) ≤ 1 := by
    unfold Bd
    refine exp_le_one_iff.2 (neg_nonpos.2 ?_)
    positivity
  refine key.trans (phi_mono (by positivity) ?_ B1)
  -- arithmetic of the room
  obtain ⟨x, hx⟩ : ∃ x, x = 60 * ε / R := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have xR : R * x = 60 * ε := by rw [hx]; field_simp
  have x1 : x ≤ 1 := by rw [hx, div_le_one R0]; linarith
  have u2 : ((s + 1 : ℕ) : ℝ) / s ≤ 2 := by
    rw [div_le_iff₀ hs00]; push_cast; linarith
  have pw : (ρ3 + 3 * ε) ^ (((s + 1 : ℕ) : ℝ) / s) ≤ T * (1 + 3 * x) := by
    have a1 : ρ3 + 3 * ε ≤ R * (1 + x) := by rw [mul_add, xR]; linarith
    refine (rpow_le_rpow (by positivity) a1 (by positivity)).trans ?_
    rw [mul_rpow R0.le (by positivity), hRT]
    refine mul_le_mul_of_nonneg_left ?_ T0.le
    refine (rpow_le_rpow_of_exponent_le (by linarith) u2).trans ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]; nlinarith
  have y1 : T * x ≤ 60 * ε := by rw [← xR]; exact mul_le_mul_of_nonneg_right TR x0
  have fin1 : (ρ3 + 3 * ε) ^ (((s + 1 : ℕ) : ℝ) / s) + 3 * ε ≤ T + 183 * ε := by nlinarith
  refine fin1.trans ?_
  have fin2 : 183 * ε ≤ T * (cc / (s * (s + 1))) := by
    have b1 : 183 * ε * (s * ((s : ℝ) + 1)) ≤ T * cc := by
      have : (s : ℝ) * (s + 1) ≤ ((s : ℝ) + 1) ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left this (show 0 ≤ 240 * ε by positivity)
      have h6 : 0 ≤ ε * (s * ((s : ℝ) + 1)) := by positivity
      rw [hcc]; nlinarith
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact b1
  have fin3 : T * (1 + cc / (s * (s + 1))) ≤ Bd L (s + 1) := by
    refine (mul_le_mul_of_nonneg_left (add_one_le_exp (cc / (s * ((s : ℝ) + 1)))) T0.le |>.trans' (by linarith)).trans ?_
    rw [hT, ← exp_add]; unfold Bd
    refine exp_le_exp.2 ?_
    push_cast
    have e1 : cc / (s * ((s : ℝ) + 1)) = cc / s - cc / (s + 1) := by field_simp; ring
    have : 0 ≤ 0.01 / (s : ℝ) := by positivity
    rw [e1]; linarith
  linarith

theorem inv_base_near {L : ℕ} (hL : 256 ≤ L) (h0 : A4 W L (2 * L) (2 * L) (2 * L) ≤ 0.05) : InvN W L L := by
  intro b c d hb1 hb2 hc1 hc2 hd1 hd2
  obtain rfl : b = 2 * L := by omega
  obtain rfl : c = 2 * L := by omega
  obtain rfl : d = 2 * L := by omega
  have hL0 : (256 : ℝ) ≤ L := by exact_mod_cast hL
  have hL00 : (0 : ℝ) < L := by linarith
  have e1 : (0.01 / (L : ℝ)) * L = 0.01 := by field_simp
  have hcc : cc = 3.4835 := rfl
  have q1 : cc / (L : ℝ) ≤ 0.0137 := by rw [div_le_iff₀ hL00, hcc]; nlinarith
  have q2 : 0 ≤ cc / (L : ℝ) := by rw [hcc]; positivity
  have up : Bd L L ≤ bb := by
    unfold Bd bb; rw [e1]; exact exp_le_exp.2 (by linarith)
  have low : 0.027 ≤ Bd L L := by
    have a : exp (-(0.01 + cc + cc / 256)) * exp (-0.02) ≤ Bd L L := by
      unfold Bd; rw [e1, ← exp_add]; refine exp_le_exp.2 ?_
      have : 0 ≤ cc / 256 := by rw [hcc]; norm_num
      linarith
    refine le_trans ?_ a
    have b1 : (33.4 : ℝ)⁻¹ ≤ exp (-(0.01 + cc + cc / 256)) := by rw [exp_neg]; exact inv_anti₀ (exp_pos _) exp_upper
    have b2 : (0.98 : ℝ) ≤ exp (-0.02) := by have := add_one_le_exp (-0.02 : ℝ); linarith
    calc (0.027 : ℝ) ≤ 33.4⁻¹ * 0.98 := by norm_num
      _ ≤ _ := mul_le_mul b1 b2 (by norm_num) (exp_pos _).le
  have hb := bb_le
  refine h0.trans (le_trans ?_ (phi_ge_lin (by linarith) (by linarith)))
  nlinarith

/-- **One good box is enough.** If the defect at `L × (2L)³` is at most `0.05` and the four spectral forms agree up to a small error, the defect decays
at every size up to `hi / 2`, for all cross-sections between `2 L` and `2 S`. -/
theorem defect_le (h : Near W ε lo hi) (ε0 : 0 ≤ ε) {L : ℕ} (hL : 256 ≤ L) (lL : lo ≤ L) (sm : Small ε L hi)
    (h0 : A4 W L (2 * L) (2 * L) (2 * L) ≤ 0.05) {S b c d : ℕ} (hS : L ≤ S) (hS2 : 2 * S ≤ hi)
    (hb1 : 2 * L ≤ b) (hb2 : b ≤ 2 * S) (hc1 : 2 * L ≤ c) (hc2 : c ≤ 2 * S) (hd1 : 2 * L ≤ d) (hd2 : d ≤ 2 * S) :
    A4 W S b c d ≤ 2 * exp (-((S : ℝ) / (100 * L))) := by
  have inv : ∀ S, L ≤ S → 2 * S ≤ hi → InvN W L S := by
    intro S hS
    induction S, hS using Nat.le_induction with
    | base => exact fun _ => inv_base_near hL h0
    | succ n hn ih => exact fun h2 => inv_step_near h ε0 hL lL hn h2 sm (ih (by omega))
  refine (inv S hS hS2 b c d hb1 hb2 hc1 hc2 hd1 hd2).trans ((phi_le_two_mul (exp_pos _).le).trans ?_)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hc := cc_pos
  have e1 : (0.01 / (L : ℝ)) * S = S / (100 * L) := by field_simp; ring
  change 2 * exp (-((0.01 / (L : ℝ)) * S + 0.01 + cc + cc / S)) ≤ _
  rw [e1]
  have : 0 ≤ cc / (S : ℝ) := by positivity
  have := exp_le_exp.2 (show -((S : ℝ) / (100 * L) + 0.01 + cc + cc / S) ≤ -((S : ℝ) / (100 * L)) by linarith)
  linarith

end Descent
end YangMills.FluxSeed

#print axioms YangMills.FluxSeed.defect_le
