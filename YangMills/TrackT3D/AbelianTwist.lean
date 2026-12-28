import YangMills.TrackEN.HiggsGauge

/-!
# Track T3D: the cost of a centre twist in three dimensions

`Ztw1 Γ β m`, `Ztw2 Γ β m` are the U(1) and SU(2) Wilson partition functions on a finite graph, with the coupling
of plaquette `p` multiplied by `m p`. A centre twist is a sign `m`.

* `u1_twist_lower`: if a U(1) link field `c` has holonomy `m p * exp (i f p)`, then
  `Ztw1 Γ β m ≥ exp (-β ∑ (1 - cos (f p))) * Ztw1 Γ β 1`. Every finite graph.
* `box`, `sgn`, `u1_box_lower`: on a periodic three-dimensional box with sides `A, B, C` and one twisted
  `01`-plaquette in each layer, the cost of the twist for U(1) is at most `β π² C / (2 A B)`.
* `AbelianDomination`: SU(2) pays at most what U(1) pays, at the same coupling, on every box. **Numerically false** on long boxes (`docs/tracks/AD.md`); use `TrackAD.FamilyBound`.
* `su2_onset`: it gives a small SU(2) twist cost on `2L × 4L × 4L` as soon as `L ≥ π² β / (4 δ)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMills.TrackG YangMills.TrackEN

noncomputable section

namespace YangMills.TrackT3D

local notation "G2" => UGroup.su2.carrier

/-- Holonomy of a plaquette. -/
def plaqHol {H : Type*} [Group H] (Γ : Graph) (U : Γ.E → H) (p : Γ.P) : H :=
  U (Γ.a p) * U (Γ.b p) * (U (Γ.c p))⁻¹ * (U (Γ.d p))⁻¹

/-- U(1), coupling `β * m p` on the plaquette `p`. -/
def Ztw1 (Γ : Graph) (β : ℝ) (m : Γ.P → ℝ) : ℝ :=
  ∫ θ : Γ.E → Circle, Real.exp (β * ∑ p, m p * ((plaqHol Γ θ p : Circle) : ℂ).re)
    ∂(Measure.pi fun _ => haarC)

/-- SU(2), coupling `β * m p` on the plaquette `p`. -/
def Ztw2 (Γ : Graph) (β : ℝ) (m : Γ.P → ℝ) : ℝ :=
  ∫ U : Γ.E → G2, Real.exp (β * ∑ p, m p * ht (plaqHol Γ U p)) ∂(Measure.pi fun _ => haarG UGroup.su2)

theorem Ztw1_one (Γ : Graph) (β : ℝ) : Ztw1 Γ β 1 = ZU1 Γ β := by simp [Ztw1, ZU1, plaqHol]

theorem plaqHol_mul (Γ : Graph) (c θ : Γ.E → Circle) (p : Γ.P) :
    plaqHol Γ (c * θ) p = plaqHol Γ c p * plaqHol Γ θ p := by
  simp only [plaqHol, Pi.mul_apply, mul_inv]
  simp only [mul_left_comm, mul_assoc]

theorem plaqHol_inv (Γ : Graph) (θ : Γ.E → Circle) (p : Γ.P) :
    plaqHol Γ θ⁻¹ p = (plaqHol Γ θ p)⁻¹ := by
  simp only [plaqHol, Pi.inv_apply, mul_inv]

theorem integrable_tw (Γ : Graph) (g : (Γ.E → Circle) → ℝ) (hg : Continuous g) :
    Integrable g (Measure.pi fun _ : Γ.E => haarC) := integrable_cont hg

theorem continuous_plaq (Γ : Graph) (p : Γ.P) :
    Continuous fun θ : Γ.E → Circle => ((plaqHol Γ θ p : Circle) : ℂ) := by
  unfold plaqHol; fun_prop

theorem u1_twist_lower (Γ : Graph) {β : ℝ} (hβ : 0 ≤ β) (m f : Γ.P → ℝ) (c : Γ.E → Circle)
    (hc : ∀ p, (m p : ℂ) * (plaqHol Γ c p : Circle) = Complex.exp (f p * Complex.I)) :
    Real.exp (-(β * ∑ p, (1 - Real.cos (f p)))) * Ztw1 Γ β 1 ≤ Ztw1 Γ β m := by
  set μ : Measure (Γ.E → Circle) := Measure.pi fun _ => haarC
  let x : (Γ.E → Circle) → Γ.P → ℝ := fun θ p => ((plaqHol Γ θ p : Circle) : ℂ).re
  let y : (Γ.E → Circle) → Γ.P → ℝ := fun θ p => ((plaqHol Γ θ p : Circle) : ℂ).im
  have cx : ∀ p, Continuous fun θ => x θ p := fun p => Complex.continuous_re.comp (continuous_plaq Γ p)
  have cy : ∀ p, Continuous fun θ => y θ p := fun p => Complex.continuous_im.comp (continuous_plaq Γ p)
  let F : ℝ → (Γ.E → Circle) → ℝ := fun s θ =>
    Real.exp (β * ∑ p, (x θ p * Real.cos (f p) - s * (y θ p * Real.sin (f p))))
  have cF : ∀ s, Continuous (F s) := fun s => by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
    exact ((cx p).mul continuous_const).sub (continuous_const.mul ((cy p).mul continuous_const))
  have e1 : Ztw1 Γ β m = ∫ θ, F 1 θ ∂μ := by
    unfold Ztw1
    rw [← integral_mul_left_eq_self _ c]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show Real.exp _ = Real.exp _
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    have h : (m p : ℂ) * ((plaqHol Γ (c * θ) p : Circle) : ℂ) =
        Complex.exp (f p * Complex.I) * (plaqHol Γ θ p : Circle) := by
      rw [plaqHol_mul, Circle.coe_mul, ← mul_assoc, hc]
    have h2 := congrArg Complex.re h
    rw [Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] at h2
    rw [h2]; simp only [x, y]; ring
  have e2 : ∫ θ, F 1 θ ∂μ = ∫ θ, F (-1) θ ∂μ := by
    haveI : haarC.IsInvInvariant := inferInstance
    rw [← integral_inv_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    show Real.exp _ = Real.exp _
    congr 2
    refine Finset.sum_congr rfl fun p _ => ?_
    have hx : x θ⁻¹ p = x θ p := by simp only [x, plaqHol_inv, Circle.coe_inv_eq_conj, Complex.conj_re]
    have hy : y θ⁻¹ p = -y θ p := by simp only [y, plaqHol_inv, Circle.coe_inv_eq_conj, Complex.conj_im]
    rw [hx, hy]; ring
  have key : ∀ θ, Real.exp (-(β * ∑ p, (1 - Real.cos (f p)))) * Real.exp (β * ∑ p, x θ p) ≤
      (F 1 θ + F (-1) θ) / 2 := fun θ => by
    set a := β * ∑ p, x θ p * Real.cos (f p)
    set b := β * ∑ p, y θ p * Real.sin (f p)
    have f1 : F 1 θ = Real.exp (a - b) := by
      show Real.exp _ = _
      congr 1; simp only [a, b, one_mul, Finset.sum_sub_distrib]; ring
    have f2 : F (-1) θ = Real.exp (a + b) := by
      show Real.exp _ = _
      congr 1; simp only [a, b, neg_mul, one_mul, sub_neg_eq_add, Finset.sum_add_distrib]; ring
    have h1 : Real.exp a ≤ (F 1 θ + F (-1) θ) / 2 := by
      rw [f1, f2, sub_eq_add_neg, Real.exp_add, Real.exp_add]
      have := Real.one_le_cosh b
      rw [Real.cosh_eq] at this
      nlinarith [Real.exp_pos a]
    refine le_trans ?_ h1
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ∑ p, x θ p - ∑ p, (1 - Real.cos (f p)) ≤ ∑ p, x θ p * Real.cos (f p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      have hx : x θ p ≤ 1 := (Complex.re_le_norm _).trans (by rw [Circle.norm_coe])
      nlinarith [Real.cos_le_one (f p)]
    simp only [a]
    nlinarith
  have lhs : Ztw1 Γ β 1 = ∫ θ, Real.exp (β * ∑ p, x θ p) ∂μ := by simp [Ztw1, x, μ]
  have i0 : Integrable (fun θ => Real.exp (β * ∑ p, x θ p)) μ := integrable_tw Γ _
    (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => cx p)))
  rw [lhs, ← integral_const_mul]
  refine (integral_mono (i0.const_mul _) (((integrable_tw Γ _ (cF 1)).add
    (integrable_tw Γ _ (cF (-1)))).div_const 2) key).trans_eq ?_
  rw [integral_div]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_tw Γ _ (cF 1)) (integrable_tw Γ _ (cF (-1))), ← e2, ← e1]; ring

/-! ## The periodic box -/

section Box
variable (A B C : ℕ)

abbrev Site := Fin (A + 1) × Fin (B + 1) × Fin (C + 1)

/-- Next site in direction 0, 1 or 2. -/
def nxt (x : Site A B C) : Fin 3 → Site A B C
  | 0 => (x.1 + 1, x.2.1, x.2.2)
  | 1 => (x.1, x.2.1 + 1, x.2.2)
  | 2 => (x.1, x.2.1, x.2.2 + 1)

/-- The two directions of the planes `01`, `02`, `12`. -/
def dir : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (1, 2)

/-- The periodic box with sides `A + 1`, `B + 1`, `C + 1`. -/
def box : Graph where
  V := Site A B C
  E := Site A B C × Fin 3
  P := Site A B C × Fin 3
  s e := e.1
  t e := nxt A B C e.1 e.2
  a p := (p.1, (dir p.2).1)
  b p := (nxt A B C p.1 (dir p.2).1, (dir p.2).2)
  c p := (nxt A B C p.1 (dir p.2).2, (dir p.2).1)
  d p := (p.1, (dir p.2).2)
  ab _ := rfl
  bc p := by obtain ⟨x, i⟩ := p; fin_cases i <;> rfl
  cd _ := rfl
  da _ := rfl

/-- The centre twist: `-1` on one `01`-plaquette of each layer, `1` elsewhere. -/
def sgn (p : Site A B C × Fin 3) : ℝ :=
  if p.2 = 0 ∧ p.1.1 = Fin.last A ∧ p.1.2.1 = Fin.last B then -1 else 1

/-- Curvature of the spread flux. -/
def cur : ℝ := Real.pi / ((A + 1) * (B + 1))

/-- Angles of the background field with constant curvature. -/
def ang (e : Site A B C × Fin 3) : ℝ :=
  if e.2 = 1 then cur A B * (e.1.1 : ℕ)
  else if e.2 = 0 ∧ e.1.1 = Fin.last A then -(cur A B * (A + 1) * (e.1.2.1 : ℕ)) else 0

def fl (p : Site A B C × Fin 3) : ℝ := if p.2 = 0 then cur A B else 0

theorem bg_hol (p : Site A B C × Fin 3) :
    (sgn A B C p : ℂ) * (plaqHol (box A B C) (fun e => Circle.exp (ang A B C e)) p : Circle) =
      Complex.exp (fl A B C p * Complex.I) := by
  have hh : (plaqHol (box A B C) (fun e => Circle.exp (ang A B C e)) p : Circle) =
      Circle.exp (ang A B C ((box A B C).a p) + ang A B C ((box A B C).b p) -
        ang A B C ((box A B C).c p) - ang A B C ((box A B C).d p)) := by
    simp only [plaqHol, Circle.exp_sub, Circle.exp_add, div_eq_mul_inv]
  rw [hh, Circle.coe_exp]
  have hk : cur A B * (A + 1) * (B + 1) = Real.pi := by
    unfold cur; field_simp
  obtain ⟨⟨x, y, z⟩, i⟩ := p
  clear hh
  revert i
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · by_cases hx : x = Fin.last A
    · by_cases hy : y = Fin.last B
      · have h : ang A B C ((box A B C).a ((x, y, z), 0)) + ang A B C ((box A B C).b ((x, y, z), 0)) -
            ang A B C ((box A B C).c ((x, y, z), 0)) - ang A B C ((box A B C).d ((x, y, z), 0)) =
            cur A B - Real.pi := by
          rw [← hk]; subst hx hy; simp [ang, box, dir, nxt]; ring
        show (sgn A B C ((x, y, z), 0) : ℂ) * Complex.exp _ = Complex.exp (fl A B C ((x, y, z), 0) * _)
        rw [h]
        have e : ((cur A B - Real.pi : ℝ) : ℂ) * Complex.I = cur A B * Complex.I - Real.pi * Complex.I := by
          push_cast; ring
        rw [e, Complex.exp_sub, Complex.exp_pi_mul_I]
        simp [sgn, fl, hx, hy, div_neg]
      · have h : ang A B C ((box A B C).a ((x, y, z), 0)) + ang A B C ((box A B C).b ((x, y, z), 0)) -
            ang A B C ((box A B C).c ((x, y, z), 0)) - ang A B C ((box A B C).d ((x, y, z), 0)) =
            cur A B := by
          have := Fin.val_add_one y
          rw [if_neg hy] at this
          subst hx; simp [ang, box, dir, nxt, this]; ring
        show (sgn A B C ((x, y, z), 0) : ℂ) * Complex.exp _ = Complex.exp (fl A B C ((x, y, z), 0) * _)
        rw [h]; simp [sgn, fl, hy]
    · have h : ang A B C ((box A B C).a ((x, y, z), 0)) + ang A B C ((box A B C).b ((x, y, z), 0)) -
          ang A B C ((box A B C).c ((x, y, z), 0)) - ang A B C ((box A B C).d ((x, y, z), 0)) =
          cur A B := by
        have := Fin.val_add_one x
        rw [if_neg hx] at this
        simp [ang, box, dir, nxt, this, hx]; ring
      show (sgn A B C ((x, y, z), 0) : ℂ) * Complex.exp _ = Complex.exp (fl A B C ((x, y, z), 0) * _)
      rw [h]; simp [sgn, fl, hx]
  · simp [sgn, fl, ang, box, dir, nxt]
  · simp [sgn, fl, ang, box, dir, nxt]

theorem sum_fl : ∑ p : (box A B C).P, (1 - Real.cos (fl A B C p)) =
    (A + 1) * (B + 1) * (C + 1) * (1 - Real.cos (cur A B)) := by
  show ∑ p : Site A B C × Fin 3, (1 - Real.cos (fl A B C p)) = _
  rw [Fintype.sum_prod_type]
  simp [fl, Fin.sum_univ_three, Finset.card_univ, Fintype.card_prod]
  ring

/-- Cost of a twist for U(1) on the box: at most `β π² C / (2 A B)`. -/
theorem u1_box_lower {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * (Real.pi ^ 2 * (C + 1) / (2 * ((A + 1) * (B + 1)))))) * Ztw1 (box A B C) β 1 ≤
      Ztw1 (box A B C) β (sgn A B C) := by
  refine le_trans ?_ (u1_twist_lower (box A B C) hβ (sgn A B C) (fl A B C) _ (bg_hol A B C))
  have hp : 0 ≤ Ztw1 (box A B C) β 1 := by rw [Ztw1_one]; exact (ZU1_pos _ _).le
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))) hp
  rw [sum_fl]
  have h := Real.one_sub_sq_div_two_le_cos (x := cur A B)
  have hq : 1 - Real.cos (cur A B) ≤ cur A B ^ 2 / 2 := by linarith
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq ?_
  unfold cur; field_simp

end Box

/-! ## The open lemma and what it gives -/

/-- **Open.** On every periodic three-dimensional box and at every coupling, a centre twist costs SU(2) at most
what it costs U(1): `Z₋/Z₊` for SU(2) is at least `Z₋/Z₊` for U(1). -/
def AbelianDomination : Prop := ∀ (A B C : ℕ) (β : ℝ), 1 ≤ A → 1 ≤ B → 1 ≤ C → 0 ≤ β →
  Ztw1 (box A B C) β (sgn A B C) * Ztw2 (box A B C) β 1 ≤
    Ztw2 (box A B C) β (sgn A B C) * Ztw1 (box A B C) β 1

theorem Ztw2_nonneg (Γ : Graph) (β : ℝ) (m : Γ.P → ℝ) : 0 ≤ Ztw2 Γ β m :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem su2_twist_lower (h : AbelianDomination) (A B C : ℕ) {β : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hβ : 0 ≤ β) :
    Real.exp (-(β * (Real.pi ^ 2 * (C + 1) / (2 * ((A + 1) * (B + 1)))))) * Ztw2 (box A B C) β 1 ≤
      Ztw2 (box A B C) β (sgn A B C) := by
  have hp : 0 < Ztw1 (box A B C) β 1 := by rw [Ztw1_one]; exact ZU1_pos _ _
  refine le_of_mul_le_mul_right ?_ hp
  calc _ = (Real.exp (-(β * (Real.pi ^ 2 * (C + 1) / (2 * ((A + 1) * (B + 1)))))) * Ztw1 (box A B C) β 1) *
        Ztw2 (box A B C) β 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (u1_box_lower A B C hβ) (Ztw2_nonneg _ _ _)
    _ ≤ _ := h A B C β hA hB hC hβ

/-- On `2L × 4L × 4L` with `L ≥ π² β / (4 δ)` the twist through a time plane changes `Z` by a fraction `δ` at
most. In three dimensions this scale is `O(β)`, at every weak coupling. -/
theorem su2_onset (h : AbelianDomination) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (L : ℕ) (hL : 1 ≤ L)
    (hs : Real.pi ^ 2 * β / (4 * δ) ≤ L) :
    (1 - δ) * Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β 1 ≤
      Ztw2 (box (2 * L - 1) (4 * L - 1) (4 * L - 1)) β (sgn (2 * L - 1) (4 * L - 1) (4 * L - 1)) := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Ztw2_nonneg _ _ _))
    (su2_twist_lower h (2 * L - 1) (4 * L - 1) (4 * L - 1) (by omega) (by omega) (by omega) hβ)
  have c1 : ((2 * L - 1 : ℕ) : ℝ) + 1 = 2 * L := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((4 * L - 1 : ℕ) : ℝ) + 1 = 4 * L := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [c1, c2]
  have e : β * (Real.pi ^ 2 * (4 * L) / (2 * (2 * L * (4 * L)))) = Real.pi ^ 2 * β / (4 * L) := by
    field_simp; ring
  rw [e]
  have : Real.pi ^ 2 * β / (4 * L) ≤ δ := by
    rw [div_le_iff₀ (by positivity)] at hs ⊢; nlinarith
  linarith [Real.add_one_le_exp (-(Real.pi ^ 2 * β / (4 * L)))]

end YangMills.TrackT3D
