import YangMills.TrackWC.Gauge
import YangMills.TrackWC.Haar

/-!
# Track WC, part 5: the action in the full axial gauge

`En U = Σ_p |U_a U_b - U_d U_c|²` in quaternions; the Wilson action is `β/2 · En` (`boltz_eq`).

* `global_link`, `global_comm`: in the gauge, `En` controls the distance of every link to the reference
  configuration (`h μ` on wrapping links, `1` elsewhere) and the commutators of the `h μ`.
* `local_action`: in the gnomonic chart, for links within `r` of `1`, `En` is the quadratic form `Qd` in the
  link variables and the commutators of the constant modes, up to a relative error `C r`. The constant modes are kept
  exactly: with trivial link variables the only nonzero plaquettes are commutators.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory Quaternion YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
  YangMillsMassGap.R5 YangMills.TrackE YangMills.TrackD

namespace YangMills.TrackWC

variable {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- The configurations of SU(2). -/
abbrev Cf (N : Fin 4 → ℕ) := Link (QTorus N) → S2

/-- Difference around a plaquette. -/
def Fp (U : Cf N) (p : Plaquette (QTorus N)) : ℍ[ℝ] :=
  qt (U (la p)) * qt (U (lb p)) - qt (U (ld p)) * qt (U (lc p))

/-- Twice the action. -/
def En (U : Cf N) : ℝ := ∑ p, ‖Fp U p‖ ^ 2

theorem En_nonneg (U : Cf N) : 0 ≤ En U := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_mul_qt (a : ℍ[ℝ]) (u : S2) : ‖a * qt u‖ = ‖a‖ := by rw [norm_mul, norm_qt, mul_one]
theorem norm_qt_mul (a : ℍ[ℝ]) (u : S2) : ‖qt u * a‖ = ‖a‖ := by rw [norm_mul, norm_qt, one_mul]

theorem norm4 (a b c d : ℍ[ℝ]) : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
theorem norm5 (a b c d e : ℍ[ℝ]) : ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
  linarith [norm_add_le (a + b + c + d) e, norm4 a b c d]

/-- `1 - ½ Re tr u = ½ |u - 1|²`. -/
theorem one_sub_tr (u : S2) :
    1 - (Matrix.trace (u : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = ‖qt u - 1‖ ^ 2 / 2 := by
  have h1 := norm_qt u
  have h2 : ‖qt u - 1‖ ^ 2 = ‖qt u‖ ^ 2 - 2 * inner ℝ (qt u) 1 + ‖(1 : ℍ[ℝ])‖ ^ 2 :=
    norm_sub_sq_real _ _
  rw [trace_eq, h2, h1, norm_one, Quaternion.inner_def]
  simp; ring

theorem plaqTerm_eq (U : Cf N) (p : Plaquette (QTorus N)) : plaqTerm U p = ‖Fp U p‖ ^ 2 / 2 := by
  unfold plaqTerm
  push_cast
  rw [one_sub_tr]
  have : ‖Fp U p‖ = ‖qt (plaquetteHolonomy U p) - 1‖ := by
    rw [← norm_mul_qt (qt (plaquetteHolonomy U p) - 1) (U (ld p) * U (lc p)), sub_mul, one_mul,
      ← qt_mul, plaquetteHolonomy, Fp, qt_mul (U (ld p))]
    congr 2
    rw [← qt_mul]
    congr 1
    show _ = U (la p) * U (lb p) * (U (lc p))⁻¹ * (U (ld p))⁻¹ * (U (ld p) * U (lc p))
    group
  rw [this]

theorem boltz_eq (β : ℝ) (U : Cf N) : boltz β U = Real.exp (-(β / 2 * En U)) := by
  unfold boltz wilsonAction En
  simp only [plaqTerm_eq]
  rw [← Finset.sum_div]; congr 1; ring

/-- Wrapping links. -/
def Wrap (ℓ : Link (QTorus N)) : Prop := ℓ.site ℓ.dir = -1

instance (ℓ : Link (QTorus N)) : Decidable (Wrap ℓ) := by unfold Wrap; infer_instance

theorem Spec.wrap {ℓ : Link (QTorus N)} (h : Spec ℓ) : Wrap ℓ := h.2
theorem Tree.not_wrap {ℓ : Link (QTorus N)} (h : Tree ℓ) : ¬ Wrap ℓ := h.2

/-- Reference values. -/
def rf {X : Type*} (e : X) (h : Fin 4 → X) (ℓ : Link (QTorus N)) : X := if Wrap ℓ then h ℓ.dir else e

section
variable {X : Type*} (e : X) (h : Fin 4 → X) (p : Plaquette (QTorus N))

theorem wrap_lb : Wrap (lb p) ↔ Wrap (ld p) := by
  show qshift p.site p.dir1 p.dir2 = -1 ↔ p.site p.dir2 = -1
  rw [qshift_ne _ p.h_lt.ne']
theorem wrap_lc : Wrap (lc p) ↔ Wrap (la p) := by
  show qshift p.site p.dir2 p.dir1 = -1 ↔ p.site p.dir1 = -1
  rw [qshift_ne _ p.h_lt.ne]
theorem rf_lb : rf e h (lb p) = rf e h (ld p) := by
  unfold rf; simp only [wrap_lb]; rfl
theorem rf_lc : rf e h (lc p) = rf e h (la p) := by
  unfold rf; simp only [wrap_lc]; rfl
theorem corner_iff : Corner p ↔ Wrap (la p) ∧ Wrap (ld p) := Iff.rfl
theorem rf_not_corner (hp : ¬ Corner p) : rf e h (la p) = e ∨ rf e h (ld p) = e := by
  rw [corner_iff, not_and_or] at hp
  exact hp.imp (fun h => if_neg h) fun h => if_neg h
end

/-- The corner plaquette in the plane `μ < ν`. -/
def cp (N : Fin 4 → ℕ) {μ ν : Fin 4} (h : μ < ν) : Plaquette (QTorus N) :=
  ⟨fun κ => if κ = μ ∨ κ = ν then -1 else 0, μ, ν, h⟩

theorem corner_cp {μ ν : Fin 4} (h : μ < ν) : Corner (cp N h) := ⟨if_pos (Or.inl rfl), if_pos (Or.inr rfl)⟩

/-! ## Global bounds -/

theorem norm_Fp_le (U : Cf N) (p : Plaquette (QTorus N)) : ‖Fp U p‖ ≤ √(En U) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun p => ‖Fp U p‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p))

theorem global_link (h : Fin 4 → S2) (v : Off N → S2) (ℓ : Link (QTorus N)) :
    ‖qt (cfg 1 h v ℓ) - qt (rf 1 h ℓ)‖ ≤ KS N * √(En (cfg 1 h v)) := by
  set U := cfg 1 h v
  refine stokes (D := fun ℓ => ‖qt (U ℓ) - qt (rf 1 h ℓ)‖) (Real.sqrt_nonneg _) (fun ℓ hℓ => ?_)
    (fun ℓ hℓ => ?_) (fun p hp => ?_) ℓ
  · dsimp only [U]; rw [cfg_tree _ _ _ hℓ, rf, if_neg hℓ.not_wrap]; simp
  · dsimp only [U]; rw [cfg_spec _ _ _ hℓ, rf, if_pos hℓ.wrap]; simp
  · have hF := norm_Fp_le U p
    unfold Fp at hF
    simp only [rf_lb, rf_lc]
    set A := rf 1 h (la p)
    set B := rf 1 h (ld p)
    have hc : qt A * qt B = qt B * qt A := by
      rcases rf_not_corner 1 h p hp with e | e
      · simp only [A, e, qt_one, one_mul, mul_one]
      · simp only [B, e, qt_one, one_mul, mul_one]
    set a := U (la p)
    set b := U (lb p)
    set c := U (lc p)
    set d := U (ld p)
    constructor
    · have e : qt A * (qt b - qt B) = -((qt a - qt A) * qt b) + (qt a * qt b - qt d * qt c) +
          (qt d - qt B) * qt c + qt B * (qt c - qt A) := by
        simp only [mul_sub, sub_mul, hc]; abel
      rw [← norm_qt_mul (qt b - qt B) A, e]
      have t := norm4 (-((qt a - qt A) * qt b)) (qt a * qt b - qt d * qt c) ((qt d - qt B) * qt c)
        (qt B * (qt c - qt A))
      rw [norm_neg, norm_mul_qt, norm_mul_qt, norm_qt_mul] at t
      linarith
    · have e : qt B * (qt c - qt A) = -((qt d - qt B) * qt c) + -(qt a * qt b - qt d * qt c) +
          (qt a - qt A) * qt b + qt A * (qt b - qt B) := by
        simp only [mul_sub, sub_mul, hc]; abel
      rw [← norm_qt_mul (qt c - qt A) B, e]
      have t := norm4 (-((qt d - qt B) * qt c)) (-(qt a * qt b - qt d * qt c)) ((qt a - qt A) * qt b)
        (qt A * (qt b - qt B))
      rw [norm_neg, norm_neg, norm_mul_qt, norm_mul_qt, norm_qt_mul] at t
      linarith

/-- Commutator of two group elements. -/
def cq (a b : ℍ[ℝ]) : ℍ[ℝ] := a * b - b * a

theorem global_comm (h : Fin 4 → S2) (v : Off N → S2) {μ ν : Fin 4} (hμν : μ < ν) :
    ‖cq (qt (h μ)) (qt (h ν))‖ ≤ 5 * KS N * √(En (cfg 1 h v)) := by
  set U := cfg 1 h v
  set p := cp N hμν
  have hF := norm_Fp_le U p
  have h1 := global_link h v (la p)
  have h2 := global_link h v (lb p)
  have h3 := global_link h v (lc p)
  have h4 := global_link h v (ld p)
  have hw := corner_cp (N := N) hμν
  rw [corner_iff] at hw
  have ra : rf 1 h (la p) = h μ := if_pos hw.1
  have rd : rf 1 h (ld p) = h ν := if_pos hw.2
  rw [rf_lb, rd] at h2
  rw [rf_lc, ra] at h3
  rw [ra] at h1
  rw [rd] at h4
  have hK := KS_ge_one N
  unfold Fp at hF
  change ‖qt (U (la p)) - _‖ ≤ _ at h1
  change ‖qt (U (lb p)) - _‖ ≤ _ at h2
  change ‖qt (U (lc p)) - _‖ ≤ _ at h3
  change ‖qt (U (ld p)) - _‖ ≤ _ at h4
  set a := U (la p)
  set b := U (lb p)
  set c := U (lc p)
  set d := U (ld p)
  have e : cq (qt (h μ)) (qt (h ν)) = -((qt a - qt (h μ)) * qt b) + -(qt (h μ) * (qt b - qt (h ν))) +
      (qt a * qt b - qt d * qt c) + (qt d - qt (h ν)) * qt c + qt (h ν) * (qt c - qt (h μ)) := by
    unfold cq; simp only [mul_sub, sub_mul]; abel
  have hs := Real.sqrt_nonneg (En U)
  have hKs : √(En U) ≤ KS N * √(En U) := le_mul_of_one_le_left hs hK
  rw [e]
  refine (norm5 _ _ _ _ _).trans ?_
  rw [norm_neg, norm_neg, norm_mul_qt, norm_qt_mul, norm_mul_qt, norm_qt_mul]
  linarith

/-! ## The quadratic form -/

/-- Imaginary quaternions. -/
def im : V3 →ₗ[ℝ] ℍ[ℝ] := toH.toLinearMap ∘ₗ LinearMap.inr ℝ ℝ V3

theorem im_apply (q : V3) : im q = ⟨0, q 0, q 1, q 2⟩ := rfl

theorem norm_im_sq (q : V3) : ‖im q‖ ^ 2 = nsq q := by
  rw [sq, ← normSq_eq_norm_mul_self]
  show normSq (toH (0, q)) = _
  rw [normSq_toH]; simp [n4]

/-- Exterior derivative of a link function. -/
def dY {X : Type*} [AddCommGroup X] (Y : Link (QTorus N) → X) (p : Plaquette (QTorus N)) : X :=
  Y (la p) + Y (lb p) - Y (lc p) - Y (ld p)

/-- The linearized plaquette, with the commutator of the constant modes at the corners. -/
def Lp (h : Fin 4 → V3) (y : Off N → V3) (p : Plaquette (QTorus N)) : ℍ[ℝ] :=
  im (dY (cfg 0 0 y) p) + if Corner p then cq (im (h p.dir1)) (im (h p.dir2)) else 0

/-- The quadratic form. -/
def Qd (h : Fin 4 → V3) (y : Off N → V3) : ℝ := ∑ p, ‖Lp h y p‖ ^ 2

theorem Qd_nonneg (h : Fin 4 → V3) (y : Off N → V3) : 0 ≤ Qd h y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_Lp_le (h : Fin 4 → V3) (y : Off N → V3) (p : Plaquette (QTorus N)) :
    ‖Lp h y p‖ ≤ √(Qd h y) :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun p => ‖Lp h y p‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ p))

theorem linear_link (h : Fin 4 → V3) (y : Off N → V3) (ℓ : Link (QTorus N)) :
    ‖im (cfg 0 0 y ℓ)‖ ≤ KS N * √(Qd h y) := by
  set Y := cfg 0 0 y
  refine stokes (D := fun ℓ => ‖im (Y ℓ)‖) (Real.sqrt_nonneg _) (fun ℓ hℓ => ?_)
    (fun ℓ hℓ => ?_) (fun p hp => ?_) ℓ
  · dsimp only [Y]; rw [cfg_tree _ _ _ hℓ]; simp
  · dsimp only [Y]; rw [cfg_spec _ _ _ hℓ]; simp
  · have hF := norm_Lp_le h y p
    rw [Lp, if_neg hp, add_zero, dY, map_sub, map_sub, map_add] at hF
    change ‖im (Y (la p)) + im (Y (lb p)) - im (Y (lc p)) - im (Y (ld p))‖ ≤ _ at hF
    dsimp only
    set a := im (Y (la p))
    set b := im (Y (lb p))
    set c := im (Y (lc p))
    set d := im (Y (ld p))
    constructor
    · have e : b = (a + b - c - d) - a + c + d := by abel
      have t := (norm_add_le ((a + b - c - d) - a + c) d).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_sub_le (a + b - c - d) a) (le_refl ‖c‖))) le_rfl)
      rw [← e] at t; linarith
    · have e : c = a + b - d - (a + b - c - d) := by abel
      have t := (norm_sub_le (a + b - d) (a + b - c - d)).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (norm_add_le a b) le_rfl)) le_rfl)
      rw [← e] at t; linarith

theorem dY_im_le (h : Fin 4 → V3) (y : Off N → V3) (p : Plaquette (QTorus N)) :
    ‖im (dY (cfg 0 0 y) p)‖ ≤ 4 * (KS N * √(Qd h y)) := by
  have h1 := linear_link h y (la p)
  have h2 := linear_link h y (lb p)
  have h3 := linear_link h y (lc p)
  have h4 := linear_link h y (ld p)
  rw [dY, map_sub, map_sub, map_add]
  have := (norm_sub_le (im (cfg 0 0 y (la p)) + im (cfg 0 0 y (lb p)) - im (cfg 0 0 y (lc p)))
    (im (cfg 0 0 y (ld p)))).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

/-! ## Local comparison -/

/-- Normalization factor of the chart. -/
def sf (q : V3) : ℝ := (√(1 + nsq q))⁻¹

theorem qt_ug (q : V3) : qt (ug q) = sf q • (1 + im q) := by
  rw [← toH_c4, c4_ug, map_smul]
  congr 1
  ext <;> simp [toH_apply, im_apply]

theorem ug_zero : ug 0 = 1 := by
  apply qt_injective
  rw [qt_ug, sf, nsq_eq_zero.2 rfl, qt_one]; simp

theorem sf_le_one (q : V3) : sf q ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [nsq_nonneg q]))
theorem sf_pos (q : V3) : 0 < sf q := inv_pos.2 (Real.sqrt_pos.2 (by linarith [nsq_nonneg q]))
theorem one_sub_sf_le (q : V3) : 1 - sf q ≤ nsq q := by
  have h0 := nsq_nonneg q
  have h1 : √(1 + nsq q) ≤ 1 + nsq q := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 : (1 + nsq q)⁻¹ ≤ sf q := inv_anti₀ (Real.sqrt_pos.2 (by linarith : (0:ℝ) < 1 + nsq q)) h1
  have h3 : 1 - nsq q ≤ (1 + nsq q)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]; nlinarith
  linarith

theorem sf_sub_le (q q' : V3) : |sf q - sf q'| ≤ |nsq q - nsq q'| := by
  have h0 := nsq_nonneg q
  have h0' := nsq_nonneg q'
  have a1 : 1 ≤ √(1 + nsq q) := Real.one_le_sqrt.2 (by linarith)
  have a2 : 1 ≤ √(1 + nsq q') := Real.one_le_sqrt.2 (by linarith)
  have b1 := Real.sq_sqrt (show 0 ≤ 1 + nsq q by linarith)
  have b2 := Real.sq_sqrt (show 0 ≤ 1 + nsq q' by linarith)
  unfold sf
  set s := √(1 + nsq q)
  set t := √(1 + nsq q')
  have e : nsq q - nsq q' = (s - t) * (s + t) := by linear_combination b2 - b1
  have e2 : s⁻¹ - t⁻¹ = -(s - t) * (s⁻¹ * t⁻¹) := by field_simp; ring
  rw [e, e2, abs_mul, abs_neg, abs_mul (s - t) (s + t)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (s - t))
  have p1 : 0 < s := by linarith
  have p2 : 0 < t := by linarith
  have i3 : s⁻¹ * t⁻¹ ≤ 1 :=
    mul_le_one₀ (inv_le_one_of_one_le₀ a1) (inv_pos.2 p2).le (inv_le_one_of_one_le₀ a2)
  have i4 : 0 ≤ s⁻¹ * t⁻¹ := by positivity
  rw [abs_of_nonneg i4, abs_of_nonneg (by linarith)]
  linarith

/-- One plaquette. `A`, `B` are the reference values, `a`, `b`, `c`, `d` the links. -/
theorem plaq_local {r Y : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {A B a b c d : ℍ[ℝ]} {sa sb sc sd : ℝ}
    (hA : ‖A‖ ≤ r) (hB : ‖B‖ ≤ r) (ha : ‖a‖ ≤ r) (hc : ‖c‖ ≤ r) (hd : ‖d‖ ≤ r)
    (ya : ‖a - A‖ ≤ Y) (yb : ‖b - B‖ ≤ Y) (yc : ‖c - A‖ ≤ Y) (yd : ‖d - B‖ ≤ Y)
    (sa0 : 0 ≤ sa) (sb0 : 0 ≤ sb) (sa1 : sa ≤ 1) (sb1 : sb ≤ 1)
    (sc1 : sc ≤ 1) (sar : 1 - sa ≤ r ^ 2) (sbr : 1 - sb ≤ r ^ 2) (sc0 : 0 ≤ sc)
    (sac : |sa - sc| ≤ 4 * r * Y) (sbd : |sb - sd| ≤ 4 * r * Y) :
    ‖(sa • (1 + a)) * (sb • (1 + b)) - (sd • (1 + d)) * (sc • (1 + c)) -
      ((a - A) + (b - B) - (c - A) - (d - B) + (A * B - B * A))‖ ≤
      r * (2 * ‖(a - A) + (b - B) - (c - A) - (d - B) + (A * B - B * A)‖ + 40 * Y) := by
  set L := (a - A) + (b - B) - (c - A) - (d - B) + (A * B - B * A) with hL
  have hY : 0 ≤ Y := (norm_nonneg _).trans ya
  let e := A * (b - B) + (a - A) * B + (a - A) * (b - B) - B * (c - A) - (d - B) * A -
    (d - B) * (c - A)
  have he : ‖e‖ ≤ 8 * r * Y := by
    have e1 : ‖A * (b - B)‖ ≤ r * Y := (norm_mul_le _ _).trans (mul_le_mul hA yb (norm_nonneg _) hr)
    have e2 : ‖(a - A) * B‖ ≤ Y * r := (norm_mul_le _ _).trans (mul_le_mul ya hB (norm_nonneg _) hY)
    have e3 : ‖(a - A) * (b - B)‖ ≤ (r + r) * Y := (norm_mul_le _ _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add ha hA)) yb (norm_nonneg _) (by linarith))
    have e4 : ‖B * (c - A)‖ ≤ r * Y := (norm_mul_le _ _).trans (mul_le_mul hB yc (norm_nonneg _) hr)
    have e5 : ‖(d - B) * A‖ ≤ Y * r := (norm_mul_le _ _).trans (mul_le_mul yd hA (norm_nonneg _) hY)
    have e6 : ‖(d - B) * (c - A)‖ ≤ (r + r) * Y := (norm_mul_le _ _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hd hB)) yc (norm_nonneg _) (by linarith))
    have t1 := norm_sub_le (A * (b - B) + (a - A) * B + (a - A) * (b - B) - B * (c - A) - (d - B) * A)
      ((d - B) * (c - A))
    have t2 := norm_sub_le (A * (b - B) + (a - A) * B + (a - A) * (b - B) - B * (c - A)) ((d - B) * A)
    have t3 := norm_sub_le (A * (b - B) + (a - A) * B + (a - A) * (b - B)) (B * (c - A))
    have t4 := norm_add_le (A * (b - B) + (a - A) * B) ((a - A) * (b - B))
    have t5 := norm_add_le (A * (b - B)) ((a - A) * B)
    show ‖_‖ ≤ _
    linarith
  have key : (sa • (1 + a)) * (sb • (1 + b)) - (sd • (1 + d)) * (sc • (1 + c)) - L =
      (sa * sb - 1) • L + (sa * sb) • e + (sa * sb - sd * sc) • ((1 + d) * (1 + c)) := by
    have h1 : (1 + a) * (1 + b) - (1 + d) * (1 + c) = L + e := by
      simp only [hL, e]; noncomm_ring
    have h2 : (1 + a) * (1 + b) = L + e + (1 + d) * (1 + c) := by rw [← h1]; abel
    rw [smul_mul_smul_comm, smul_mul_smul_comm, h2]
    module
  have f1 : ‖(sa * sb - 1) • L‖ ≤ 2 * r * ‖L‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg sa0 sb0]
  have f2 : ‖(sa * sb) • e‖ ≤ 8 * r * Y := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg sa0 sb0)]
    calc sa * sb * ‖e‖ ≤ 1 * ‖e‖ :=
          mul_le_mul_of_nonneg_right (mul_le_one₀ sa1 sb0 sb1) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact he
  have f3 : ‖(sa * sb - sd * sc) • ((1 + d) * (1 + c))‖ ≤ 8 * r * Y * 4 := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have e : sa * sb - sd * sc = (sa - sc) * sb + (sb - sd) * sc := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg sb0, abs_of_nonneg sc0]
      have := mul_le_of_le_one_right (abs_nonneg (sa - sc)) sb1
      have := mul_le_of_le_one_right (abs_nonneg (sb - sd)) sc1
      linarith
    · have g : ∀ z : ℍ[ℝ], ‖z‖ ≤ r → ‖1 + z‖ ≤ 2 := fun z hz => by
        have := norm_add_le (1 : ℍ[ℝ]) z; rw [norm_one] at this; linarith
      refine (norm_mul_le _ _).trans ((mul_le_mul (g d hd) (g c hc) (norm_nonneg _) zero_le_two).trans ?_)
      norm_num
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  linarith

/-- The chart configuration: link variables `y` around the reference with constant modes `h`. -/
def Pc (h : Fin 4 → V3) (y : Off N → V3) (ℓ : Link (QTorus N)) : V3 := cfg 0 0 y ℓ + rf 0 h ℓ

theorem Pc_eq (h : Fin 4 → V3) (y : Off N → V3) :
    Pc h y = cfg 0 h fun ℓ => y ℓ + rf 0 h ℓ.1 := by
  funext ℓ
  unfold Pc
  by_cases ht : Tree ℓ
  · rw [cfg_tree _ _ _ ht, cfg_tree _ _ _ ht, rf, if_neg ht.not_wrap, add_zero]
  · by_cases hs : Spec ℓ
    · rw [cfg_spec _ _ _ hs, cfg_spec _ _ _ hs, rf, if_pos hs.wrap]; simp
    · rw [cfg_off _ _ _ ⟨ℓ, ht, hs⟩, cfg_off _ _ _ ⟨ℓ, ht, hs⟩]

/-- The constant of the local comparison. -/
def CL (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : ℝ :=
  Fintype.card (Plaquette (QTorus N)) * ((2 + 40 * KS N) * (2 + (2 + 40 * KS N)))

theorem CL_nonneg (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] : 0 ≤ CL N := by
  have := KS_ge_one N; unfold CL; positivity

theorem norm_im_le {q : V3} {r : ℝ} (hr : 0 ≤ r) (h : nsq q ≤ r ^ 2) : ‖im q‖ ≤ r :=
  (sq_le_sq₀ (norm_nonneg _) hr).1 (by rw [norm_im_sq]; exact h)

/-- **The action near the trivial flat connection**, constant modes kept exactly. -/
theorem local_action {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) {h : Fin 4 → V3} {y : Off N → V3}
    (hh : ∀ μ, nsq (h μ) ≤ r ^ 2) (hP : ∀ ℓ, nsq (Pc h y ℓ) ≤ r ^ 2) :
    |En (fun ℓ => ug (Pc h y ℓ)) - Qd h y| ≤ CL N * r * Qd h y := by
  set M := √(Qd h y) with hM
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hM2 : M ^ 2 = Qd h y := Real.sq_sqrt (Qd_nonneg _ _)
  have hK := KS_ge_one N
  set k := 2 + 40 * KS N with hk
  have hrf : ∀ ℓ : Link (QTorus N), nsq (rf 0 h ℓ) ≤ r ^ 2 := fun ℓ => by
    unfold rf; split_ifs
    · exact hh _
    · rw [nsq_eq_zero.2 rfl]; positivity
  have hy : ∀ ℓ, im (Pc h y ℓ) - im (rf 0 h ℓ) = im (cfg 0 0 y ℓ) := fun ℓ => by
    rw [← map_sub]; congr 1; simp [Pc]
  have hyl : ∀ ℓ, ‖im (Pc h y ℓ) - im (rf 0 h ℓ)‖ ≤ KS N * M := fun ℓ => by
    rw [hy]; exact linear_link h y ℓ
  have hn : ∀ ℓ, ‖im (Pc h y ℓ)‖ ≤ r := fun ℓ => norm_im_le hr (hP ℓ)
  have hsd : ∀ ℓ ℓ' : Link (QTorus N), rf 0 h ℓ = rf 0 h ℓ' → |sf (Pc h y ℓ) - sf (Pc h y ℓ')| ≤ 4 * r * (KS N * M) :=
    fun ℓ ℓ' e => by
      refine (sf_sub_le _ _).trans ?_
      rw [← norm_im_sq, ← norm_im_sq]
      have h1 := hyl ℓ
      have h2 := hyl ℓ'
      rw [← e] at h2
      have h3 : |‖im (Pc h y ℓ)‖ - ‖im (Pc h y ℓ')‖| ≤ 2 * (KS N * M) := by
        refine (abs_norm_sub_norm_le _ _).trans ?_
        have := norm_sub_le (im (Pc h y ℓ) - im (rf 0 h ℓ)) (im (Pc h y ℓ') - im (rf 0 h ℓ))
        rw [sub_sub_sub_cancel_right] at this
        linarith
      rw [sq_sub_sq, abs_mul]
      have h4 : |‖im (Pc h y ℓ)‖ + ‖im (Pc h y ℓ')‖| ≤ 2 * r := by
        rw [abs_of_nonneg (by positivity)]; linarith [hn ℓ, hn ℓ']
      calc _ ≤ 2 * r * (2 * (KS N * M)) := mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hp : ∀ p : Plaquette (QTorus N),
      |‖Fp (fun ℓ => ug (Pc h y ℓ)) p‖ ^ 2 - ‖Lp h y p‖ ^ 2| ≤ k * (2 + k) * r * M ^ 2 := fun p => by
    have hc := rf_lc (0 : V3) h p
    have hb := rf_lb (0 : V3) h p
    have y1 := hyl (la p)
    have y2 := hyl (lb p)
    have y3 := hyl (lc p)
    have y4 := hyl (ld p)
    rw [hb] at y2
    rw [hc] at y3
    have hL : (im (Pc h y (la p)) - im (rf 0 h (la p))) + (im (Pc h y (lb p)) - im (rf 0 h (ld p))) -
        (im (Pc h y (lc p)) - im (rf 0 h (la p))) - (im (Pc h y (ld p)) - im (rf 0 h (ld p))) +
        (im (rf 0 h (la p)) * im (rf 0 h (ld p)) - im (rf 0 h (ld p)) * im (rf 0 h (la p))) = Lp h y p := by
      rw [← hb, ← hc, hy (lb p), hy (lc p), hb, hc, hy, hy, Lp, dY, map_sub, map_sub, map_add]
      congr 1
      split_ifs with hcr
      · rw [corner_iff] at hcr
        rw [rf, if_pos hcr.1, rf, if_pos hcr.2]; rfl
      · rcases rf_not_corner (0 : V3) h p hcr with e | e <;> rw [e] <;> simp
    have key := plaq_local (Y := KS N * M) hr hr1 (norm_im_le hr (hrf (la p))) (norm_im_le hr (hrf (ld p)))
      (hn (la p)) (hn (lc p)) (hn (ld p)) y1 y2 y3 y4 (sf_pos _).le (sf_pos _).le
      (sf_le_one _) (sf_le_one _) (sf_le_one _)
      ((one_sub_sf_le _).trans (hP (la p))) ((one_sub_sf_le _).trans (hP (lb p))) (sf_pos _).le
      (hsd _ _ hc.symm) (hsd _ _ hb)
    rw [hL, ← qt_ug, ← qt_ug, ← qt_ug, ← qt_ug] at key
    change ‖Fp (fun ℓ => ug (Pc h y ℓ)) p - Lp h y p‖ ≤ _ at key
    have hLp := norm_Lp_le h y p
    rw [← hM] at hLp
    set F := Fp (fun ℓ => ug (Pc h y ℓ)) p
    have k0 : 0 ≤ k := by positivity
    have k1 : ‖F - Lp h y p‖ ≤ r * (k * M) := key.trans (mul_le_mul_of_nonneg_left (by
      rw [hk]; nlinarith) hr)
    have k2 := (abs_norm_sub_norm_le F (Lp h y p)).trans k1
    have k3 : ‖F‖ + ‖Lp h y p‖ ≤ (2 + k) * M := by
      have := (abs_le.1 k2).2
      have : r * (k * M) ≤ k * M := mul_le_of_le_one_left (by positivity) hr1
      linarith
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖F‖ + ‖Lp h y p‖)]
    calc _ ≤ (2 + k) * M * (r * (k * M)) := mul_le_mul k3 k2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  unfold En
  rw [show Qd h y = ∑ p, ‖Lp h y p‖ ^ 2 from rfl, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => hp p).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hM2, CL, ← hk]
  show _ = _ * Qd h y
  ring

end YangMills.TrackWC
