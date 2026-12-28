import MassGap.FluxReachRef

/-! # Every core configuration reaches a reference

* `flux_step`: the flux is the same for all configurations of a class, so the 64 references lie in different classes;
* `reach`: a configuration with few bad cubes in each window is joined to the reference of its flux;
* `ruleReached`: hence `RuleReached`, for every group with a double cover by `SU(2)`, with the constant `100` of `sparse`
  replaced by a larger one (`sparseBy`), and for some `δ > 0`.

Nothing here uses `CoreBox` or any measure. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset Cochain Filter
open YangMills.LocalBox YangMills.Transfer
open scoped Quaternion

variable {g : GaugeGroup}

/-! ## The flux as an invariant of the class -/

theorem clean_two (κ : DoubleCover g) {l : ℕ+} {U : Configuration g l} {c : Cube l} (h : U ∈ clean κ.toCover c) :
    U ∈ clean (κ.coverAt 2) c := by
  obtain ⟨u, hu, hn⟩ := h
  refine ⟨u, hu, fun p hp => ?_⟩
  have h1 : 0 < ((coverPlaq u p : SU).val.val.trace).re := hn p hp
  change 2 - 2 < ((coverPlaq u p : SU).val.val.trace).re
  linarith

/-- The bad cubes. -/
def Bad {l : ℕ+} (κ : Cover g) (U : Configuration g l) : Set (Cube l) := {c | U ∉ clean κ c}

theorem closed_off {l : ℕ+} (κ : DoubleCover g) (U : Configuration g l) {u : Site l × Axis → SU} (hu : ∀ e, κ.π (u e) = U e)
    (x : Site l) (k : Axis) (h : (x, k) ∉ Bad κ.toCover U) : d (sgn u) x (co3 k) = 0 :=
  (sgn_clean κ le_rfl (clean_two κ (not_not.1 h)) hu).2

/-- The flux through the coordinate planes. -/
def flux {l : ℕ+} (κ : DoubleCover g) (U : Configuration g l) (S : Finset Axis) : ZMod 2 :=
  period (n := l.val) (Fl (Bad κ.toCover U) (sgn (lft κ U))) S

section Invariance
variable {P D : ℕ+}

/-- The lowest corner of the box around the cells of a ball. -/
def low (c : Site P) (r s : ℕ) : Site (P * D) := fun a =>
  (((c a).val : ℤ) * (D : ℕ) - r * (D : ℕ) - (s + 1) : ℤ)

/-- Sites near the cells of a ball lie in one box. -/
theorem near_ball {c : Site P} {r s : ℕ} (hs : (2 * r + 1) * D + 2 * s + 2 < (P * D : ℕ+).val) {y x : Site (P * D)}
    (hy : cellOf P D y ∈ ball c r) (hx : ∀ a, cdist (x a) (y a) ≤ s) (A : Finset Axis) :
    Inside (n := (P * D : ℕ+).val)
      (low c r s)
      ((2 * r + 1) * D + 2 * s + 2) x A := by
  intro a
  obtain ⟨m, hm⟩ : ∃ m, m = (cellOf P D y a - c a).valMinAbs := ⟨_, rfl⟩
  have hmr : m.natAbs ≤ r := hm ▸ mem_ball.1 hy a
  obtain ⟨j, hj⟩ : ∃ j, j = (x a - y a).valMinAbs := ⟨_, rfl⟩
  have hjs : j.natAbs ≤ s := hj ▸ hx a
  obtain ⟨q, hq⟩ : ∃ q, q = (y a).val / (D : ℕ) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = (y a).val % (D : ℕ) := ⟨_, rfl⟩
  have heD : e < D := he ▸ Nat.mod_lt _ D.pos
  have hqe : (D : ℕ) * q + e = (y a).val := by rw [hq, he]; exact Nat.div_add_mod _ _
  have h1 : (((q : ℤ) - (c a).val - m : ℤ) : ZMod P.val) = 0 := by
    have : cellOf P D y a = ((q : ℕ) : ZMod P.val) := by rw [hq]; rfl
    push_cast
    rw [hm, ZMod.coe_valMinAbs, this, ZMod.natCast_zmod_val]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
  have h2 : y a = (((D : ℕ) * ((c a).val + m) + e : ℤ) : ZMod (P * D : ℕ+).val) := by
    have h3 : (((y a).val : ℤ) : ZMod (P * D : ℕ+).val) = y a := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← h3, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-k, ?_⟩
    have h4 : (((P * D : ℕ+).val : ℕ) : ℤ) = (P : ℕ) * (D : ℕ) := by rw [side_eq]; push_cast; rfl
    rw [h4, ← hqe]
    have h5 : (q : ℤ) = (c a).val + m + (P : ℕ) * k := by
      have : (q : ℤ) - (c a).val - m = (P : ℕ) * k := hk
      linarith
    push_cast; rw [h5]; ring
  have h3 : x a = y a + (j : ZMod (P * D : ℕ+).val) := by rw [hj, ZMod.coe_valMinAbs]; ring
  obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (m + r) * (D : ℕ) + e + j + s + 1 := ⟨_, rfl⟩
  have hmD : 0 ≤ (m + r) * ((D : ℕ) : ℤ) := mul_nonneg (by omega) (by positivity)
  have hmD' : (m + r) * ((D : ℕ) : ℤ) ≤ 2 * r * (D : ℕ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have ht0 : 0 < t := by omega
  have hcast : (((2 * r + 1) * D + 2 * s + 2 : ℕ) : ℤ) = 2 * r * (D : ℕ) + (D : ℕ) + 2 * s + 2 := by push_cast; ring
  have ht1 : t < (((2 * r + 1) * D + 2 * s + 2 : ℕ) : ℤ) := by rw [hcast]; omega
  have h4 : x a - (((c a).val : ℤ) * (D : ℕ) - r * (D : ℕ) - (s + 1) : ℤ) = ((t.toNat : ℕ) : ZMod (P * D : ℕ+).val) := by
    have h5 : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg ht0.le
    rw [← Int.cast_natCast (R := ZMod (P * D : ℕ+).val), h5, h3, h2, ← Int.cast_add, ← Int.cast_sub, ht]
    congr 1; ring
  show (x a - (((c a).val : ℤ) * (D : ℕ) - r * (D : ℕ) - (s + 1) : ℤ)).val < _ ∧ (_ → 0 <
    (x a - (((c a).val : ℤ) * (D : ℕ) - r * (D : ℕ) - (s + 1) : ℤ)).val)
  rw [h4, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- **The flux does not change under a step.** -/
theorem flux_step (κ : DoubleCover g) (hD : 24 ≤ (D : ℕ)) {U V : Configuration g (P * D)}
    (h : (lineRule κ.toCover P D (D / 2)).Step U V) (S : Finset Axis) : flux κ U S = flux κ V S := by
  obtain ⟨hU, hV, c, r, hr, hUV⟩ := h
  have hP : 4 ≤ (P : ℕ) := by omega
  have hdiam : ∀ {W : Configuration g (P * D)}, W ∈ (lineRule κ.toCover P D (D / 2)).good → ∀ K ∈ parts (Bad κ.toCover W),
      diam K < (D : ℕ) / 2 := fun hW K hK => diam_lt_of_good (by omega) (by omega) (show 3 ≤ (P : ℕ) by omega) hW hK
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hsz : (2 * r + 1) * (D : ℕ) + 2 * (D + 4) + 2 < (P * D : ℕ+).val := by
    rw [hside]
    have : (2 * r + 4) * (D : ℕ) ≤ P * D := Nat.mul_le_mul_right _ hr
    have e : (2 * r + 4) * (D : ℕ) = (2 * r + 1) * D + 3 * D := by ring
    omega
  let near : Set (Cube (P * D)) := {e | ∃ y, cellOf P D y ∈ ball c r ∧ ∀ a, cdist (e.1 a) (y a) ≤ 3}
  have hlft : ∀ e : Site (P * D) × Axis, cellOf P D e.1 ∉ ball c r → lft κ U e = lft κ V e := fun e he =>
    congrArg (fun x : g.image => (κ.surj x).choose) (hUV e he)
  have hUV' : ∀ e ∉ near, ∀ p ∈ faces e, ∀ b : Site (P * D) × Axis, b.1 ∈ corners p → cellOf P D b.1 ∉ ball c r := by
    intro e he p hp b hb hcon
    refine he ⟨b.1, hcon, fun a => ?_⟩
    obtain ⟨m, hm, h1⟩ := corner_offset hp hb a
    rw [cdist_comm, h1]
    have := cdist_add_le (e.1 a) (e.1 a) m
    rw [cdist_self] at this; omega
  have hplaq : ∀ e ∉ near, ∀ p ∈ faces e, coverPlaq (lft κ U) p = coverPlaq (lft κ V) p := fun e he p hp => by
    unfold coverPlaq
    rw [hlft (p.1, _) (hUV' e he p hp (p.1, _) (by simp [corners])),
      hlft (p.1 + Pi.single p.2.val.1 1, _) (hUV' e he p hp (p.1 + Pi.single p.2.val.1 1, _) (by simp [corners])),
      hlft (p.1 + Pi.single p.2.val.2 1, _) (hUV' e he p hp (p.1 + Pi.single p.2.val.2 1, _) (by simp [corners])),
      hlft (p.1, p.2.val.2) (hUV' e he p hp (p.1, p.2.val.2) (by simp [corners]))]
  refine period_Fl_eq (z := low c r (D + 4)) (sgn_deg _) (sgn_deg _) (closed_off κ U (lft_spec κ U)) (closed_off κ V (lft_spec κ V))
    (hdiam hU) (hdiam hV) (by rw [hside]; nlinarith [Nat.div_mul_le_self (D : ℕ) 2]) hsz near ?_ ?_ ?_ ?_ S
  · intro x A hA
    have : ∃ p : Directions, A = {p.val.1, p.val.2} := by
      by_cases h0 : sgn (lft κ U) x A = 0
      · exact deg_two (sgn_deg _) (fun h1 => hA (h0.trans h1.symm) : sgn (lft κ V) x A ≠ 0)
      · exact deg_two (sgn_deg _) h0
    obtain ⟨p, rfl⟩ := this
    by_contra hcon
    refine hA ?_
    have hfar : ∀ y : Site (P * D), (∀ a, cdist (x a) (y a) ≤ D + 4) → cellOf P D y ∉ ball c r := fun y hy hc =>
      hcon (near_ball hsz hc hy _)
    have h1 : ∀ k : Axis, cellOf P D (x + Pi.single k 1) ∉ ball c r := fun k => hfar _ fun a => by
      rw [cdist_comm]
      have := cdist_step x k a (x a)
      rw [cdist_self] at this; omega
    have h0 : cellOf P D x ∉ ball c r := hfar _ fun a => by rw [cdist_self]; omega
    rw [sgn_pair, sgn_pair]
    unfold coverPlaq
    rw [hlft (x, _) h0, hlft (x + Pi.single p.val.1 1, _) (h1 _), hlft (x + Pi.single p.val.2 1, _) (h1 _), hlft (x, p.val.2) h0]
  · intro e he
    refine not_congr ⟨fun h => clean_congr _ e (fun p hp b hb => hUV b (hUV' e he p hp b hb)) h,
      fun h => clean_congr _ e (fun p hp b hb => (hUV b (hUV' e he p hp b hb)).symm) h⟩
  · intro x k he
    refine d_congr_cube fun p hp => ?_
    rw [sgn_pair, sgn_pair, hplaq _ he p hp]
  · rintro e ⟨y0, hy0, hey⟩ e' ht y hy A
    refine near_ball hsz hy0 (fun a => ?_) A
    have h1 := hy a
    have h2 : cdist (e'.1 a) (e.1 a) ≤ 1 := by
      rcases ht with ht | rfl
      · rw [cdist_comm]; exact touch_cdist ht a
      · rw [cdist_self]; omega
    have h3 := hey a
    have h4 := cdist_triangle (y a) (e'.1 a) (y0 a)
    have h5 := cdist_triangle (e'.1 a) (e.1 a) (y0 a)
    omega

end Invariance

/-! ## Mixtures of two close lifts -/

section Mix
variable {l : ℕ+}

theorem dist_inv' (a b : SU) : dist (quat a⁻¹) (quat b⁻¹) = dist (quat a) (quat b) := by
  rw [← dist_mul_left' a, ← dist_mul_right' b, mul_inv_cancel, one_mul, mul_assoc, inv_mul_cancel, mul_one, dist_comm]

theorem dist_mul_le (a b a' b' : SU) : dist (quat (a * b)) (quat (a' * b')) ≤ dist (quat a) (quat a') + dist (quat b) (quat b') := by
  refine (dist_triangle _ (quat (a' * b)) _).trans ?_
  rw [dist_mul_right', dist_mul_left']

theorem dist_plaq {u v : Site l × Axis → SU} {ε : ℝ} {p : Site l × Directions}
    (h : ∀ e : Site l × Axis, e.1 ∈ corners p → e.2 = p.2.val.1 ∨ e.2 = p.2.val.2 → (e.1 = p.1 + Pi.single p.2.val.1 1 → e.2 = p.2.val.2) →
      (e.1 = p.1 + Pi.single p.2.val.2 1 → e.2 = p.2.val.1) → dist (quat (u e)) (quat (v e)) ≤ ε) (hl : 2 ≤ l.val) :
    dist (quat (coverPlaq u p)) (quat (coverPlaq v p)) ≤ 4 * ε := by
  have hab := p.2.2.ne
  obtain ⟨s1, s12, -, -, -⟩ := site_ne hl p.1 hab
  obtain ⟨s2, s21, -, -, -⟩ := site_ne hl p.1 hab.symm
  have h1 := h (p.1, p.2.val.1) (by simp [corners]) (Or.inl rfl) (fun h => absurd h.symm s1) (fun h => absurd h.symm s2)
  have h2 := h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) (by simp [corners]) (Or.inr rfl) (fun _ => rfl) (fun h => absurd h s12)
  have h3 := h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) (by simp [corners]) (Or.inl rfl) (fun h => absurd h s21) (fun _ => rfl)
  have h4 := h (p.1, p.2.val.2) (by simp [corners]) (Or.inr rfl) (fun h => absurd h.symm s1) (fun h => absurd h.symm s2)
  unfold coverPlaq
  refine (dist_mul_le _ _ _ _).trans ?_
  have a2 := dist_mul_le (u (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) ((u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (u (p.1, p.2.val.2))⁻¹)
    (v (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) ((v (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (v (p.1, p.2.val.2))⁻¹)
  have a3 := dist_mul_le (u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ (u (p.1, p.2.val.2))⁻¹
    (v (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ (v (p.1, p.2.val.2))⁻¹
  rw [dist_inv', dist_inv'] at a3
  linarith

/-- Gauge transformation of a lift. -/
def gau (h : Site l → SU) (v : Site l × Axis → SU) : Site l × Axis → SU := fun e => h e.1 * v e * (h (e.1 + Pi.single e.2 1))⁻¹

theorem plaq_gau (h : Site l → SU) (v : Site l × Axis → SU) (p : Site l × Directions) :
    coverPlaq (gau h v) p = h p.1 * coverPlaq v p * (h p.1)⁻¹ := by
  have e : p.1 + Pi.single p.2.val.1 1 + Pi.single p.2.val.2 1 = p.1 + Pi.single p.2.val.2 1 + Pi.single p.2.val.1 1 :=
    add_right_comm _ _ _
  simp only [coverPlaq, gau, e]; group

theorem dist_conj_sg (h a : SU) (z : ZMod 2) : dist (quat (h * a * h⁻¹)) (quat (sg z)) = dist (quat a) (quat (sg z)) := by
  have : sg z = h * sg z * h⁻¹ := by rw [← sg_comm, mul_inv_cancel_right]
  conv_lhs => rw [this]
  rw [dist_mul_right', dist_mul_left']

/-- **Mixtures are clean.** `u` and `v'` are close on the links of the cube, and `v'` is a gauge transform of `v`. -/
theorem mix_clean (κ : DoubleCover g) {ε₀ : ℝ} (hcl : ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → SU), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (quat (coverPlaq u p)) (quat (sg z)) < ε₀) →
      U ∈ clean κ.toCover c) (hl : 2 ≤ l.val) {u v : Site l × Axis → SU} {h : Site l → SU} {ε r : ℝ} (hε : 4 * ε + r < ε₀)
    (hε0 : 0 ≤ ε) (hv : ∀ p, ∃ z, dist (quat (coverPlaq v p)) (quat (sg z)) ≤ r) {c : Cube l}
    (hc : ∀ p ∈ faces c, ∀ e : Site l × Axis, e.1 ∈ corners p → e.2 = p.2.val.1 ∨ e.2 = p.2.val.2 →
      (e.1 = p.1 + Pi.single p.2.val.1 1 → e.2 = p.2.val.2) → (e.1 = p.1 + Pi.single p.2.val.2 1 → e.2 = p.2.val.1) →
      dist (quat (u e)) (quat (gau h v e)) ≤ ε) {W : Configuration g l}
    (hW : ∀ e, W e = κ.π (u e) ∨ W e = κ.π (gau h v e)) : W ∈ clean κ.toCover c := by
  classical
  let w : Site l × Axis → SU := fun e => if W e = κ.π (u e) then u e else gau h v e
  refine hcl l hl W w (fun e => ?_) c fun p hp => ?_
  · simp only [w]; split_ifs with h1
    · exact h1.symm
    · exact ((hW e).resolve_left h1).symm
  · obtain ⟨z, hz⟩ := hv p
    refine ⟨z, ?_⟩
    have h1 : dist (quat (coverPlaq w p)) (quat (coverPlaq (gau h v) p)) ≤ 4 * ε := dist_plaq (fun e e1 e2 e3 e4 => by
      simp only [w]; split_ifs
      · exact hc p hp e e1 e2 e3 e4
      · rw [dist_self]; exact hε0) hl
    have h2 := dist_triangle (quat (coverPlaq w p)) (quat (coverPlaq (gau h v) p)) (quat (sg z))
    rw [plaq_gau, dist_conj_sg] at h2
    rw [plaq_gau] at h1
    linarith

end Mix

/-! ## Links of a good wall -/

/-- The links of the faces of a cube in a wall lie in the wall. -/
theorem wall_link {l : ℕ+} {M : ℕ} (G : Grid l M) (hM : 0 < M) {x : Site l} {k : Axis} (hk : G.cut (x k))
    {p : Site l × Directions} (hp : p ∈ faces (x, k)) {e : Site l × Axis} (h1 : e.1 ∈ corners p)
    (h2 : e.2 = p.2.val.1 ∨ e.2 = p.2.val.2) (h3 : e.1 = p.1 + Pi.single p.2.val.1 1 → e.2 = p.2.val.2)
    (h4 : e.1 = p.1 + Pi.single p.2.val.2 1 → e.2 = p.2.val.1) :
    ∃ i ∈ Box (co3 k) (G.sides (G.cor x)), e.2 ∈ co3 k ∧ i e.2 < G.sides (G.cor x) e.2 ∧ e.1 = pt (G.cor x) i := by
  have hx := G.pt_co x
  have hlt : ∀ a, G.co x a < G.sides (G.cor x) a := G.co_lt x
  have h0 : G.co x k = 0 := by
    by_contra h; exact G.free_of_cut hM hk (by simpa [Grid.free] using h)
  have hbox : G.co x ∈ Box (co3 k) (G.sides (G.cor x)) := fun a =>
    ⟨(hlt a).le, fun h => by rw [show a = k by simpa [co3] using h]; exact h0⟩
  have mem : ∀ {a}, a ≠ k → a ∈ co3 k := fun h => by simpa [co3] using h
  obtain ⟨pa, pb, hp1⟩ := hp
  have pa : p.2.val.1 ≠ k := pa
  have pb : p.2.val.2 ≠ k := pb
  -- the base of the face
  obtain ⟨i, hi, hip, hia, hib⟩ : ∃ i ∈ Box (co3 k) (G.sides (G.cor x)), p.1 = pt (G.cor x) i ∧
      i p.2.val.1 < G.sides (G.cor x) p.2.val.1 ∧ i p.2.val.2 < G.sides (G.cor x) p.2.val.2 := by
    rcases hp1 with h | ⟨j, j1, j2, j3, h⟩
    · exact ⟨G.co x, hbox, by rw [h, hx], hlt _, hlt _⟩
    · refine ⟨up (G.co x) j, box_up hbox (mem j1) (hlt j), by rw [pt_up, hx, h], ?_, ?_⟩
      · rw [up, update_of_ne j2.symm]; exact hlt _
      · rw [up, update_of_ne j3.symm]; exact hlt _
  have hab := p.2.2.ne
  have e2 : e.2 ∈ co3 k := by rcases h2 with h | h <;> rw [h]; exacts [mem pa, mem pb]
  simp only [corners, mem_insert, mem_singleton] at h1
  rcases h1 with h | h | h
  · refine ⟨i, hi, e2, ?_, by rw [h, hip]⟩
    rcases h2 with h | h <;> rw [h]; exacts [hia, hib]
  · refine ⟨up i p.2.val.1, box_up hi (mem pa) hia, e2, ?_, by rw [h, pt_up, hip]⟩
    rw [h3 h, up, update_of_ne hab.symm]; exact hib
  · refine ⟨up i p.2.val.2, box_up hi (mem pb) hib, e2, ?_, by rw [h, pt_up, hip]⟩
    rw [h4 h, up, update_of_ne hab]; exact hia

/-! ## The path -/

/-- `sparse` with a constant `c` in place of `100`. -/
def sparseBy (c : ℕ) (κ : Cover g) (P D : ℕ+) (L : ℕ) : Set (Configuration g (P * D)) :=
  {U | ∀ (x : Site (P * D)) (A : Finset (Site (P * D) × Axis)),
    (∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L) → L < c * A.card → ∃ c ∈ A, U ∈ clean κ c}

theorem sparseBy_hundred (κ : Cover g) (P D : ℕ+) (L : ℕ) : sparseBy 100 κ P D L = sparse κ P D L := rfl

/-- The configuration of a reference. -/
def refConf (κ : DoubleCover g) (P D : ℕ+) (φ : Directions → ZMod 2) : Configuration g (P * D) := fun e => κ.π (vref P D φ e)

theorem short_empty {l : ℕ+} {n : ℕ} (hn : 0 < n) : Short n (∅ : Set (Cube l)) := fun c c' h a => by
  cases Relation.ReflTransGen.cases_head h with
  | inl h => rw [h, cdist_self]; exact hn
  | inr h => obtain ⟨_, h1, _⟩ := h; exact absurd h1.1 (Set.notMem_empty _)

/-- A pair of plaquettes with the same sign, both near a sign. -/
theorem nu_le {a b : SU} {δ r : ℝ} (hr : r < 1) (ha : 1 - δ / 2 < |(quat a).re|) {z : ZMod 2}
    (hb : dist (quat b) (quat (sg z)) ≤ r)
    (hs : (if (quat a).re < 0 then 1 else 0 : ZMod 2) = if (quat b).re < 0 then 1 else 0) : nu (a, b) ≤ √δ + r := by
  obtain ⟨-, h1⟩ := sign_of_near hr hb
  rw [h1] at hs
  have hd := dist_one_sq a
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this z with rfl | rfl
  · have h2 : 0 ≤ (quat a).re := by
      by_contra h; rw [if_pos (not_le.1 h)] at hs; exact one_ne_zero hs
    rw [abs_of_nonneg h2] at ha
    refine (min_le_left _ _).trans (add_le_add ?_ ?_)
    · rw [← dist_eq_norm]; exact Real.le_sqrt_of_sq_le (by rw [hd]; linarith)
    · rw [quat_sg, if_pos rfl, dist_eq_norm] at hb; exact hb
  · have h2 : (quat a).re < 0 := by
      by_contra h; rw [if_neg h] at hs; exact zero_ne_one hs
    rw [abs_of_neg h2] at ha
    refine (min_le_right _ _).trans (add_le_add ?_ ?_)
    · have h3 : ‖quat a + 1‖ ^ 2 = 2 + 2 * (quat a).re := by
        have hn := norm_quat a
        have hq : (quat a).re ^ 2 + (quat a).imI ^ 2 + (quat a).imJ ^ 2 + (quat a).imK ^ 2 = 1 := by
          rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hn, one_mul]
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp; linarith
      exact Real.le_sqrt_of_sq_le (by rw [h3]; linarith)
    · rw [quat_sg, if_neg one_ne_zero, dist_eq_norm, sub_neg_eq_add] at hb; exact hb

set_option maxHeartbeats 1000000 in
/-- **Every core configuration is joined to the reference of its flux.** -/
theorem reach (κ : DoubleCover g) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c R L₀ D₀ : ℕ, 0 < c ∧ ∀ P D : ℕ+, 4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) →
    ∀ L : ℕ, L₀ ≤ L → L ≤ D → ∀ U ∈ sparseBy c (κ.coverAt δ) P D L, ∃ φ : Directions → ZMod 2,
      Linked (linkCell P D) (lineRule κ.toCover P D (D / 2)).good ((R + 1) * Fintype.card (Site P)) U (refConf κ P D φ) := by
  classical
  obtain ⟨ε₀, hε₀, hcl⟩ := clean_of_near κ
  obtain ⟨M, hM, η, hη, hsec⟩ := exists_section (show 0 < ε₀ / 16 by positivity)
  obtain ⟨m, hroot⟩ := exists_root (show 0 < ε₀ / 16 by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (η ^ 2 / 4) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδη : √δ ≤ η / 2 := by
    rw [Real.sqrt_le_left (by positivity)]; rw [hδ]; exact (min_le_right _ _).trans (by ring_nf; exact le_rfl)
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / min (min (ε₀ / 4) (η / 2)) (1 / 2))
  refine ⟨δ, hδ0, hδ1, 8 * (6 * M + 1) + 24, m, 4 * (6 * M + 1) + 8, N + 24 + 8 * M, by omega, fun P D hP hD L hL hLD U hU => ?_⟩
  have hDr : Real.pi / ((D : ℕ) : ℝ) < min (min (ε₀ / 4) (η / 2)) (1 / 2) := by
    have h1 : (N : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ (D : ℕ))
    have h2 : (0 : ℝ) < min (min (ε₀ / 4) (η / 2)) (1 / 2) := by positivity
    have h3 : (0 : ℝ) < ((D : ℕ) : ℝ) := by exact_mod_cast D.pos
    rw [div_lt_iff₀ h2] at hN; rw [div_lt_iff₀ h3]; nlinarith
  obtain ⟨hDr1, hDr3⟩ := lt_min_iff.1 hDr
  obtain ⟨hDr1, hDr2⟩ := lt_min_iff.1 hDr1
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hbig : 4 * (D : ℕ) ≤ (P * D : ℕ+).val := by rw [hside]; exact Nat.mul_le_mul_right _ hP
  have hl2 : 2 ≤ (P * D : ℕ+).val := by omega
  -- the closed signs of `U`
  obtain ⟨B, hBdef⟩ : ∃ B, B = Bad (κ.coverAt δ) U := ⟨_, rfl⟩
  have hfew : Few (8 * (6 * M + 1) + 24) L B := fun x A hA hAB => by
    by_contra h
    obtain ⟨e, he, hcle⟩ := hU x A hA (not_le.1 h)
    have := hAB e he; rw [hBdef] at this; exact this hcle
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = lft κ U := ⟨_, rfl⟩
  have hu₀s : ∀ e, κ.π (u₀ e) = U e := hu₀ ▸ lft_spec κ U
  have hclean : ∀ x k, (x, k) ∉ B → U ∈ clean (κ.coverAt δ) (x, k) := fun x k h => by
    rw [hBdef] at h; exact not_not.1 h
  have hBc : ∀ x k, (x, k) ∉ B → d (sgn u₀) x (co3 k) = 0 := fun x k h =>
    (sgn_clean κ (hδ1.trans one_le_two) (hclean x k h) hu₀s).2
  have hdiam : ∀ K ∈ parts B, diam K ≤ L / 8 := fun K hK => diam_le_of_few (by omega) hfew hK
  obtain ⟨F, hF⟩ : ∃ F, F = Fl B (sgn u₀) := ⟨_, rfl⟩
  have hFd : d F = 0 := hF ▸ d_Fl (sgn_deg _) hBc fun K hK => by have := hdiam K hK; omega
  have hF2 : Deg 2 F := hF ▸ Fl_deg B (sgn_deg _)
  -- the reference of the same flux
  let φ : Directions → ZMod 2 := fun p => period (n := (P * D : ℕ+).val) F {p.val.1, p.val.2}
  obtain ⟨v, hv⟩ : ∃ v, v = vref P D φ := ⟨_, rfl⟩
  have hvs : ∀ p, ∃ z, dist (quat (coverPlaq v p)) (quat (sg z)) ≤ Real.pi / ((D : ℕ) : ℝ) := fun p =>
    ⟨_, hv ▸ ref_small hP φ p.1 p.2⟩
  have hvcl : ∀ c, (fun e => κ.π (v e)) ∈ clean κ.toCover c := fun c => hcl _ hl2 _ v (fun _ => rfl) c fun p _ => by
    obtain ⟨z, hz⟩ := hvs p; exact ⟨z, by linarith⟩
  have hvd : d (sgn v) = 0 := by
    funext x A
    by_contra hn
    obtain ⟨k, rfl⟩ := deg_three (d_deg (sgn_deg v)) hn
    exact hn (sgn_clean κ le_rfl (clean_two κ (hvcl (x, k))) fun _ => rfl).2
  obtain ⟨τ, -, hτ⟩ := torus_exact (hF2.add (sgn_deg v)) (by rw [d_add, hFd, hvd, add_zero]) fun S => by
    rw [period_add]
    by_cases hS : ∃ p : Directions, S = {p.val.1, p.val.2}
    · obtain ⟨p, rfl⟩ := hS
      rw [hv, ref_period hP (by omega) φ p]; exact two _
    · have hz : ∀ {ω : Cl (P * D)}, Deg 2 ω → period (n := (P * D : ℕ+).val) ω S = 0 := fun h =>
        sum_eq_zero fun x _ => by by_contra hn; exact hS (deg_two h hn)
      rw [hz hF2, hz (sgn_deg v), add_zero]
  obtain ⟨u, hu⟩ : ∃ u, u = tw τ u₀ := ⟨_, rfl⟩
  have hus : ∀ e, κ.π (u e) = U e := fun e => by
    rw [hu, tw, map_mul, pi_eq_one κ (by rw [quat_sg]; split_ifs <;> simp), one_mul, hu₀s]
  let w : Site (P * D) × Axis → W := fun e => (u e, v e)
  have hwp : ∀ p, coverPlaq w p = (coverPlaq u p, coverPlaq v p) := fun p => rfl
  have hp : ∀ p : Site (P * D) × Directions, ¬ nu (coverPlaq w p) ≤ η →
      ∃ K ∈ parts B, ∀ a, cdist (p.1 a) (ctr K a) ≤ diam K + 1 := by
    intro p hn
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Axis, p.2.val.1 ≠ k ∧ p.2.val.2 ≠ k := by
      have : ∀ q : Directions, ∃ k : Axis, q.val.1 ≠ k ∧ q.val.2 ≠ k := by decide
      exact this p.2
    by_cases hb : (p.1, k) ∈ B
    · refine ⟨part' B (p.1, k), mem_parts.2 ⟨_, hb, rfl⟩, fun a => ?_⟩
      have hne : (part' B (p.1, k)).Nonempty := ⟨_, mem_part'.2 .refl⟩
      have hctr : ctr (part' B (p.1, k)) = hne.choose.1 := dif_pos hne
      rw [hctr]
      exact (le_diam (mem_part'.2 .refl) hne.choose_spec a).trans (Nat.le_succ _)
    · by_contra hno
      push Not at hno
      refine hn ?_
      have hpf : p ∈ faces (p.1, k) := ⟨hk1, hk2, Or.inl rfl⟩
      have h1 := (sgn_clean κ (hδ1.trans one_le_two) (hclean _ _ hb) hu₀s).1 p hpf
      have h2 : (quat (coverPlaq u₀ p)).re ≠ 0 := fun h => by rw [h, abs_zero] at h1; linarith
      have h3 : F p.1 {p.2.val.1, p.2.val.2} = sgn u₀ p.1 {p.2.val.1, p.2.val.2} := by
        rw [hF, Fl, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
        rw [sum_eq_zero fun K hK => ?_, add_zero]
        by_contra hq
        obtain ⟨a, ha⟩ := hno K hK
        exact absurd (Q_around K _ _ _ hq a) (not_le.2 ha)
      have h4 : sgn u p.1 {p.2.val.1, p.2.val.2} = sgn v p.1 {p.2.val.1, p.2.val.2} := by
        rw [hu, sgn_tw τ u₀ p.1 p.2 h2, hτ, Pi.add_apply, Pi.add_apply, h3, ← add_assoc, two, zero_add]
      rw [sgn_pair, sgn_pair] at h4
      have h5 : 1 - δ / 2 < |(quat (coverPlaq u p)).re| := by
        rw [hu, plaq_tw, quat_mul, quat_sg]
        split_ifs
        · rw [one_mul]; exact h1
        · rw [neg_one_mul, Quaternion.re_neg, abs_neg]; exact h1
      obtain ⟨z, hz⟩ := hvs p
      rw [hwp]
      exact (nu_le (by linarith) h5 hz h4).trans (by linarith)
  -- the gauge on the walls
  let G := stdGrid (P * D) M hM (by omega)
  obtain ⟨h, hh⟩ := hsec (P * D) G w
  have hshort : Short ((D : ℕ) / 2) {e | ¬ GoodWall G w η e} :=
    short_walls G hM hL le_rfl (Nat.div_le_div_right hLD) (by omega) hfew hp
  -- first round
  have hlinkU : Linked (linkCell P D) (lineRule κ.toCover P D (D / 2)).good (Fintype.card (Site P)) U
      (fun e => κ.π (gau h v e)) := by
    refine linked_of_mix_clean hshort fun W hW c hc => ?_
    obtain ⟨hcut, hgood⟩ := not_not.1 hc
    refine mix_clean κ hcl hl2 (u := u) (v := v) (h := h) (ε := ε₀ / 16) (r := Real.pi / ((D : ℕ) : ℝ)) (by linarith)
      (by positivity) hvs (fun p hp e e1 e2 e3 e4 => ?_) (fun e => by rw [hus]; exact hW e)
    obtain ⟨i, hi, ha, hlt, hei⟩ := wall_link G hM hcut hp e1 e2 e3 e4
    have h5 := hh (G.cor c.1) (co3 c.2) (G.cut_cor c.1) (by simp [co3, card_compl]) hgood i hi e.2 ha hlt
    rw [pt_up, ← hei] at h5
    rw [← dist_mul_right' (v e * (h (e.1 + Pi.single e.2 1))⁻¹)] at h5
    have h6 : act (w (e.1, e.2)) (h (e.1 + Pi.single e.2 1)) * (v e * (h (e.1 + Pi.single e.2 1))⁻¹) = u e := by
      simp only [act, w]; group
    rw [h6, ← mul_assoc] at h5
    rw [dist_comm]; exact h5
  -- the other rounds: remove the gauge
  choose r hr1 hr2 using fun x => hroot (h x)
  have hstep : ∀ j : ℕ, Linked (linkCell P D) (lineRule κ.toCover P D (D / 2)).good (Fintype.card (Site P))
      (fun e => κ.π (gau (fun x => r x ^ (j + 1)) v e)) (fun e => κ.π (gau (fun x => r x ^ j) v e)) := fun j => by
    refine linked_of_mix_clean (short_empty (by omega : 0 < (D : ℕ) / 2)) fun W hW c _ => ?_
    refine mix_clean κ hcl hl2 (u := gau (fun x => r x ^ (j + 1)) v) (v := v) (h := fun x => r x ^ j) (ε := ε₀ / 8)
      (r := Real.pi / ((D : ℕ) : ℝ)) (by linarith) (by positivity) hvs (fun p hp e _ _ _ _ => ?_) hW
    have hs : ∀ x, dist (quat (r x ^ (j + 1))) (quat (r x ^ j)) ≤ ε₀ / 16 := fun x => by
      have := dist_mul_left' (r x ^ j) (r x) 1
      rw [mul_one, ← pow_succ, quat_one] at this
      rw [this]; exact hr2 x
    refine (dist_mul_le _ _ _ _).trans ?_
    rw [dist_inv', dist_mul_right']
    have h1 := hs e.1
    have h2 := hs (e.1 + Pi.single e.2 1)
    linarith
  have hdown : ∀ j : ℕ, Linked (linkCell P D) (lineRule κ.toCover P D (D / 2)).good ((j + 1) * Fintype.card (Site P)) U
      (fun e => κ.π (gau (fun x => r x ^ (m - j)) v e)) := fun j => by
    induction j with
    | zero =>
      have : (fun x => r x ^ (m - 0)) = h := funext fun x => hr1 x
      rw [this, zero_add, one_mul]; exact hlinkU
    | succ j ih =>
      rw [Nat.succ_mul]
      rcases Nat.lt_or_ge j m with hj | hj
      · have h1 := hstep (m - (j + 1))
        rw [show m - (j + 1) + 1 = m - j by omega] at h1
        exact Linked.trans ih h1
      · rw [show m - (j + 1) = m - j by omega]
        exact Linked.mono (Nat.le_add_right _ _) ih
  refine ⟨φ, ?_⟩
  have h1 := hdown m
  have h2 : (fun e => κ.π (gau (fun x => r x ^ (m - m)) v e)) = refConf κ P D φ := by
    funext e; simp [gau, refConf, hv]
  rwa [h2] at h1

/-! ## `RuleReached` -/

/-- The flux of a reference configuration. -/
theorem flux_ref (κ : DoubleCover g) {ε₀ : ℝ} (hcl : ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → SU), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (quat (coverPlaq u p)) (quat (sg z)) < ε₀) →
      U ∈ clean κ.toCover c) {P D : ℕ+} (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (hε : Real.pi / ((D : ℕ) : ℝ) < ε₀)
    (φ : Directions → ZMod 2) (p : Directions) : flux κ (refConf κ P D φ) {p.val.1, p.val.2} = φ p := by
  classical
  have hl2 : 2 ≤ (P * D : ℕ+).val := by rw [side_eq]; nlinarith
  have hB : Bad κ.toCover (refConf κ P D φ) = ∅ := by
    ext c
    simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hcl _ hl2 _ (vref P D φ) (fun _ => rfl) c fun p _ => ⟨_, (ref_small hP φ p.1 p.2).trans_lt hε⟩
  have hpt : parts (∅ : Set (Cube (P * D))) = ∅ := by
    ext K; simp [mem_parts]
  obtain ⟨τ, hτ⟩ := exists_tw κ (u := vref P D φ) (u' := lft κ (refConf κ P D φ)) fun e => (lft_spec κ (refConf κ P D φ) e).symm
  have h4 : Real.pi / ((D : ℕ) : ℝ) < 1 := by
    have h4 : (4 : ℝ) ≤ ((D : ℕ) : ℝ) := by exact_mod_cast hD
    rw [div_lt_one (by linarith)]; linarith [Real.pi_lt_d2]
  have h1 : period (n := (P * D : ℕ+).val) (sgn (tw τ (vref P D φ))) {p.val.1, p.val.2} =
      period (n := (P * D : ℕ+).val) (sgn (vref P D φ) + d τ) {p.val.1, p.val.2} := sum_congr rfl fun x _ =>
    sgn_tw τ _ x p (sign_of_near h4 (ref_small hP φ x p)).1
  rw [flux, hB, Fl, hpt, sum_empty, add_zero, hτ, h1, period_add, period_d, add_zero, ref_period hP hD]

theorem log_sq_le {D : ℕ} (hD : 16 ≤ D) : Nat.log 2 D ^ 2 ≤ D := by
  have h : ∀ k : ℕ, 4 ≤ k → k ^ 2 ≤ 2 ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ 2 k]; nlinarith
  have h1 : 4 ≤ Nat.log 2 D := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
  exact (h _ h1).trans (Nat.pow_log_le_self 2 (by omega))

/-- `fluxCore` with a constant `c` in place of `100`. -/
def fluxCoreBy (c : ℕ) (C : WilsonFamily g) (κ : Cover g) (N p : ℕ) : Set (Configuration g (side C N p)) :=
  sparseBy c κ (C.period p) (C.denominator N) (Nat.log 2 (C.denominator N) ^ 2)

theorem fluxCoreBy_hundred (C : WilsonFamily g) (κ : Cover g) : fluxCoreBy 100 C κ = fluxCore C κ := rfl

/-- **`RuleReached` for every group with a double cover by `SU(2)`**: 64 references, `K P ^ K` changes. The constant
`c` replaces `100` in the core; it depends on nothing but the group and its cover. -/
theorem ruleReached (κ : DoubleCover g) : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily g,
    RuleReached C (fluxRule C κ.toCover) (fluxCoreBy c C (κ.coverAt δ)) := by
  classical
  obtain ⟨δ, hδ0, -, c, R, L₀, D₀, hc, hreach⟩ := reach κ
  obtain ⟨ε₀, hε₀, hcl⟩ := clean_of_near κ
  refine ⟨δ, c, hδ0, hc, fun C => ?_⟩
  let E := Fintype.equivFin (Directions → ZMod 2)
  refine ⟨Fintype.card (Directions → ZMod 2), R + 5, ?_⟩
  have hDn : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  have hDr : Tendsto (fun N => Real.pi / ((C.denominator N : ℕ) : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hDn)
  filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p hp
  have hP : 4 ≤ (C.period p : ℕ) := hp
  filter_upwards [hDn.eventually_ge_atTop (D₀ + 24 + 2 ^ L₀), hDr.eventually_lt_const hε₀] with N hN hNε
  have hD : D₀ + 24 + 2 ^ L₀ ≤ (C.denominator N : ℕ) := hN
  have h2L : 0 < 2 ^ L₀ := by positivity
  have hL : L₀ ≤ Nat.log 2 (C.denominator N) ^ 2 := by
    have h1 : L₀ ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  refine ⟨fun i => refConf κ (C.period p) (C.denominator N) (E.symm i), fun i j e he => ?_, fun i j hij => ?_, fun U hU => ?_⟩
  · show κ.π (vref _ _ _ e) = κ.π (vref _ _ _ e)
    rw [ref_agree hP _ e he, ref_agree hP _ e he]
  · refine E.symm.injective (funext fun q => ?_)
    have h1 := congrArg (Quot.lift (fun U : Configuration g (C.period p * C.denominator N) => flux κ U {q.val.1, q.val.2})
      fun U V h => flux_step κ (by omega) h _) hij
    have h2 : flux κ (refConf κ (C.period p) (C.denominator N) (E.symm i)) {q.val.1, q.val.2} =
      flux κ (refConf κ (C.period p) (C.denominator N) (E.symm j)) {q.val.1, q.val.2} := h1
    rwa [flux_ref κ hcl hP (by omega) hNε, flux_ref κ hcl hP (by omega) hNε] at h2
  · obtain ⟨φ, hφ⟩ := hreach (C.period p) (C.denominator N) hP (by omega) _ hL (log_sq_le (by omega)) U hU
    refine ⟨E φ, ?_⟩
    show Linked _ _ _ U (refConf κ _ _ (E.symm (E φ)))
    rw [Equiv.symm_apply_apply]
    haveI : Nonempty (Site (C.period p)) := ⟨0⟩
    refine Linked.mono ?_ hφ
    have hcard : Fintype.card (Site (C.period p)) = (C.period p : ℕ) ^ 4 := by
      have := card_site (C.period p); exact_mod_cast this
    rw [hcard]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **`RuleReached` for `SO(3)`.** -/
theorem SO3_ruleReached : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily SO3.group,
    RuleReached C (fluxRule C SO3.cover.toCover) (fluxCoreBy c C (SO3.cover.coverAt δ)) := ruleReached SO3.cover

end YangMills.FluxReach

#print axioms YangMills.FluxReach.flux_step
#print axioms YangMills.FluxReach.reach
#print axioms YangMills.FluxReach.SO3_ruleReached
