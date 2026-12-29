import LocalityDet
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Deck.Nibs
import YM.SectorNext.VACUUM_NORMALIZATION.Stripped

/-! # The published fluctuation determinant is local, uniformly in the period

For the literal matrix `Coat.plate` of the published step (commit `c1bb5a55`, Apache-2.0) on a torus and on
a cover of it. The source proves that its entries agree at distances below the period
(`Deck/Rove.lean`, `Stellar.plank`), that it has range `radiusB / 2` (`Stellar.radiant`), and that its
spectrum lies in `[o.gap, o.ample]` (`laws.data.localP`), with constants that do not know the period. So
`log det plate` per site differs by an exponentially small amount (`det_local`). -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix
open YM.Push YM.Push.AbsoluteSums YM.Precision YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Census YM.Progress.StationaryScenes YM.Progress.StationaryScenes.Green
open YM.Further.PhysicalPeriodLimitF933.Shingle YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

section Powers
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {c C : Side} {h : c.val ∣ C.val} {p : J → I}
  {root : J → Site C} {u : I → Site c} {A' : Matrix J J ℝ} {A : Matrix I I ℝ} {b : ℕ}

/-- A power of a matrix of range `b` has range `n b`. -/
theorem pow_range {K : Type*} [Fintype K] [DecidableEq K] {n : Side} {a : K → Site n} {Z : Matrix K K ℝ}
    (hZ : ∀ i j, b < separation (a i) (a j) → Z i j = 0) (n : ℕ) :
    ∀ i j, n * b < separation (a i) (a j) → (Z ^ n) i j = 0 := by
  induction n with
  | zero =>
    intro i j hij
    rw [pow_zero, one_apply_ne]
    rintro rfl
    rw [separation_self] at hij; omega
  | succ n ih =>
    intro i j hij
    rw [pow_succ, mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : n * b < separation (a i) (a k)
    · rw [ih i k hk, zero_mul]
    · have h1 := separation_triangle (a i) (a k) (a j)
      have h2 : (n + 1) * b = n * b + b := by ring
      rw [hZ k j (by omega), mul_zero]

/-- Below the period the powers on the cover are the powers on the base. -/
theorem pow_lift (H : Nest h p root u) (h' : ∀ i j, b < separation (root i) (root j) → A' i j = 0)
    (h0 : ∀ i j, b < separation (u i) (u j) → A i j = 0) {D N : ℕ}
    (he : ∀ i j, separation (root i) (root j) ≤ D → A' i j = A (p i) (p j))
    (hD : 2 * N * b ≤ D) (hc : 2 * (N * b) < c.val) :
    ∀ n ≤ N, ∀ i j, separation (root i) (root j) ≤ n * b → (A' ^ n) i j = (A ^ n) (p i) (p j) := by
  intro n
  induction n with
  | zero =>
    intro _ i j hij
    by_cases hd : i = j
    · subst hd; simp
    · rw [pow_zero, pow_zero, one_apply_ne hd, one_apply_ne fun hp =>
        hd (H.point hc (root i) i j (by rw [separation_self]; omega) (by omega) hp)]
  | succ n ih =>
    intro hn i j hij
    have h1 : n * b + b ≤ N * b := by
      calc n * b + b = (n + 1) * b := by ring
        _ ≤ N * b := Nat.mul_le_mul_right b hn
    have h2 : (n + 1) * b = n * b + b := by ring
    have h3 : 2 * N * b = 2 * (N * b) := by ring
    rw [pow_succ, pow_succ, mul_apply, mul_apply]
    refine H.all (n * b) (root i) (by omega) _ _ (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
    · rw [pow_range h' n i k (not_le.1 hk), zero_mul]
    · rw [H.footing] at hk
      rw [pow_range h0 n _ k (not_le.1 hk), zero_mul]
    · rw [ih (by omega) i k hk, he k j ?_]
      refine (separation_triangle _ (root i) _).trans ?_
      rw [separation_comm (root k)]; omega

/-- So the traces per site agree. -/
theorem trace_lift (H : Nest h p root u) (h' : ∀ i j, b < separation (root i) (root j) → A' i j = 0)
    (h0 : ∀ i j, b < separation (u i) (u j) → A i j = 0) {D N m : ℕ}
    (he : ∀ i j, separation (root i) (root j) ≤ D → A' i j = A (p i) (p j))
    (hD : 2 * N * b ≤ D) (hc : 2 * (N * b) < c.val) (hf : Fold p m) (n : ℕ) (hn : n ≤ N) :
    (A' ^ n).trace = m * (A ^ n).trace := by
  have h1 : ∀ i, (A' ^ n) i i = (A ^ n) (p i) (p i) := fun i =>
    pow_lift H h' h0 he hD hc n hn i i (by rw [separation_self]; exact Nat.zero_le _)
  have h2 := multiplied p hf fun k => (A ^ n) k k
  rw [nsmul_eq_mul] at h2
  exact (sum_congr rfl fun i _ => h1 i).trans h2

end Powers

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}
variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E} {X' : Coat T' E'}

/-- The matrix has range `radiusB`. -/
theorem plate_range {c f : Side} {S : StepData c f} {T : Tube G S} {E : Forest S.ratio} (X : Coat T E)
    (hr : ∀ i j, X.form i j ≠ 0 → separation (aim S i) (along S j) ≤ radiusB p / 4) (i j)
    (hij : radiusB p < separation (along S i) (along S j)) : X.plate i j = 0 := by
  unfold Coat.plate
  rw [Matrix.add_apply, Matrix.mul_apply]
  have h1 : X.sleepy i j = 0 := by
    unfold Coat.sleepy
    refine diagonal_apply_ne _ ?_
    rintro rfl
    rw [separation_self] at hij; omega
  rw [h1, add_zero]
  refine sum_eq_zero fun k _ => ?_
  rw [transpose_apply]
  by_contra hne
  have h2 := hr k i (left_ne_zero_of_mul hne)
  have h3 := hr k j (right_ne_zero_of_mul hne)
  have h4 := separation_triangle (along S i) (aim S k) (along S j)
  rw [separation_comm (along S i) (aim S k)] at h4
  omega

/-- Components per site. -/
def bonds (P : Patch) (G : Gauge) : ℝ := (P.L.val : ℝ) ^ 4 * 4 * Fintype.card G.ColorIndex

theorem card_tubular (h : f.val = c.val * P.L.val) :
    (Fintype.card (Tubular f G) : ℝ) = bonds P G * Fintype.card (Site c) := by
  unfold bonds Coat.Tubular
  simp only [Fintype.card_prod, Nat.cast_mul, site_card, h, Nat.cast_pow, Fintype.card_fin, Axis]
  push_cast; ring

/-- **The logarithm of the published determinant per site is local.** -/
theorem det_local (A : Stellar hC he K p X X') {W a K₀ K₁ : ℝ} {L₀ L₁ : Side}
    {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W} {R : RG.Rep G f}
    {R' : RG.Rep G F} (U : Cash W p a L₀ J o K₀ T R) (U' : Cash W p a L₁ J o K₁ T' R')
    (hm : X.manifest) (hm' : X'.manifest) (hK : X.width = o.K) {N : ℕ}
    (hN : 4 * (N + 1) * radiusB p < c.val) :
    |Real.log X.blank.plate.det / (Fintype.card (Site c) : ℝ) -
      Real.log X'.blank.plate.det / (Fintype.card (Site C) : ℝ)| ≤
      2 * bonds P G * ((1 - o.gap / o.ample) ^ (N + 1) / (o.gap / o.ample)) := by
  have a1 : Window.Allow X.blank.plate _ _ o.eta o.gap o.ample :=
    (U.laws.data.localP E X A.equal hK hm).empty.scale
  have a2 : Window.Allow X'.blank.plate _ _ o.eta o.gap o.ample :=
    (U'.laws.data.localP E' X' A.reached (A.wit.symm.trans hK) hm').empty.scale
  have row {ι : Type} [Fintype ι] {n : Side} {b : ι → Site n} {Z : Matrix ι ι ℝ} {η x : ℝ}
      (hη : 0 < η) (hr : Rows b b Z η x) (i : ι) : ∑ j, |Z i j| ≤ x := by
    refine (sum_le_sum fun j _ => ?_).trans (hr i)
    exact le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg hη.le (Nat.cast_nonneg _)))
  have r := A.white.radiant
  have hc0 : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  have hC0 : (0 : ℝ) < Fintype.card (Site C) := by exact_mod_cast Fintype.card_pos
  have hcC : (Fintype.card (Site C) : ℝ) = (M : ℝ) ^ 4 * Fintype.card (Site c) := by
    simp only [site_card, hC, Nat.cast_pow, Nat.cast_mul]; ring
  have hM : (0 : ℝ) < (M : ℝ) ^ 4 := pos_of_mul_pos_left (hcC ▸ hC0) hc0.le
  have e1 : (N + 1) * radiusB p = N * radiusB p + radiusB p := by ring
  have e2 : 4 * (N + 1) * radiusB p = 4 * ((N + 1) * radiusB p) := by ring
  have e3 : 2 * N * radiusB p = 2 * (N * radiusB p) := by ring
  have hf : Fold (seed (G := G) (Lace.project (h := h) (H := H) hC he)) (M ^ 4) :=
    Lace.Fitted.volume (Lace.Fitted.volume (Lace.project (h := h) (H := H) hC he).high.fold)
  refine logDet_local a1.symmetry a2.symmetry a1.down hc0 hC0
    (eigenvalues_bounds _ a1.ground (row a1.eta a1.price))
    (eigenvalues_bounds _ a2.ground (row a2.eta a2.price)) (card_tubular h) (card_tubular H)
    (N := N) fun n hn => ?_
  have t := trace_lift (tempnest (G := G) (h := h) (H := H) (Q := Q) hC he)
    (plate_range X'.blank r.old) (plate_range X.blank r.new) (D := 2 * N * radiusB p + radiusB p)
    (fun i j hij => A.white.plank _ (by omega) (by omega) i j hij) (by omega) (by omega) hf n hn
  push_cast at t
  rw [hcC]
  exact ((congrArg (· / ((M : ℝ) ^ 4 * Fintype.card (Site c))) t).trans
    (mul_div_mul_left _ _ hM.ne')).symm

end YangMills.Locality.Source
