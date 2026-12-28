import YangMills.TrackSF.Step
import YangMillsMassGap.R5_Wilson
import YangMillsMassGap.E8_Machine

/-!
# Excerpts: the decimated weight, `OneStep`, and the proof of `SharpFlow`

Declarations copied unchanged from `YangMills/{TrackF/Comparison,TrackF/Positivity,TrackME/Orbit,TrackSF/Flow}.lean` of the
lattice project; see `README.md` here. One change: `YangMills/Target.lean` is not imported, since its names
are also declared in `MassGap/AssemblySU2.lean`, so `defectW_wilson` and `defect_le_of_oneStep` are stated
with the value of `defect G β L`, which is `E8.seed0 (R5.FwG G β) L`.

`OneStep` is **open**. `SharpFlow` is proved here (`sharpFlow`).
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open Filter Topology

noncomputable section

namespace YangMills.TrackF

variable {d : ℕ}

/-- The twist: `z` on the sheet, `1` elsewhere. -/
def twist {G : UGroup d} (z : G.carrier) {N : Fin 4 → ℕ} (p : Plaquette (QTorus N)) : G.carrier :=
  if p.dir1 = 0 ∧ p.dir2 = 1 ∧ p.site 0 = 0 ∧ p.site 1 = 0 then z else 1

/-- Partition function with plaquette weight `f` and twist `z` (`1` if a side vanishes). -/
def ZW (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    ∫ U, ∏ p : Plaquette (QTorus N), f (twist z p * plaquetteHolonomy U p)
      ∂(haarConfigG G (Site := QTorus N))
  else 1

/-- The defect for a general plaquette weight. -/
def defectW (G : UGroup d) (f : G.carrier → ℝ) (L : ℕ) : ℝ :=
  E8.seed0 (fun a b c e => Real.log (ZW G f 1 ![a, b, c, e])) L

theorem ZW_wilson (G : UGroup d) (β : ℝ) (N : Fin 4 → ℕ) :
    ZW G (wilsonW G β) 1 N = ZqG G β N := by
  unfold ZW ZqG
  split_ifs with h
  · unfold partitionG
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [twist, ite_self, one_mul, wilsonW, boltz, wilsonAction]
    rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    rfl
  · rfl

/-- The general defect at the Wilson weight is `defect G β L`. -/
theorem defectW_wilson (G : UGroup d) (β : ℝ) (L : ℕ) :
    defectW G (wilsonW G β) L = E8.seed0 (R5.FwG G β) L := by
  unfold defectW R5.FwG
  simp only [ZW_wilson]

/-- Number of plaquettes. -/
def nP (N : Fin 4 → ℕ) : ℝ := 6 * ∏ μ, (N μ : ℝ)

theorem nP_nonneg (N : Fin 4 → ℕ) : 0 ≤ nP N := by unfold nP; positivity

/-- A weight close to `1` has a partition function close to `1`, twisted or not. -/
theorem ZW_bounds {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    Real.exp (-(nP N * ε)) ≤ ZW G f z N ∧ ZW G f z N ≤ Real.exp (nP N * ε) := by
  unfold ZW
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    have hcard : (Fintype.card (Plaquette (QTorus N)) : ℝ) = nP N := by
      rw [card_plaquette, nP]; push_cast; simp [ZMod.card]
    have hc : Continuous fun U : GaugeConfig G (QTorus N) =>
        ∏ p : Plaquette (QTorus N), f (twist z p * plaquetteHolonomy U p) :=
      continuous_finsetProd _ fun p _ => hf.comp (continuous_const.mul (continuous_holonomy p))
    have hint := integrable_of_cont (haarConfigG G (Site := QTorus N)) hc
    have lo : ∀ x, Real.exp (-ε) ≤ f x := fun x => by
      rw [← Real.le_log_iff_exp_le (hf0 x)]; exact (abs_le.1 (h x)).1
    have hi : ∀ x, f x ≤ Real.exp ε := fun x => by
      rw [← Real.log_le_iff_le_exp (hf0 x)]; exact (abs_le.1 (h x)).2
    have e1 : Real.exp (-(nP N * ε)) = ∏ _p : Plaquette (QTorus N), Real.exp (-ε) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard]; ring_nf
    have e2 : Real.exp (nP N * ε) = ∏ _p : Plaquette (QTorus N), Real.exp ε := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, hcard]
    constructor
    · calc Real.exp (-(nP N * ε)) = ∫ _U, Real.exp (-(nP N * ε))
            ∂(haarConfigG G (Site := QTorus N)) := by simp
        _ ≤ _ := integral_mono (integrable_const _) hint fun U => by
          simp only [e1]
          exact Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun _ _ => lo _
    · calc _ ≤ ∫ _U, Real.exp (nP N * ε) ∂(haarConfigG G (Site := QTorus N)) :=
          integral_mono hint (integrable_const _) fun U => by
            simp only [e2]
            exact Finset.prod_le_prod (fun _ _ => (hf0 _).le) fun _ _ => hi _
        _ = _ := by simp
  · have := mul_nonneg (nP_nonneg N) hε
    exact ⟨Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp this⟩

theorem abs_log_ZW_le {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (z : G.carrier) (N : Fin 4 → ℕ) :
    |Real.log (ZW G f z N)| ≤ nP N * ε := by
  obtain ⟨h1, h2⟩ := ZW_bounds hf hf0 hε h z N
  have hp := (Real.exp_pos _).trans_le h1
  exact abs_le.2 ⟨(Real.le_log_iff_exp_le hp).2 h1, (Real.log_le_iff_le_exp hp).2 h2⟩

/-- The decimated Wilson weight after `n` steps, in four dimensions. -/
def decW (G : UGroup d) (b : ℕ) (β : ℝ) (n : ℕ) : G.carrier → ℝ :=
  mkFlow (haarG G) b 4 (wilsonW G β) n

theorem decW_cont_pos (G : UGroup d) (b : ℕ) (β : ℝ) (n : ℕ) :
    Continuous (decW G b β n) ∧ ∀ x, 0 < decW G b β n x :=
  mkFlow_cont_pos _ (continuous_wilsonW G β) (wilsonW_pos G β) b 4 n

theorem isClass_wilson (β : ℝ) : IsClass (wilsonW UGroup.su2 β) := fun g u => by
  have e : ∀ v : S2, wilsonW UGroup.su2 β v = Real.exp (-(β * (1 - ht v))) := fun v => by
    simp [wilsonW, ht]
  rw [e, e, ht_conj]

end YangMills.TrackF

namespace YangMills.TrackME

open YangMills.TrackF

/-- **UNPROVED INPUT.** One decimation step dominates one doubling, on the SU(2) orbit. -/
def OneStep (δ : ℝ) (L₀ : ℕ) (A : ℝ) : Prop :=
  ∀ᶠ β in atTop, ∀ n m : ℕ, ((n + m + 1 : ℕ) : ℝ) ≤ A * β →
    defectW UGroup.su2 (decW UGroup.su2 2 β n) (2 ^ (m + 1) * L₀) ≤
      max (defectW UGroup.su2 (decW UGroup.su2 2 β (n + 1)) (2 ^ m * L₀)) δ

/-- Proved below, for `4 < A`. The flow is at strong coupling after `⌊A β⌋` steps. -/
def SharpFlow (A ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ β in atTop, defectW UGroup.su2 (decW UGroup.su2 2 β ⌊A * β⌋₊) L₀ ≤ ε

/-- Telescoping: `m` doublings against `m` decimation steps. -/
theorem telescope {W : ℕ → ℕ → ℝ} {δ : ℝ} {L₀ N : ℕ}
    (h : ∀ n m, n + m + 1 ≤ N → W n (2 ^ (m + 1) * L₀) ≤ max (W (n + 1) (2 ^ m * L₀)) δ) :
    ∀ m n, n + m = N → W n (2 ^ m * L₀) ≤ max (W N L₀) δ := by
  intro m
  induction m with
  | zero => rintro n rfl; simp
  | succ m ih =>
    intro n hn
    exact (h n m (by omega)).trans (max_le (ih (n + 1) (by omega)) (le_max_right _ _))

theorem defect_le_of_oneStep {δ ε A : ℝ} {L₀ : ℕ} (hA : 0 ≤ A) (h1 : OneStep δ L₀ A)
    (h2 : SharpFlow A ε L₀) :
    ∀ᶠ β in atTop, E8.seed0 (R5.FwG UGroup.su2 β) (2 ^ ⌊A * β⌋₊ * L₀) ≤ max ε δ := by
  filter_upwards [h1, h2, eventually_ge_atTop 0] with β a1 a2 hβ
  have h := telescope (W := fun n L => defectW UGroup.su2 (decW UGroup.su2 2 β n) L)
    (N := ⌊A * β⌋₊) (fun n m hnm => a1 n m
      ((Nat.cast_le.2 hnm).trans (Nat.floor_le (by positivity)))) ⌊A * β⌋₊ 0 (by omega)
  rw [← defectW_wilson]
  exact h.trans (max_le_max_right _ a2)

end YangMills.TrackME

namespace YangMills.TrackSF

open YangMills.TrackF YangMills.TrackBE YangMills.TrackME

/-! ## The scalar recursion -/

theorem h0_pos (b : ℕ) : 0 < h0 b := by unfold h0; positivity

theorem nxt_pos {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : 0 < nxt b κ := by
  have h1 := h0_pos b
  have h2 : c0 b < h0 b := (c0_lt_h0 b).resolve_right (by omega)
  have h3 : c0 b * (κ / (κ + h0 b)) < κ := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  unfold nxt; linarith

/-- The potential `κ + h0 log κ` drops by at least `c0` per step. -/
theorem pot_nxt {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) :
    nxt b κ + h0 b * Real.log (nxt b κ) ≤ κ + h0 b * Real.log κ - c0 b := by
  have hn := nxt_pos hb hκ
  have hh := h0_pos b
  have h1 : Real.log (nxt b κ) - Real.log κ ≤ nxt b κ / κ - 1 := by
    rw [← Real.log_div hn.ne' hκ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hn hκ)
  have h2 : h0 b * (nxt b κ / κ - 1) + (nxt b κ - κ) = -c0 b := by
    have : κ + h0 b ≠ 0 := by positivity
    unfold nxt; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h1 hh.le]

/-- The iterated bound. -/
def orb (b : ℕ) (κ : ℝ) : ℕ → ℝ
  | 0 => κ
  | n + 1 => nxt b (orb b κ n)

theorem orb_pos {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < orb b κ n := by
  induction n with
  | zero => exact hκ
  | succ n ih => exact nxt_pos hb ih

theorem pot_orb {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    orb b κ n + h0 b * Real.log (orb b κ n) ≤ κ + h0 b * Real.log κ - n * c0 b := by
  induction n with
  | zero => simp [orb]
  | succ n ih =>
    have := pot_nxt hb (orb_pos hb hκ n)
    simp only [orb]; push_cast; linarith

theorem orb_le {b : ℕ} (hb : 2 ≤ b) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) {n : ℕ}
    (hn : (β + h0 b * Real.log (β / δ)) / c0 b ≤ n) : orb b β n ≤ δ := by
  have h1 := pot_orb hb hβ n
  have h2 := orb_pos hb hβ n
  have hh := h0_pos b
  rw [div_le_iff₀ (c0_pos hb), Real.log_div hβ.ne' hδ.ne'] at hn
  rw [← Real.log_le_log_iff h2 hδ]
  have h3 : h0 b * Real.log (orb b β n) ≤ h0 b * Real.log δ := by linarith
  exact le_of_mul_le_mul_left h3 hh

/-! ## The flow -/

theorem flow_sharp {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 < κ) (C : Curv torusSU2 f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4)
    (n : ℕ) : Curv torusSU2 (mkFlow hS b d f n) (orb b κ n) := by
  induction n with
  | zero => exact C
  | succ n ih =>
    have h := mkFlow_cont_pos hS hf hf0 b d n
    exact mkStep_sharp h.1 h.2 (isClass_mkFlow cf b d n) (orb_pos hb hκ n).le ih hb (pow_dim_le hb hd)

/-- **The sharp linear flow of SU(2).** For `d ≤ 4`, `b ≥ 2`, `β > 0`: `|log f_n| ≤ ε` at every
`n ≥ 1` with `n ≥ (β + h0 b log (β π²/ε)) / c0 b`, where `c0 b = (1 - 1/b²)/3`. -/
theorem su2_sharp_steps {β : ℝ} (hβ : 0 < β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (β + h0 b * Real.log (β * Real.pi ^ 2 / ε)) / c0 b ≤ n) (u : S2) :
    |Real.log (mkFlow hS b d (wilsonW UGroup.su2 β) n u)| ≤ ε := by
  have hδ : 0 < ε / Real.pi ^ 2 := by positivity
  have hc := (flow_sharp (continuous_wilsonW _ β) (wilsonW_pos _ β) (isClass_wilson β) hβ
    (curv_wilson_su2 hβ.le) hb hd n).mono (orb_le hb hβ hδ (by rwa [div_div_eq_mul_div]))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d m
  have h' := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d (m + 1)
  refine abs_log_le_of_osc hS h'.1 h'.2 (integral_mkStep hS h.1 h.2 (by omega) _) (fun x y => ?_) u
  have := hc.osc hδ.le h'.1 h'.2 x y
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- At `b = 2`: strong coupling after `4 β + (28/3) log (β π²/ε)` steps. -/
theorem su2_sharp_steps_two {β : ℝ} (hβ : 0 < β) {d : ℕ} (hd : d ≤ 4) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : 4 * β + 28 / 3 * Real.log (β * Real.pi ^ 2 / ε) ≤ n) (u : S2) :
    |Real.log (mkFlow hS 2 d (wilsonW UGroup.su2 β) n u)| ≤ ε := by
  refine su2_sharp_steps hβ le_rfl hd hε hn1 ?_ u
  rw [c0_two, h0_two, div_le_iff₀ (by norm_num)]
  linarith

/-- A weight close to `1` has a small defect on a fixed box. -/
theorem defectW_le {d : ℕ} {G : UGroup d} {f : G.carrier → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 < f x) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε) (M : ℕ) :
    defectW G f M ≤ (2 * nP ![M, 2 * M, 2 * M, 2 * M] + nP ![2 * M, 2 * M, 2 * M, 2 * M]) * ε := by
  have h1 := abs_le.1 (abs_log_ZW_le hf hf0 hε h 1 ![M, 2 * M, 2 * M, 2 * M])
  have h2 := abs_le.1 (abs_log_ZW_le hf hf0 hε h 1 ![2 * M, 2 * M, 2 * M, 2 * M])
  unfold defectW E8.seed0
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- Any rate above `4` is eventually above the step count. -/
theorem eventually_steps {A C : ℝ} (hA : 4 < A) (hC : 0 < C) :
    ∀ᶠ β : ℝ in atTop, 4 * β + 28 / 3 * Real.log (β * C) ≤ (⌊A * β⌋₊ : ℝ) := by
  have hg : 0 < A - 4 := by linarith
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < 3 * (A - 4) / 56 by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * (28 / 3 * Real.log C + 1) / (A - 4))] with β h1 h2 h3
  have hβ : 0 < β := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.log_nonneg h2)] at h1
  rw [div_le_iff₀ hg] at h3
  have h4 := Nat.lt_floor_add_one (A * β)
  rw [Real.log_mul hβ.ne' hC.ne']
  nlinarith

/-- **`SharpFlow A ε L₀` for every `A > 4`**, every `ε > 0` and every box. -/
theorem sharpFlow {A ε : ℝ} (hA : 4 < A) (hε : 0 < ε) (L₀ : ℕ) : SharpFlow A ε L₀ := by
  set D := 2 * nP ![L₀, 2 * L₀, 2 * L₀, 2 * L₀] + nP ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀] with hD
  have hD0 : 0 ≤ D := by
    have := nP_nonneg ![L₀, 2 * L₀, 2 * L₀, 2 * L₀]
    have := nP_nonneg ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]
    positivity
  have he : 0 < ε / (D + 1) := by positivity
  filter_upwards [eventually_steps hA (show 0 < Real.pi ^ 2 / (ε / (D + 1)) by positivity),
    eventually_ge_atTop 1] with β h1 hβ
  have hc := decW_cont_pos UGroup.su2 2 β ⌊A * β⌋₊
  have hn1 : 1 ≤ ⌊A * β⌋₊ := Nat.one_le_floor_iff _ |>.2 (by nlinarith)
  refine (defectW_le hc.1 hc.2 he.le (fun u => su2_sharp_steps_two (by linarith) le_rfl he hn1
    (by rwa [mul_div_assoc]) u) L₀).trans ?_
  rw [← hD, mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

end YangMills.TrackSF

#print axioms YangMills.TrackME.defect_le_of_oneStep
#print axioms YangMills.TrackSF.sharpFlow
