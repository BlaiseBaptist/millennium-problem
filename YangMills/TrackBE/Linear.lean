import YangMills.TrackBE.Conv
import YangMills.TrackF.Positivity

/-!
# Track BE: SU(2) reaches strong coupling in a number of steps linear in `β`

`coup f` is the running coupling of the recursion: the least curvature constant of `log f`. It is at
most `β` for the Wilson weight.

* `coup_step`: `coup (Φ f) ≤ coup f - 3 coup f / (120 + 80 b² coup f)`.
* `hier_nfp` (no fixed point): `coup (Φ f) ≤ coup f - η(u₀)` whenever `coup f ≥ u₀ > 0`.
* `hier_uv` (ultraviolet control): `coup ≤ U` after `A β + B` steps.
* `su2_linear_steps`: `|log f_n| ≤ ε` for `n ≥ (40 + 80 b²/3) β + 80 b²/3 + 40 log (π²/ε)`.
* `su2_scale`: the first such scale `bⁿ` is at most `C exp (c β)`.
-/

set_option autoImplicit false

open MeasureTheory Matrix YangMillsMassGap.G5A YangMillsMassGap.G5B Filter Topology

noncomputable section

namespace YangMills.TrackBE

open YangMills.TrackF

/-! ## The scalar recursion -/

/-- A potential that drops by at least `1` per step. -/
def pot (b : ℕ) (κ : ℝ) : ℝ := 40 * Real.log κ + 80 / 3 * (b : ℝ) ^ 2 * κ

theorem next_pos (b : ℕ) {κ : ℝ} (hκ : 0 < κ) : 0 < next b κ := by
  have hD : (0 : ℝ) < 120 + 80 * (b : ℝ) ^ 2 * κ := by positivity
  have : 3 * κ / (120 + 80 * (b : ℝ) ^ 2 * κ) < κ := by
    rw [div_lt_iff₀ hD]
    nlinarith [mul_pos hκ hκ, sq_nonneg (b : ℝ), mul_nonneg (sq_nonneg (b : ℝ)) (mul_pos hκ hκ).le]
  unfold next; linarith

theorem pot_next (b : ℕ) {κ : ℝ} (hκ : 0 < κ) : pot b (next b κ) ≤ pot b κ - 1 := by
  have hD : (0 : ℝ) < 120 + 80 * (b : ℝ) ^ 2 * κ := by positivity
  have hn := next_pos b hκ
  have h1 : Real.log (next b κ) - Real.log κ ≤ next b κ / κ - 1 := by
    rw [← Real.log_div hn.ne' hκ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hn hκ)
  have h2 : 40 * (next b κ / κ - 1) + 80 / 3 * (b : ℝ) ^ 2 * (next b κ - κ) = -1 := by
    unfold next; field_simp; ring
  unfold pot
  linarith

/-- The iterated bound. -/
def seq (b : ℕ) (κ : ℝ) : ℕ → ℝ
  | 0 => κ
  | n + 1 => next b (seq b κ n)

theorem seq_pos (b : ℕ) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : 0 < seq b κ n := by
  induction n with
  | zero => exact hκ
  | succ n ih => exact next_pos b ih

theorem pot_seq (b : ℕ) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : pot b (seq b κ n) ≤ pot b κ - n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have := pot_next b (seq_pos b hκ n)
    simp only [seq]; push_cast; linarith

/-- The number of steps from `β` down to `δ`. -/
def stepBound (b : ℕ) (δ β : ℝ) : ℝ :=
  (40 + 80 / 3 * (b : ℝ) ^ 2) * β + 80 / 3 * (b : ℝ) ^ 2 + 40 * Real.log (1 / δ)

theorem seq_le (b : ℕ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {n : ℕ} (hn : stepBound b δ β ≤ n) :
    seq b (β + 1) n ≤ δ := by
  have hβ1 : 0 < β + 1 := by linarith
  have h1 := pot_seq b hβ1 n
  have h2 := seq_pos b hβ1 n
  have h3 : Real.log (β + 1) ≤ β := by linarith [Real.log_le_sub_one_of_pos hβ1]
  unfold pot at h1
  unfold stepBound at hn
  rw [one_div, Real.log_inv] at hn
  have h4 : 0 ≤ 80 / 3 * (b : ℝ) ^ 2 * seq b (β + 1) n := by positivity
  rw [← Real.log_le_log_iff h2 hδ]
  linarith

/-! ## The flow -/

theorem flow_curv {f : S2 → ℝ} {κ : ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x)
    (cf : IsClass f) (hκ : 0 < κ) (C : Curv torusSU2 f κ) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4)
    (n : ℕ) : Curv torusSU2 (mkFlow hS b d f n) (seq b κ n) := by
  induction n with
  | zero => exact C
  | succ n ih =>
    have h := mkFlow_cont_pos hS hf hf0 b d n
    exact mkStep_curv h.1 h.2 (isClass_mkFlow cf b d n) (seq_pos b hκ n).le ih hb (pow_dim_le hb hd)

/-- The Wilson flow has constant at most `δ` after `stepBound b δ β` steps. -/
theorem wilson_curv {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : stepBound b δ β ≤ n) :
    Curv torusSU2 (mkFlow hS b d (wilsonW UGroup.su2 β) n) δ :=
  (flow_curv (continuous_wilsonW _ β) (wilsonW_pos _ β) (isClass_wilson β) (by linarith)
    ((curv_wilson_su2 hβ).mono (by linarith : β ≤ β + 1)) hb hd n).mono (seq_le b hβ hδ hn)

/-- **SU(2) is strongly coupled after linearly many steps.** For `d ≤ 4`, `b ≥ 2`, `β ≥ 0`:
`|log f_n| ≤ ε` at every `n ≥ 1` with `n ≥ (40 + 80 b²/3) β + 80 b²/3 + 40 log (π²/ε)`. -/
theorem su2_linear_steps {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {ε : ℝ}
    (hε : 0 < ε) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : (40 + 80 / 3 * (b : ℝ) ^ 2) * β + 80 / 3 * (b : ℝ) ^ 2 + 40 * Real.log (Real.pi ^ 2 / ε)
      ≤ n) (u : S2) :
    |Real.log (mkFlow hS b d (wilsonW UGroup.su2 β) n u)| ≤ ε := by
  have hδ : 0 < ε / Real.pi ^ 2 := by positivity
  have hc := wilson_curv hβ hb hd hδ (n := n) (by
    unfold stepBound; rwa [one_div_div])
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d m
  have h' := mkFlow_cont_pos hS (continuous_wilsonW UGroup.su2 β) (wilsonW_pos _ β) b d (m + 1)
  refine abs_log_le_of_osc hS h'.1 h'.2 (integral_mkStep hS h.1 h.2 (by omega) _) (fun x y => ?_) u
  have := hc.osc hδ.le h'.1 h'.2 x y
  rwa [div_mul_cancel₀ _ (by positivity)] at this

/-- The rate in the exponent: `(40 + 80 b²/3) log b`. For `b = 2` it is about `101.7`. -/
def rateExp (b : ℕ) : ℝ := (40 + 80 / 3 * (b : ℝ) ^ 2) * Real.log b

/-- **The hierarchical scale is exponential in `β`.** -/
theorem su2_scale {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ β, 0 ≤ β → ∃ n : ℕ, (b : ℝ) ^ n ≤ C * Real.exp (rateExp b * β) ∧
      ∀ m ≥ n, ∀ u, |Real.log (mkFlow hS b d (wilsonW UGroup.su2 β) m u)| ≤ ε := by
  set B := 80 / 3 * (b : ℝ) ^ 2 + 40 * |Real.log (Real.pi ^ 2 / ε)| with hB
  have hB0 : 0 ≤ B := by positivity
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlb : 0 < Real.log b := Real.log_pos hbR
  refine ⟨Real.exp ((B + 2) * Real.log b), Real.exp_pos _, fun β hβ => ?_⟩
  set X := (40 + 80 / 3 * (b : ℝ) ^ 2) * β + B with hX
  have hX0 : 0 ≤ X := by positivity
  have hle := Nat.le_ceil X
  refine ⟨⌈X⌉₊ + 1, ?_, fun m hm u => ?_⟩
  · have h1 := (Nat.ceil_lt_add_one hX0).le
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    push_cast
    have := mul_le_mul_of_nonneg_left h1 hlb.le
    unfold rateExp
    nlinarith
  · refine su2_linear_steps hβ hb hd hε (by omega) ?_ u
    have h2 : ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at h2
    have h3 := le_abs_self (Real.log (Real.pi ^ 2 / ε))
    linarith

/-! ## The running coupling, and the hierarchical UV and NFP -/

/-- The running coupling: the least curvature constant. -/
def coup (f : S2 → ℝ) : ℝ := sInf {κ | 0 ≤ κ ∧ Curv torusSU2 f κ}

theorem coup_nonneg (f : S2 → ℝ) : 0 ≤ coup f := Real.sInf_nonneg fun _ h => h.1

theorem coup_le {f : S2 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : Curv torusSU2 f κ) : coup f ≤ κ :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hκ, h⟩

/-- The infimum is attained. -/
theorem curv_coup {f : S2 → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : Curv torusSU2 f κ) :
    Curv torusSU2 f (coup f) := by
  intro u s x
  have hne : {κ | 0 ≤ κ ∧ Curv torusSU2 f κ}.Nonempty := ⟨κ, hκ, h⟩
  refine le_of_forall_pos_le_add fun e he => ?_
  obtain ⟨k, hk, hlt⟩ := exists_lt_of_csInf_lt hne
    (show coup f < coup f + e / (s ^ 2 + 1) by linarith [show 0 < e / (s ^ 2 + 1) by positivity])
  have h1 := hk.2 u s x
  have h2 : e / (s ^ 2 + 1) * s ^ 2 ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hlt.le (sq_nonneg s)]

/-- **One step for the running coupling.** -/
theorem coup_step {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : IsClass f) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : Curv torusSU2 f κ) {b ζ : ℕ} (hb : 2 ≤ b) (hζ : ζ ≤ b ^ 2) :
    coup (mkStep hS b ζ f) ≤ coup f - 3 * coup f / (120 + 80 * (b : ℝ) ^ 2 * coup f) := by
  have h0 := coup_nonneg f
  refine coup_le ?_ (mkStep_curv hf hf0 cf h0 (curv_coup hκ h) hb hζ)
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1]; simp
  · exact (next_pos b h1).le

/-- The gap of the hierarchical NFP: `η(u₀) = 3 u₀ / (120 + 80 b² u₀)`. -/
def eta (b : ℕ) (u₀ : ℝ) : ℝ := 3 * u₀ / (120 + 80 * (b : ℝ) ^ 2 * u₀)

theorem eta_pos (b : ℕ) {u₀ : ℝ} (h : 0 < u₀) : 0 < eta b u₀ := by unfold eta; positivity

/-- **Hierarchical NFP.** No approximate fixed point at any coupling above `u₀`, with no upper limit
on the coupling, for every class-function weight and not only along the Wilson orbit. -/
theorem hier_nfp {f : S2 → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (cf : IsClass f) {κ : ℝ}
    (hκ : 0 ≤ κ) (h : Curv torusSU2 f κ) {b ζ : ℕ} (hb : 2 ≤ b) (hζ : ζ ≤ b ^ 2) {u₀ : ℝ}
    (hu : 0 < u₀) (hle : u₀ ≤ coup f) :
    coup (mkStep hS b ζ f) ≤ coup f - eta b u₀ := by
  refine (coup_step hf hf0 cf hκ h hb hζ).trans (sub_le_sub_left ?_ _)
  have h1 : 0 < coup f := hu.trans_le hle
  unfold eta
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Hierarchical UV.** From bare coupling `β` the running coupling is at most `U` at every step
`n ≥ (40 + 80 b²/3) β + 80 b²/3 + 40 log (1/U)`. -/
theorem hier_uv {β : ℝ} (hβ : 0 ≤ β) {b d : ℕ} (hb : 2 ≤ b) (hd : d ≤ 4) {U : ℝ} (hU : 0 < U)
    {n : ℕ} (hn : stepBound b U β ≤ n) :
    coup (mkFlow hS b d (wilsonW UGroup.su2 β) n) ≤ U :=
  coup_le hU.le (wilson_curv hβ hb hd hU hn)

end YangMills.TrackBE

#print axioms YangMills.TrackBE.su2_linear_steps
#print axioms YangMills.TrackBE.su2_scale
#print axioms YangMills.TrackBE.coup_step
#print axioms YangMills.TrackBE.hier_nfp
#print axioms YangMills.TrackBE.hier_uv
