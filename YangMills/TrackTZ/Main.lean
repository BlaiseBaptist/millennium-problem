import YangMills.TrackTD.Main

/-!
# Track TZ: the step inequality for the sum over centre twists

**The mass gap is not proved.** `ZT G f z φ N`: weight `f`, a central element `z` on the stack of each of the six planes with `φ = true`.
`XW = (1/8) Σ_φ ZT φ`, and `defectX` is the defect of `XW` (`D_X` in `docs/tracks/TZ.md`).

* `defectX_strong`: for a weight close to `1`, `D_X` is close to `3 log 2`, not to `0`.
* `orbit_end_X`: so the last weight of Track TD's flow FAILS the box test for `D_X`, for every group and every `z`.
* `chain_end_X`: the bound that a chain of step inequalities for `D_X` can give is never below `2.04`.
* `defectX_eq`: `D_X = D - 3 log 2 + 2 log (1 + s₁) - log (1 + s₂)`, `s` the sum of the 63 twist ratios.
* `defectX_sub_tendsto`: where the ratios vanish, `D_X - D → -3 log 2`.
* `twist_cost_of_pass`: if `D_X ≤ 0.05` on a box and `D ≥ 0`, some centre twist has ratio below `0.37` there.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMills.TrackF YangMills.TrackME

namespace YangMills.TrackTZ

variable {d : ℕ}

/-- The six planes. -/
abbrev Planes := {q : Fin 4 × Fin 4 // q.1 < q.2}

theorem card_twists : Fintype.card (Planes → Bool) = 64 := by
  rw [Fintype.card_fun, show Fintype.card Planes = 6 by decide]; rfl

/-- `z` on the stack of each twisted plane, `1` elsewhere. -/
def tw {G : UGroup d} (z : G.carrier) (φ : Planes → Bool) {N : Fin 4 → ℕ} (p : Plaquette (QTorus N)) : G.carrier :=
  if φ ⟨(p.dir1, p.dir2), p.h_lt⟩ = true ∧ p.site p.dir1 = 0 ∧ p.site p.dir2 = 0 then z else 1

/-- Partition function with weight `f` and twist `φ` (`1` if a side vanishes, as `ZW`). -/
def ZT (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (φ : Planes → Bool) (N : Fin 4 → ℕ) : ℝ :=
  if h : ∀ μ, 0 < N μ then
    haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(h μ).ne'⟩
    ∫ U, ∏ p : Plaquette (QTorus N), f (tw z φ p * plaquetteHolonomy U p) ∂(haarConfigG G (Site := QTorus N))
  else 1

/-- No twist: the periodic partition function. -/
theorem ZT_zero (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) :
    ZT G f z (fun _ => false) N = ZW G f 1 N := by
  unfold ZT ZW
  simp [tw, twist]

/-- The normalized sum over the 64 twists. -/
def XW (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ := 8⁻¹ * ∑ φ, ZT G f z φ N

/-- The defect of the twisted sum. -/
def defectX (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (L : ℕ) : ℝ :=
  E8.seed0 (fun a b c e => Real.log (XW G f z ![a, b, c, e])) L

section strong
variable {G : UGroup d} {f : G.carrier → ℝ} {ε : ℝ}

theorem ZT_bounds (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε)
    (z : G.carrier) (φ : Planes → Bool) (N : Fin 4 → ℕ) :
    Real.exp (-(nP N * ε)) ≤ ZT G f z φ N ∧ ZT G f z φ N ≤ Real.exp (nP N * ε) := by
  unfold ZT
  split_ifs with hN
  · haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
    have hcard : (Fintype.card (Plaquette (QTorus N)) : ℝ) = nP N := by
      rw [card_plaquette, nP]; push_cast; simp [ZMod.card]
    have hc : Continuous fun U : GaugeConfig G (QTorus N) =>
        ∏ p : Plaquette (QTorus N), f (tw z φ p * plaquetteHolonomy U p) :=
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
    · calc Real.exp (-(nP N * ε)) = ∫ _U, Real.exp (-(nP N * ε)) ∂(haarConfigG G (Site := QTorus N)) := by simp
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

/-- Near strong coupling all 64 twisted functions are near `1`, so `X` is near `8`. -/
theorem abs_log_XW_le (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε)
    (z : G.carrier) (N : Fin 4 → ℕ) : |Real.log (XW G f z N) - 3 * Real.log 2| ≤ nP N * ε := by
  have b := fun φ => ZT_bounds hf hf0 hε h z φ N
  have card : (Finset.univ : Finset (Planes → Bool)).card = 64 := by rw [Finset.card_univ, card_twists]
  have lo := Finset.card_nsmul_le_sum Finset.univ (fun φ => ZT G f z φ N) _ fun φ _ => (b φ).1
  have hi := Finset.sum_le_card_nsmul Finset.univ (fun φ => ZT G f z φ N) _ fun φ _ => (b φ).2
  rw [card, nsmul_eq_mul] at lo hi
  push_cast at lo hi
  have e : 3 * Real.log 2 = Real.log 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have x1 : 8 * Real.exp (-(nP N * ε)) ≤ XW G f z N := by unfold XW; linarith
  have x2 : XW G f z N ≤ 8 * Real.exp (nP N * ε) := by unfold XW; linarith
  have p := (mul_pos (by norm_num : (0 : ℝ) < 8) (Real.exp_pos (-(nP N * ε)))).trans_le x1
  have l1 := Real.log_le_log (by positivity) x1
  have l2 := Real.log_le_log p x2
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at l1 l2
  rw [e, abs_le]; constructor <;> linarith

/-- **At strong coupling the defect of the twisted sum is `3 log 2`, not `0`.** -/
theorem defectX_strong (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (hε : 0 ≤ ε) (h : ∀ x, |Real.log (f x)| ≤ ε)
    (z : G.carrier) (L : ℕ) : |defectX G f z L - 3 * Real.log 2| ≤ TrackTD.plaq L * ε := by
  have h1 := abs_le.1 (abs_log_XW_le hf hf0 hε h z ![L, 2 * L, 2 * L, 2 * L])
  have h2 := abs_le.1 (abs_log_XW_le hf hf0 hε h z ![2 * L, 2 * L, 2 * L, 2 * L])
  unfold defectX E8.seed0 TrackTD.plaq
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end strong

/-! ## The flow ends in the wrong place -/

section flow
open TrackTD
variable {G : UGroup d} {T : MaxTorus G.carrier} {k₀ : ℕ} {M β : ℝ}

/-- **The last weight of Track TD's flow has `D_X` within `0.0385` of `3 log 2`**, on the box where `orbit_end` gives `D ≤ 0.0385`. -/
theorem orbit_end_X (hM : 0 < M) (hβ : 1 ≤ β) (hT : Curv T (wilsonW G β) β) (z : G.carrier) (L₀ : ℕ) :
    |defectX G (orbit G T k₀ M β (steps k₀ M L₀ β)) z L₀ - 3 * Real.log 2| ≤ 0.0385 := by
  have h0 : 0 < β := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV := plaq_nonneg L₀
  have he := endWidth_pos L₀
  obtain ⟨n, hn⟩ : ∃ n, steps k₀ M L₀ β = n + 1 := by
    refine ⟨steps k₀ M L₀ β - 1, ?_⟩
    have : 0 < ⌈(Pot M β β - Pot M β (endWidth L₀)) / Real.log 2⌉₊ := Nat.ceil_pos.2
      (div_pos (sub_pos.2 (Pot_lt hM.le h0.le he ((endWidth_lt_one L₀).trans_le hβ))) hl)
    unfold steps; omega
  have hC := (orbit_curv (k₀ := k₀) hM h0 hT (steps k₀ M L₀ β)).mono (width_steps hM h0 L₀)
  rw [hn] at hC ⊢
  have h1 := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) n
  have h2 := orbit_cont_pos (G := G) (T := T) (k₀ := k₀) (M := M) (β := β) (n + 1)
  have hlog := abs_log_le_of_osc (haarG G) h2.1 h2.2 (integral_rstep (haarG G) h1.1 h1.2 _)
    (hC.osc he.le h2.1 h2.2)
  refine (defectX_strong h2.1 h2.2 (by positivity) hlog z L₀).trans ?_
  have e : plaq L₀ * (endWidth L₀ * Real.pi ^ 2) = 0.0385 * (plaq L₀ / (plaq L₀ + 1)) := by
    unfold endWidth; field_simp
  rw [e]
  exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by linarith)).2 (by linarith))

/-- **The chain is empty.** The step inequality for `D_X` at every step bounds `D_X` of the first weight by `max (end) δ`, and that number is at least `2.04`. -/
theorem chain_end_X (hM : 0 < M) (hβ : 1 ≤ β) (hT : Curv T (wilsonW G β) β) (z : G.carrier) (L₀ : ℕ) (δ : ℝ) :
    2.04 ≤ max (defectX G (orbit G T k₀ M β (steps k₀ M L₀ β)) z L₀) δ := by
  have h := (abs_le.1 (orbit_end_X (k₀ := k₀) hM hβ hT z L₀)).1
  have := Real.log_two_gt_d9
  exact le_max_of_le_left (by linarith)

end flow

/-! ## `D_X` against `D` -/

section ratio
variable {G : UGroup d} {f : G.carrier → ℝ} {z : G.carrier}

/-- The sum of the 63 twist ratios. -/
def ratios (G : UGroup d) (f : G.carrier → ℝ) (z : G.carrier) (N : Fin 4 → ℕ) : ℝ :=
  ∑ φ ∈ Finset.univ.erase (fun _ => false), ZT G f z φ N / ZW G f 1 N

theorem log_XW (h : ∀ φ N, 0 < ZT G f z φ N) (N : Fin 4 → ℕ) :
    Real.log (XW G f z N) = Real.log (ZW G f 1 N) - 3 * Real.log 2 + Real.log (1 + ratios G f z N) := by
  have p : 0 < ZW G f 1 N := by rw [← ZT_zero G f z N]; exact h _ N
  have r : 0 ≤ ratios G f z N := Finset.sum_nonneg fun φ _ => (div_pos (h φ N) p).le
  have e : XW G f z N = ZW G f 1 N * (2 ^ 3 : ℝ)⁻¹ * (1 + ratios G f z N) := by
    unfold XW ratios
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => false)), ZT_zero, ← Finset.sum_div]
    field_simp; ring
  rw [e, Real.log_mul (by positivity) (by positivity), Real.log_mul p.ne' (by positivity), Real.log_inv, Real.log_pow]
  push_cast; ring

/-- **The exact relation.** If the 63 ratios are small (fixed box, weak coupling) it reads `D_X = D - 3 log 2`; if all are `1` it reads `D_X = D + 3 log 2`. -/
theorem defectX_eq (h : ∀ φ N, 0 < ZT G f z φ N) (L : ℕ) : defectX G f z L = defectW G f L - 3 * Real.log 2
    + 2 * Real.log (1 + ratios G f z ![L, 2 * L, 2 * L, 2 * L]) - Real.log (1 + ratios G f z ![2 * L, 2 * L, 2 * L, 2 * L]) := by
  unfold defectX defectW E8.seed0
  beta_reduce
  rw [log_XW h, log_XW h]; ring

/-- The arithmetic of `twist_cost_of_pass`. -/
theorem pass_arith {a b D X : ℝ} (ha : 63 * 0.37 ≤ a) (b0 : 0 ≤ b) (hb : b ≤ 63) (D0 : 0 ≤ D)
    (e : X = D - 3 * Real.log 2 + 2 * Real.log (1 + a) - Real.log (1 + b)) : 0.05 < X := by
  have l1 : Real.log 24.31 ≤ Real.log (1 + a) := Real.log_le_log (by norm_num) (by linarith)
  have l2 : Real.log (1 + b) ≤ Real.log 64 := Real.log_le_log (by linarith) (by linarith)
  have e6 : Real.log 64 = 6 * Real.log 2 := by rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have k : 9 * Real.log 2 + 0.05 < 2 * Real.log 24.31 := by
    have a : 2 * Real.log 24.31 = 9 * Real.log 2 + Real.log (24.31 ^ 2 / 2 ^ 9) := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; push_cast; ring
    have b : 1 - (24.31 ^ 2 / 2 ^ 9 : ℝ)⁻¹ ≤ Real.log (24.31 ^ 2 / 2 ^ 9) := Real.one_sub_inv_le_log_of_pos (by norm_num)
    have c : (0.05 : ℝ) < 1 - (24.31 ^ 2 / 2 ^ 9 : ℝ)⁻¹ := by norm_num
    linarith
  linarith

theorem card_erase : (Finset.univ.erase (fun _ => false) : Finset (Planes → Bool)).card = 63 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_twists]

theorem ratios_ge {N : Fin 4 → ℕ} (p : 0 < ZW G f 1 N) {c : ℝ} (h : ∀ φ, c * ZW G f 1 N ≤ ZT G f z φ N) :
    63 * c ≤ ratios G f z N := by
  have := Finset.card_nsmul_le_sum (Finset.univ.erase (fun _ => false)) (fun φ => ZT G f z φ N / ZW G f 1 N) c
    fun φ _ => (le_div_iff₀ p).2 (h φ)
  rw [card_erase, nsmul_eq_mul, Nat.cast_ofNat] at this; exact this

theorem ratios_le {N : Fin 4 → ℕ} (p : 0 < ZW G f 1 N) (h : ∀ φ, ZT G f z φ N ≤ ZW G f 1 N) : ratios G f z N ≤ 63 := by
  have := Finset.sum_le_card_nsmul (Finset.univ.erase (fun _ => false)) (fun φ => ZT G f z φ N / ZW G f 1 N) 1
    fun φ _ => (div_le_one p).2 (h φ)
  rw [card_erase, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at this; exact this

/-- **Passing with `D_X` needs a centre twist that stays expensive.** `D ≥ 0` and `Z_φ ≤ Z` (large box) are hypotheses here. -/
theorem twist_cost_of_pass (h : ∀ φ N, 0 < ZT G f z φ N) {L : ℕ} (D0 : 0 ≤ defectW G f L)
    (dia : ∀ φ, ZT G f z φ ![2 * L, 2 * L, 2 * L, 2 * L] ≤ ZW G f 1 ![2 * L, 2 * L, 2 * L, 2 * L])
    (pass : defectX G f z L ≤ 0.05) :
    ∃ φ, ZT G f z φ ![L, 2 * L, 2 * L, 2 * L] < 0.37 * ZW G f 1 ![L, 2 * L, 2 * L, 2 * L] := by
  by_contra! hn
  have p : ∀ N, 0 < ZW G f 1 N := fun N => by rw [← ZT_zero G f z N]; exact h _ N
  exact absurd pass (not_le.2 (pass_arith (ratios_ge (p _) hn)
    (Finset.sum_nonneg fun φ _ => (div_pos (h φ _) (p _)).le) (ratios_le (p _) dia) D0 (defectX_eq h L)))

/-- The positivity hypothesis `h` above holds for every continuous positive weight. -/
theorem ZT_pos (hf : Continuous f) (hf0 : ∀ x, 0 < f x) (φ : Planes → Bool) (N : Fin 4 → ℕ) : 0 < ZT G f z φ N := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hf.log fun x => (hf0 x).ne').continuousOn
  have hb : ∀ x, |Real.log (f x)| ≤ C := fun x => hC x (Set.mem_univ x)
  exact (Real.exp_pos _).trans_le (ZT_bounds hf hf0 ((abs_nonneg _).trans (hb 1)) hb z φ N).1

/-- **Weak coupling, fixed box.** Where the 63 twist ratios tend to `0` on both boxes (hypothesis), `D_X - D → -3 log 2`. -/
theorem defectX_sub_tendsto {ι : Type*} {l : Filter ι} {F : ι → G.carrier → ℝ} (hF : ∀ i, Continuous (F i)) (hF0 : ∀ i x, 0 < F i x) (L : ℕ)
    (h1 : Filter.Tendsto (fun i => ratios G (F i) z ![L, 2 * L, 2 * L, 2 * L]) l (nhds 0))
    (h2 : Filter.Tendsto (fun i => ratios G (F i) z ![2 * L, 2 * L, 2 * L, 2 * L]) l (nhds 0)) :
    Filter.Tendsto (fun i => defectX G (F i) z L - defectW G (F i) L) l (nhds (-(3 * Real.log 2))) := by
  have k1 := ((h1.const_add 1).log (by norm_num)).const_mul 2
  have k2 := (h2.const_add 1).log (by norm_num)
  have k := (k1.sub k2).const_add (-(3 * Real.log 2))
  simp only [add_zero, Real.log_one, mul_zero, sub_zero] at k
  refine k.congr fun i => ?_
  rw [defectX_eq (fun φ N => ZT_pos (hF i) (hF0 i) φ N)]; ring

end ratio

end YangMills.TrackTZ
