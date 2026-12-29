import MassGap.FluxCoverRef
import MassGap.FluxReachRare

/-! # Every core configuration reaches a reference, for any finite central cover

As `FluxReachMain.lean`, for a `FluxCover g`:

* `flux_step`: the flux in `H²(T⁴; Z)` is the same for all configurations of a class;
* `reach`: a configuration with few bad cubes in each window is joined to the reference of its flux;
* `ruleReached`: hence `RuleReached`, with `|Z| ^ 6` references;
* `powerRare`: `PowerRare` for the same core.

The assumptions are the fields of `FluxCover g`. Nothing here uses `CoreBox` or, except `powerRare`, a measure. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Finset Filter
open YangMills.LocalBox YangMills.Transfer YangMills.FluxCover.Cochain
open YangMills.FluxReach.Cochain (Inside)
open YangMills.FluxReach (co3 cdist_self cdist_add_le Cube parts part' mem_part' mem_parts Conn Short Few diam ctr le_diam
  pt_up diam_lt_of_good corner_offset touch_cdist low near_ball wall_link stdGrid linked_of_mix_clean short_empty
  sparseBy fluxCoreBy diam_le_of_few side_eq log_sq_le Bad Box up pt)
open scoped Topology

attribute [local instance] imageMetric

variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

theorem closed_off {l : ℕ+} (U : Configuration g l) {u : Site l × Axis → κ.H.image} (hu : ∀ e, κ.π (u e) = U e)
    (x : Site l) (k : Axis) (h : (x, k) ∉ Bad (cov κ) U) : d (sgn κ u) x (co3 k) = 0 :=
  (sgn_clean κ le_rfl (not_not.1 h) hu).2

/-- The flux through the coordinate planes. -/
def flux {l : ℕ+} (U : Configuration g l) (S : Finset Axis) : κ.Z :=
  period (n := l.val) (Fl (Bad (cov κ) U) (sgn κ (lft κ U))) S

section Invariance
variable {P D : ℕ+}

/-- **The flux does not change under a step.** -/
theorem flux_step (hD : 24 ≤ (D : ℕ)) {U V : Configuration g (P * D)}
    (h : (lineRule (cov κ) P D (D / 2)).Step U V) (S : Finset Axis) : flux κ U S = flux κ V S := by
  obtain ⟨hU, hV, c, r, hr, hUV⟩ := h
  have hP : 4 ≤ (P : ℕ) := by omega
  have hdiam : ∀ {W : Configuration g (P * D)}, W ∈ (lineRule (cov κ) P D (D / 2)).good → ∀ K ∈ parts (Bad (cov κ) W),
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
  refine period_Fl_eq (z := low c r (D + 4)) (sgn_deg κ _) (sgn_deg κ _) (closed_off κ U (lft_spec κ U)) (closed_off κ V (lft_spec κ V))
    (hdiam hU) (hdiam hV) (by rw [hside]; nlinarith [Nat.div_mul_le_self (D : ℕ) 2]) hsz near ?_ ?_ ?_ ?_ S
  · intro x A hA
    have : ∃ p : Directions, A = {p.val.1, p.val.2} := by
      by_cases h0 : sgn κ (lft κ U) x A = 0
      · exact deg_two (sgn_deg κ _) (fun h1 => hA (h0.trans h1.symm) : sgn κ (lft κ V) x A ≠ 0)
      · exact deg_two (sgn_deg κ _) h0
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

theorem dist_plaq {u v : Site l × Axis → κ.H.image} {ε : ℝ} {p : Site l × Directions}
    (h : ∀ e : Site l × Axis, e.1 ∈ corners p → e.2 = p.2.val.1 ∨ e.2 = p.2.val.2 → (e.1 = p.1 + Pi.single p.2.val.1 1 → e.2 = p.2.val.2) →
      (e.1 = p.1 + Pi.single p.2.val.2 1 → e.2 = p.2.val.1) → dist (u e) (v e) ≤ ε) (hl : 2 ≤ l.val) :
    dist (coverPlaq u p) (coverPlaq v p) ≤ 4 * ε := by
  have hab := p.2.2.ne
  obtain ⟨s1, s12, -, -, -⟩ := site_ne hl p.1 hab
  obtain ⟨s2, s21, -, -, -⟩ := site_ne hl p.1 hab.symm
  have h1 := h (p.1, p.2.val.1) (by simp [corners]) (Or.inl rfl) (fun h => absurd h.symm s1) (fun h => absurd h.symm s2)
  have h2 := h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) (by simp [corners]) (Or.inr rfl) (fun _ => rfl) (fun h => absurd h s12)
  have h3 := h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) (by simp [corners]) (Or.inl rfl) (fun h => absurd h s21) (fun _ => rfl)
  have h4 := h (p.1, p.2.val.2) (by simp [corners]) (Or.inr rfl) (fun h => absurd h.symm s1) (fun h => absurd h.symm s2)
  unfold coverPlaq
  refine (dist_mul_le' _ _ _ _).trans ?_
  have a2 := dist_mul_le' (u (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) ((u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (u (p.1, p.2.val.2))⁻¹)
    (v (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) ((v (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (v (p.1, p.2.val.2))⁻¹)
  have a3 := dist_mul_le' (u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ (u (p.1, p.2.val.2))⁻¹
    (v (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ (v (p.1, p.2.val.2))⁻¹
  rw [dist_inv_inv, dist_inv_inv] at a3
  linarith

/-- Gauge transformation of a lift. -/
def gau (h : Site l → κ.H.image) (v : Site l × Axis → κ.H.image) : Site l × Axis → κ.H.image := fun e => h e.1 * v e * (h (e.1 + Pi.single e.2 1))⁻¹

theorem plaq_gau (h : Site l → κ.H.image) (v : Site l × Axis → κ.H.image) (p : Site l × Directions) :
    coverPlaq (gau κ h v) p = h p.1 * coverPlaq v p * (h p.1)⁻¹ := by
  have e : p.1 + Pi.single p.2.val.1 1 + Pi.single p.2.val.2 1 = p.1 + Pi.single p.2.val.2 1 + Pi.single p.2.val.1 1 :=
    add_right_comm _ _ _
  simp only [coverPlaq, gau, e]; group

/-- **Mixtures are clean.** `u` and `v'` are close on the links of the cube, and `v'` is a gauge transform of `v`. -/
theorem mix_clean {ε₀ : ℝ} (hcl : ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → κ.H.image), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (coverPlaq u p) (κ.ι z) < ε₀) →
      U ∈ clean (cov κ) c) (hl : 2 ≤ l.val) {u v : Site l × Axis → κ.H.image} {h : Site l → κ.H.image} {ε r : ℝ} (hε : 4 * ε + r < ε₀)
    (hε0 : 0 ≤ ε) (hv : ∀ p, ∃ z, dist (coverPlaq v p) (κ.ι z) ≤ r) {c : Cube l}
    (hc : ∀ p ∈ faces c, ∀ e : Site l × Axis, e.1 ∈ corners p → e.2 = p.2.val.1 ∨ e.2 = p.2.val.2 →
      (e.1 = p.1 + Pi.single p.2.val.1 1 → e.2 = p.2.val.2) → (e.1 = p.1 + Pi.single p.2.val.2 1 → e.2 = p.2.val.1) →
      dist (u e) (gau κ h v e) ≤ ε) {W : Configuration g l}
    (hW : ∀ e, W e = κ.π (u e) ∨ W e = κ.π (gau κ h v e)) : W ∈ clean (cov κ) c := by
  classical
  let w : Site l × Axis → κ.H.image := fun e => if W e = κ.π (u e) then u e else gau κ h v e
  refine hcl l hl W w (fun e => ?_) c fun p hp => ?_
  · simp only [w]; split_ifs with h1
    · exact h1.symm
    · exact ((hW e).resolve_left h1).symm
  · obtain ⟨z, hz⟩ := hv p
    refine ⟨z, ?_⟩
    have h1 : dist (coverPlaq w p) (coverPlaq (gau κ h v) p) ≤ 4 * ε := dist_plaq κ (fun e e1 e2 e3 e4 => by
      simp only [w]; split_ifs
      · exact hc p hp e e1 e2 e3 e4
      · rw [dist_self]; exact hε0) hl
    have h2 := dist_triangle (coverPlaq w p) (coverPlaq (gau κ h v) p) (κ.ι z)
    rw [plaq_gau, dist_conj_ι] at h2
    rw [plaq_gau] at h1
    linarith

end Mix

/-- The configuration of a reference. -/
def refConf (P D : ℕ+) (φ : Directions → κ.Z) : Configuration g (P * D) := fun e => κ.π (vref κ P D φ e)

set_option maxHeartbeats 1000000 in
/-- **Every core configuration is joined to the reference of its flux.** -/
theorem reach : ∃ δ : ℝ, 0 < δ ∧ δ ≤ sep κ ∧ ∃ c R L₀ D₀ : ℕ, 0 < c ∧ ∀ P D : ℕ+, 4 ≤ (P : ℕ) → D₀ ≤ (D : ℕ) →
    ∀ L : ℕ, L₀ ≤ L → L ≤ D → ∀ U ∈ sparseBy c (coverAt κ δ) P D L, ∃ φ : Directions → κ.Z,
      Linked (linkCell P D) (lineRule (cov κ) P D (D / 2)).good ((R + 1) * Fintype.card (Site P)) U (refConf κ P D φ) := by
  classical
  obtain ⟨ε₀, hε₀, hcl⟩ := clean_of_near κ (sep_pos κ)
  obtain ⟨M, hM, η, hη, hsec⟩ := exists_section κ (show 0 < ε₀ / 16 by positivity)
  obtain ⟨m, hpath⟩ := exists_path κ (show 0 < ε₀ / 16 by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (sep κ) (η / 2) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (sep_pos κ) (by positivity)
  have hδ1 : δ ≤ sep κ := by rw [hδ]; exact min_le_left _ _
  have hδη : δ ≤ η / 2 := by rw [hδ]; exact min_le_right _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (min (ε₀ / 4) (η / 2)) (sep κ) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact lt_min (by positivity) (sep_pos κ)
  have hr1 : r ≤ ε₀ / 4 := by rw [hr]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ η / 2 := by rw [hr]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ sep κ := by rw [hr]; exact min_le_right _ _
  obtain ⟨N, hN⟩ := ref_small κ hr0
  refine ⟨δ, hδ0, hδ1, 8 * (6 * M + 1) + 24, m, 4 * (6 * M + 1) + 8, N + 24 + 8 * M, by omega, fun P D hP hD L hL hLD U hU => ?_⟩
  have href := hN P D hP (by omega)
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hbig : 4 * (D : ℕ) ≤ (P * D : ℕ+).val := by rw [hside]; exact Nat.mul_le_mul_right _ hP
  have hl2 : 2 ≤ (P * D : ℕ+).val := by omega
  -- the closed signs of `U`
  obtain ⟨B, hBdef⟩ : ∃ B, B = Bad (coverAt κ δ) U := ⟨_, rfl⟩
  have hfew : Few (8 * (6 * M + 1) + 24) L B := fun x A hA hAB => by
    by_contra h
    obtain ⟨e, he, hcle⟩ := hU x A hA (not_le.1 h)
    have := hAB e he; rw [hBdef] at this; exact this hcle
  obtain ⟨u₀, hu₀⟩ : ∃ u, u = lft κ U := ⟨_, rfl⟩
  have hu₀s : ∀ e, κ.π (u₀ e) = U e := hu₀ ▸ lft_spec κ U
  have hclean : ∀ x k, (x, k) ∉ B → U ∈ clean (coverAt κ δ) (x, k) := fun x k h => by
    rw [hBdef] at h; exact not_not.1 h
  have hBc : ∀ x k, (x, k) ∉ B → d (sgn κ u₀) x (co3 k) = 0 := fun x k h =>
    (sgn_clean κ hδ1 (hclean x k h) hu₀s).2
  have hdiam : ∀ K ∈ parts B, diam K ≤ L / 8 := fun K hK => diam_le_of_few (by omega) hfew hK
  obtain ⟨F, hF⟩ : ∃ F, F = Fl B (sgn κ u₀) := ⟨_, rfl⟩
  have hFd : d F = 0 := hF ▸ d_Fl (sgn_deg κ _) hBc fun K hK => by have := hdiam K hK; omega
  have hF2 : Deg 2 F := hF ▸ Fl_deg B (sgn_deg κ _)
  -- the reference of the same flux
  let φ : Directions → κ.Z := fun p => period (n := (P * D : ℕ+).val) F {p.val.1, p.val.2}
  obtain ⟨v, hv⟩ : ∃ v, v = vref κ P D φ := ⟨_, rfl⟩
  have hvs' : ∀ p : Site (P * D) × Directions, dist (coverPlaq v p) (κ.ι (sgn κ v p.1 {p.2.val.1, p.2.val.2})) < r := fun p => by
    rw [hv, ref_sgn κ φ (fun x p => (href φ x p).trans_le hr3)]; exact href φ p.1 p.2
  have hvs : ∀ p, ∃ z, dist (coverPlaq v p) (κ.ι z) ≤ r := fun p => ⟨_, (hvs' p).le⟩
  have hvcl : ∀ c, (fun e => κ.π (v e)) ∈ clean (cov κ) c := fun c => hcl _ hl2 _ v (fun _ => rfl) c fun p _ => by
    obtain ⟨z, hz⟩ := hvs p; exact ⟨z, by linarith⟩
  have hvd : d (sgn κ v) = 0 := by
    funext x A
    by_contra hn
    obtain ⟨k, rfl⟩ := deg_three (d_deg (sgn_deg κ v)) hn
    exact hn (sgn_clean κ le_rfl (hvcl (x, k)) fun _ => rfl).2
  obtain ⟨τ, -, hτ⟩ := torus_exact ((sgn_deg κ v).sub hF2) (by rw [d_sub, hFd, hvd, sub_zero]) fun S => by
    rw [period_sub]
    by_cases hS : ∃ p : Directions, S = {p.val.1, p.val.2}
    · obtain ⟨p, rfl⟩ := hS
      rw [hv, ref_period κ hP φ (fun x p => (href φ x p).trans_le hr3) p]; exact sub_self _
    · have hz : ∀ {ω : Cl (P * D) κ.Z}, Deg 2 ω → period (n := (P * D : ℕ+).val) ω S = 0 := fun h =>
        sum_eq_zero fun x _ => by by_contra hn; exact hS (deg_two h hn)
      rw [hz hF2, hz (sgn_deg κ v), sub_zero]
  obtain ⟨u, hu⟩ : ∃ u, u = tw κ τ u₀ := ⟨_, rfl⟩
  have hus : ∀ e, κ.π (u e) = U e := fun e => by
    rw [hu, tw, map_mul, (κ.kernel _).2 ⟨_, rfl⟩, one_mul, hu₀s]
  let w : Site (P * D) × Axis → W κ := fun e => (u e, v e)
  have hwp : ∀ p, coverPlaq w p = (coverPlaq u p, coverPlaq v p) := fun p => rfl
  have hp : ∀ p : Site (P * D) × Directions, ¬ nu κ (coverPlaq w p) ≤ η →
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
      have h1 := (sgn_clean κ hδ1 (hclean _ _ hb) hu₀s).1 p hpf
      have h3 : F p.1 {p.2.val.1, p.2.val.2} = sgn κ u₀ p.1 {p.2.val.1, p.2.val.2} := by
        rw [hF, Fl, Pi.sub_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply]
        rw [sum_eq_zero fun K hK => ?_, sub_zero]
        by_contra hq
        obtain ⟨a, ha⟩ := hno K hK
        exact absurd (Q_around K _ _ _ hq a) (not_le.2 ha)
      have h4 : d τ p.1 {p.2.val.1, p.2.val.2} + sgn κ u₀ p.1 {p.2.val.1, p.2.val.2} = sgn κ v p.1 {p.2.val.1, p.2.val.2} := by
        rw [hτ, Pi.sub_apply, Pi.sub_apply, h3, sub_add_cancel]
      have h5 : dist (coverPlaq u p) (κ.ι (sgn κ v p.1 {p.2.val.1, p.2.val.2})) < δ := by
        rw [hu, plaq_tw, ← h4, κ.ι_add, dist_ι_mul]; exact h1
      rw [hwp]
      exact (nu_le' _ _).trans (by have := hvs' p; simp only; linarith)
  -- the gauge on the walls
  let G := stdGrid (P * D) M hM (by omega)
  obtain ⟨h, hh⟩ := hsec (P * D) G w
  have hshort : Short ((D : ℕ) / 2) {e | ¬ GoodWall G w η e} :=
    short_walls G hM hL le_rfl (Nat.div_le_div_right hLD) (by omega) hfew hp
  -- first round
  have hlinkU : Linked (linkCell P D) (lineRule (cov κ) P D (D / 2)).good (Fintype.card (Site P)) U
      (fun e => κ.π (gau κ h v e)) := by
    refine linked_of_mix_clean hshort fun W hW c hc => ?_
    obtain ⟨hcut, hgood⟩ := not_not.1 hc
    refine mix_clean κ hcl hl2 (u := u) (v := v) (h := h) (ε := ε₀ / 16) (r := r) (by linarith)
      (by positivity) hvs (fun p hp e e1 e2 e3 e4 => ?_) (fun e => by rw [hus]; exact hW e)
    obtain ⟨i, hi, ha, hlt, hei⟩ := wall_link G hM hcut hp e1 e2 e3 e4
    have h5 := hh (G.cor c.1) (co3 c.2) (G.cut_cor c.1) (by simp [co3, card_compl]) hgood i hi e.2 ha hlt
    rw [pt_up, ← hei] at h5
    rw [← dist_mul_right _ _ (v e * (h (e.1 + Pi.single e.2 1))⁻¹)] at h5
    have h6 : act (w (e.1, e.2)) (h (e.1 + Pi.single e.2 1)) * (v e * (h (e.1 + Pi.single e.2 1))⁻¹) = u e := by
      simp only [act, w]; group
    rw [h6, ← mul_assoc] at h5
    rw [dist_comm]; exact h5
  -- the other rounds: remove the gauge
  choose q hq0 hq1 hq2 using fun x => hpath (h x)
  have hstep : ∀ j < m, Linked (linkCell P D) (lineRule (cov κ) P D (D / 2)).good (Fintype.card (Site P))
      (fun e => κ.π (gau κ (fun x => q x (j + 1)) v e)) (fun e => κ.π (gau κ (fun x => q x j) v e)) := fun j hj => by
    refine linked_of_mix_clean (short_empty (by omega : 0 < (D : ℕ) / 2)) fun W hW c _ => ?_
    refine mix_clean κ hcl hl2 (u := gau κ (fun x => q x (j + 1)) v) (v := v) (h := fun x => q x j) (ε := ε₀ / 8)
      (r := r) (by linarith) (by positivity) hvs (fun p hp e _ _ _ _ => ?_) hW
    refine (dist_mul_le' _ _ _ _).trans ?_
    rw [dist_inv_inv, dist_mul_right]
    have h1 := hq2 e.1 j hj
    have h2 := hq2 (e.1 + Pi.single e.2 1) j hj
    linarith
  have hdown : ∀ j : ℕ, Linked (linkCell P D) (lineRule (cov κ) P D (D / 2)).good ((j + 1) * Fintype.card (Site P)) U
      (fun e => κ.π (gau κ (fun x => q x (m - j)) v e)) := fun j => by
    induction j with
    | zero =>
      have : (fun x => q x (m - 0)) = h := funext fun x => hq1 x
      rw [this, zero_add, one_mul]; exact hlinkU
    | succ j ih =>
      rw [Nat.succ_mul]
      rcases Nat.lt_or_ge j m with hj | hj
      · have h1 := hstep (m - (j + 1)) (by omega)
        rw [show m - (j + 1) + 1 = m - j by omega] at h1
        exact FluxReach.Linked.trans ih h1
      · rw [show m - (j + 1) = m - j by omega]
        exact FluxReach.Linked.mono (Nat.le_add_right _ _) ih
  refine ⟨φ, ?_⟩
  have h1 := hdown m
  have h2 : (fun e => κ.π (gau κ (fun x => q x (m - m)) v e)) = refConf κ P D φ := by
    funext e; simp [gau, refConf, hv, hq0]
  rwa [h2] at h1

/-- The flux of a reference configuration. -/
theorem flux_ref {ε₀ : ℝ} (hcl : ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l)
    (u : Site l × Axis → κ.H.image), (∀ e, κ.π (u e) = U e) → ∀ c, (∀ p ∈ faces c, ∃ z, dist (coverPlaq u p) (κ.ι z) < ε₀) →
      U ∈ clean (cov κ) c) {P D : ℕ+} (hP : 4 ≤ (P : ℕ)) (φ : Directions → κ.Z)
    (h1 : ∀ x p, dist (coverPlaq (vref κ P D φ) (x, p)) (κ.ι (refSign κ φ x p)) < ε₀)
    (h2 : ∀ x p, dist (coverPlaq (vref κ P D φ) (x, p)) (κ.ι (refSign κ φ x p)) < sep κ) (p : Directions) :
    flux κ (refConf κ P D φ) {p.val.1, p.val.2} = φ p := by
  classical
  have hl2 : 2 ≤ (P * D : ℕ+).val := by rw [side_eq]; nlinarith [D.pos]
  have hB : Bad (cov κ) (refConf κ P D φ) = ∅ := by
    ext c
    simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hcl _ hl2 _ (vref κ P D φ) (fun _ => rfl) c fun p _ => ⟨_, h1 p.1 p.2⟩
  have hpt : parts (∅ : Set (Cube (P * D))) = ∅ := by
    ext K; simp [mem_parts]
  obtain ⟨τ, hτ⟩ := exists_tw κ (u := vref κ P D φ) (u' := lft κ (refConf κ P D φ)) fun e => (lft_spec κ (refConf κ P D φ) e).symm
  have h3 : period (n := (P * D : ℕ+).val) (sgn κ (tw κ τ (vref κ P D φ))) {p.val.1, p.val.2} =
      period (n := (P * D : ℕ+).val) (sgn κ (vref κ P D φ) + d τ) {p.val.1, p.val.2} := sum_congr rfl fun x _ => by
    rw [Pi.add_apply, Pi.add_apply, ref_sgn κ φ h2, sgn_pair, plaq_tw, add_comm (refSign κ φ x p)]
    refine cls_eq κ ?_
    rw [κ.ι_add, dist_ι_mul]; exact h2 x p
  rw [flux, hB, Fl, hpt, sum_empty, sub_zero, hτ, h3, period_add, period_d, add_zero, ref_period κ hP φ h2]

/-- **`RuleReached` for every group with a `FluxCover`**: `|Z| ^ 6` references, `K P ^ K` changes. `δ` and `c` depend on nothing but the group
and its cover. -/
theorem ruleReached : ∃ (δ : ℝ) (c : ℕ), 0 < δ ∧ 0 < c ∧ ∀ C : WilsonFamily g,
    RuleReached C (fluxRule C (cov κ)) (fluxCoreBy c C (coverAt κ δ)) := by
  classical
  obtain ⟨δ, hδ0, -, c, R, L₀, D₀, hc, hreach⟩ := reach κ
  obtain ⟨ε₀, hε₀, hcl⟩ := clean_of_near κ (sep_pos κ)
  obtain ⟨D₁, hD₁⟩ := ref_small κ (lt_min hε₀ (sep_pos κ))
  refine ⟨δ, c, hδ0, hc, fun C => ?_⟩
  let E := Fintype.equivFin (Directions → κ.Z)
  refine ⟨Fintype.card (Directions → κ.Z), R + 5, ?_⟩
  have hDn : Tendsto (fun N => ((C.denominator N : ℕ))) atTop atTop := C.denominatorStrict.tendsto_atTop
  filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p₀ hp
  have hP : 4 ≤ (C.period p₀ : ℕ) := hp
  filter_upwards [hDn.eventually_ge_atTop (D₀ + D₁ + 24 + 2 ^ L₀)] with N hN
  have hD : D₀ + D₁ + 24 + 2 ^ L₀ ≤ (C.denominator N : ℕ) := hN
  have h2L : 0 < 2 ^ L₀ := by positivity
  have hL : L₀ ≤ Nat.log 2 (C.denominator N) ^ 2 := by
    have h1 : L₀ ≤ Nat.log 2 (C.denominator N) := (Nat.le_log_iff_pow_le one_lt_two (by omega)).2 (by omega)
    exact h1.trans (Nat.le_self_pow two_ne_zero _)
  refine ⟨fun i => refConf κ (C.period p₀) (C.denominator N) (E.symm i), fun i j e he => ?_, fun i j hij => ?_, fun U hU => ?_⟩
  · show κ.π (vref κ _ _ _ e) = κ.π (vref κ _ _ _ e)
    rw [ref_agree κ hP _ e he, ref_agree κ hP _ e he]
  · refine E.symm.injective (funext fun q => ?_)
    have h1 := congrArg (Quot.lift (fun U : Configuration g (C.period p₀ * C.denominator N) => flux κ U {q.val.1, q.val.2})
      fun U V h => flux_step κ (by omega) h _) hij
    have h2 : flux κ (refConf κ (C.period p₀) (C.denominator N) (E.symm i)) {q.val.1, q.val.2} =
      flux κ (refConf κ (C.period p₀) (C.denominator N) (E.symm j)) {q.val.1, q.val.2} := h1
    have hs := fun φ x p => hD₁ (C.period p₀) (C.denominator N) hP (by omega) φ x p
    rwa [flux_ref κ hcl hP _ (fun x p => (hs _ x p).trans_le (min_le_left _ _)) (fun x p => (hs _ x p).trans_le (min_le_right _ _)),
      flux_ref κ hcl hP _ (fun x p => (hs _ x p).trans_le (min_le_left _ _)) (fun x p => (hs _ x p).trans_le (min_le_right _ _))] at h2
  · obtain ⟨φ, hφ⟩ := hreach (C.period p₀) (C.denominator N) hP (by omega) _ hL (log_sq_le (by omega)) U hU
    refine ⟨E φ, ?_⟩
    show Linked _ _ _ U (refConf κ _ _ (E.symm (E φ)))
    rw [Equiv.symm_apply_apply]
    haveI : Nonempty (Site (C.period p₀)) := ⟨0⟩
    refine FluxReach.Linked.mono ?_ hφ
    have hcard : Fintype.card (Site (C.period p₀)) = (C.period p₀ : ℕ) ^ 4 := by
      have := card_site (C.period p₀); exact_mod_cast this
    rw [hcard]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Bad configurations are rare**, for every core of this kind. -/
theorem powerRare {c : ℕ} (hc : 0 < c) {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, Even (C.period p).val) {δ : ℝ}
    (hδ : 0 < δ) : PowerRare C (fluxCoreBy c C (coverAt κ δ)) := FluxReach.powerRare_fluxCoreBy hc reg even _ (round κ hδ)

end YangMills.FluxCover

#print axioms YangMills.FluxCover.flux_step
#print axioms YangMills.FluxCover.reach
#print axioms YangMills.FluxCover.ruleReached
#print axioms YangMills.FluxCover.powerRare
