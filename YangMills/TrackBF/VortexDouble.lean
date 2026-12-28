import YangMills.TrackBF.VortexBound
import YangMills.TrackA.Purity

/-!
# Track BF, vortex part 3: the twist ratio when the box doubles

Proved for every gauge group with `-1 ∈ G`:

* `parallel_doubling`: after doubling the two sides of the twisted plane,
  `1 - Z_twist/Z ≤ exp(3 D) (1 - Z_twist/Z)⁴ / 8`.

**Unproved inputs, used only as hypotheses**: `TransverseGrowth` (doubling the other two sides
multiplies `1 - Z_twist/Z` by at most `K`), `TwistOnset` (some scale has a small `1 - Z_twist/Z`) and
`NeutralGap` (a small `1 - Z_twist/Z` forces a small excited neutral weight).
-/

set_option autoImplicit false

noncomputable section

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackH

namespace YangMills.TrackBF.Vortex

variable {d : ℕ} {G : UGroup d}

variable (G) in
/-- `(Z - Z_twist)/2`: the trace over fluxes odd in the first spatial direction. -/
def odd (β : ℝ) (a b c f : ℕ) : ℝ := (ZqG G β ![a, b, c, f] - Ztw G β ![a, b, c, f] (e1 0)) / 2

variable (G) in
/-- `1 - Z_twist/Z` on a general box. -/
def vorB (β : ℝ) (a b c f : ℕ) : ℝ := 1 - Ztw G β ![a, b, c, f] (e1 0) / ZqG G β ![a, b, c, f]

variable (G) in
/-- `2 log Z(a) - log Z(2a)`: the time defect of a general box. -/
def dB (β : ℝ) (a b c f : ℕ) : ℝ :=
  2 * Real.log (ZqG G β ![a, b, c, f]) - Real.log (ZqG G β ![2 * a, b, c, f])

theorem vorB_eq {β : ℝ} (hβ : 0 ≤ β) (a b c f : ℕ) :
    vorB G β a b c f = 2 * odd G β a b c f / ZqG G β ![a, b, c, f] := by
  have := (Zq_pos (G := G) hβ ![a, b, c, f]).ne'
  unfold vorB odd; field_simp

theorem odd_eq (β : ℝ) (a b c f : ℕ) :
    odd G β a b c f = ∑ e : K3, if e 0 = 1 then Zsec G β ![a, b, c, f] e else 0 := by
  unfold odd
  rw [← sum_Zsec, Ztw_eq_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [chi_e1]
  rcases zmod2_cases (e 0) with h | h <;> rw [h] <;> simp

theorem vorB_swap (β : ℝ) {a b c f : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) :
    vorB G β b a c f = vorB G β a b c f := by
  have h : ZqG G β ![b, a, c, f] = ZqG G β ![a, b, c, f] := by
    rw [← Zq_perm β ![a, b, c, f] (Equiv.swap 0 1)]
    congr 1; funext μ; fin_cases μ <;> rfl
  unfold vorB
  rw [Ztw_swap01 β ha hb hc hf, h]

section Transfer

variable (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ} (hβ : 0 ≤ β)
include h hβ

theorem odd_double {a b c f : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) :
    0 ≤ odd G β a b c f ∧ odd G β (2 * a) b c f ≤ odd G β a b c f ^ 2 := by
  have h0 : ∀ e : K3, 0 ≤ if e 0 = 1 then Zsec G β ![a, b, c, f] e else 0 := fun e => by
    split_ifs
    · exact Zsec_nonneg h hβ ha hb hc hf e
    · exact le_rfl
  rw [odd_eq, odd_eq]
  refine ⟨Finset.sum_nonneg fun e _ => h0 e, ?_⟩
  refine le_trans (Finset.sum_le_sum fun e _ => ?_)
    (Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => h0 e)
  split_ifs
  · exact (Zsec_double h hβ ha hb hc hf e).1
  · norm_num

/-- **Doubling one side of the twisted plane squares the vortex weight.** -/
theorem vorB_double {a b c f : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) :
    0 ≤ vorB G β a b c f ∧
      vorB G β (2 * a) b c f ≤ vorB G β a b c f ^ 2 * Real.exp (dB G β a b c f) / 2 := by
  obtain ⟨h0, h1⟩ := odd_double h hβ ha hb hc hf
  have hz := Zq_pos (G := G) hβ ![a, b, c, f]
  have hz2 := Zq_pos (G := G) hβ ![2 * a, b, c, f]
  have he : Real.exp (dB G β a b c f) = ZqG G β ![a, b, c, f] ^ 2 / ZqG G β ![2 * a, b, c, f] := by
    unfold dB
    rw [Real.exp_sub, Real.exp_log hz2, two_mul, Real.exp_add, Real.exp_log hz, sq]
  rw [vorB_eq hβ, vorB_eq hβ, he]
  refine ⟨by positivity, ?_⟩
  calc 2 * odd G β (2 * a) b c f / ZqG G β ![2 * a, b, c, f]
      ≤ 2 * odd G β a b c f ^ 2 / ZqG G β ![2 * a, b, c, f] := by gcongr
    _ = _ := by field_simp

omit h in
/-- The time defect does not increase when the time extent doubles (Hölder). -/
theorem dB_antitone {a b c f : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hf : 2 ≤ f) :
    dB G β (2 * a) b c f ≤ dB G β a b c f := by
  obtain ⟨ι, μ, j0, h0, -, -, hs⟩ := (TrackJ.wilsonZ_symSpec G hβ).spec b c f hb hc hf
  have s1 := hs a ha
  have s2 := hs (2 * a) (by omega)
  have s4 := hs (2 * (2 * a)) (by omega)
  beta_reduce at s1 s2 s4
  have p1 : 0 < TrackJ.wilsonZ G β a b c f := Zq_pos hβ _
  have p2 : 0 < TrackJ.wilsonZ G β (2 * a) b c f := Zq_pos hβ _
  have p4 : 0 < TrackJ.wilsonZ G β (2 * (2 * a)) b c f := Zq_pos hβ _
  show 2 * Real.log (TrackJ.wilsonZ G β (2 * a) b c f) -
      Real.log (TrackJ.wilsonZ G β (2 * (2 * a)) b c f) ≤
    2 * Real.log (TrackJ.wilsonZ G β a b c f) - Real.log (TrackJ.wilsonZ G β (2 * a) b c f)
  generalize TrackJ.wilsonZ G β a b c f = z1 at *
  generalize TrackJ.wilsonZ G β (2 * a) b c f = z2 at *
  generalize TrackJ.wilsonZ G β (2 * (2 * a)) b c f = z4 at *
  obtain ⟨l, hl⟩ : ∃ l, l = z2 / z1 := ⟨_, rfl⟩
  have hl0 : 0 < l := hl ▸ div_pos p2 p1
  have hle : ∀ i, 3 * μ i ^ (2 * a) ≤ 2 * l * μ i ^ a + (l ^ 2)⁻¹ * μ i ^ (2 * (2 * a)) := by
    intro i
    have hy : 0 ≤ μ i ^ a := pow_nonneg (h0 i) a
    rw [show μ i ^ (2 * a) = (μ i ^ a) ^ 2 by rw [← pow_mul]; ring_nf,
      show μ i ^ (2 * (2 * a)) = (μ i ^ a) ^ 4 by rw [← pow_mul]; ring_nf]
    generalize μ i ^ a = y at hy
    have h1 : 2 * l * y + (l ^ 2)⁻¹ * y ^ 4 - 3 * y ^ 2 =
        y * (y - l) ^ 2 * (y + 2 * l) / l ^ 2 := by field_simp; ring
    have h2 : 0 ≤ y * (y - l) ^ 2 * (y + 2 * l) / l ^ 2 := by positivity
    linarith
  have hsum := hasSum_le hle (s2.mul_left 3) ((s1.mul_left (2 * l)).add (s4.mul_left (l ^ 2)⁻¹))
  have e1 : 2 * l * z1 = 2 * z2 := by rw [hl]; field_simp
  have e2 : (l ^ 2)⁻¹ * z4 = z1 ^ 2 * z4 / z2 ^ 2 := by rw [hl]; field_simp
  rw [e1, e2] at hsum
  have h3 : z2 ≤ z1 ^ 2 * z4 / z2 ^ 2 := by linarith
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul p2.ne' (by positivity), Real.log_mul (by positivity) p4.ne', Real.log_pow,
    Real.log_pow] at h4
  push_cast at h4; linarith

/-- **Doubling both sides of the twisted plane**, starting from the box of the defect:
`v ↦ at most exp(3 D) v⁴ / 8`. -/
theorem parallel_doubling {L : ℕ} (hL : 2 ≤ L) :
    vorB G β (2 * L) (2 * (2 * L)) (2 * L) (2 * L) ≤
      Real.exp (3 * defect G β L) * vor G β L ^ 4 / 8 := by
  have hv : vor G β L = vorB G β L (2 * L) (2 * L) (2 * L) := rfl
  have hd : defect G β L = dB G β L (2 * L) (2 * L) (2 * L) := rfl
  obtain ⟨a0, a1⟩ := vorB_double h hβ (a := L) (b := 2 * L) (c := 2 * L) (f := 2 * L) hL
    (by omega) (by omega) (by omega)
  obtain ⟨b0, b1⟩ := vorB_double h hβ (a := 2 * L) (b := 2 * L) (c := 2 * L) (f := 2 * L)
    (by omega) (by omega) (by omega) (by omega)
  have hm := dB_antitone (G := G) hβ (a := L) (b := 2 * L) (c := 2 * L) (f := 2 * L) hL
    (by omega) (by omega) (by omega)
  rw [vorB_swap β (a := 2 * (2 * L)) (b := 2 * L) (by omega) (by omega) (by omega) (by omega),
    hv, hd]
  generalize vorB G β L (2 * L) (2 * L) (2 * L) = v at *
  generalize vorB G β (2 * L) (2 * L) (2 * L) (2 * L) = w at *
  generalize dB G β L (2 * L) (2 * L) (2 * L) = D at *
  refine b1.trans ?_
  have e3 : Real.exp (3 * D) = Real.exp D ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 := pow_le_pow_left₀ b0 a1 2
  have h2 := Real.exp_le_exp.2 hm
  calc _ ≤ (v ^ 2 * Real.exp D / 2) ^ 2 * Real.exp D / 2 := by gcongr
    _ = _ := by rw [e3]; ring

end Transfer

/-! ## Unproved inputs -/

/-- **Unproved input.** While the defect is at most `U`, doubling the two sides transverse to the
twisted plane multiplies `1 - Z_twist/Z` by at most `K`. -/
def TransverseGrowth (G : UGroup d) (U K : ℝ) (L₀ : ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U →
    vor G β (2 * L) ≤ K * vorB G β (2 * L) (2 * (2 * L)) (2 * L) (2 * L)

/-- **Unproved input.** At every coupling some scale has `1 - Z_twist/Z ≤ ε`. -/
def TwistOnset (G : UGroup d) (ε : ℝ) (L₀ : ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∃ L, L₀ ≤ L ∧ vor G β L ≤ ε

/-- **Unproved input.** `1 - Z_twist/Z ≤ ε` forces excited neutral weight at most `δ`. -/
def NeutralGap (G : UGroup d) (ε δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ β, 0 ≤ β → ∀ L, L₀ ≤ L → vor G β L ≤ ε → exc G β L ≤ δ

/-! ## What they give -/

/-- One full doubling, given transverse growth: `v ↦ at most (K e^{3U} / 8) v⁴`. -/
theorem vor_contract (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {U K : ℝ} {L₀ : ℕ}
    (hK : 0 ≤ K) (hT : TransverseGrowth G U K L₀) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL₀ : L₀ ≤ L)
    (hL : 2 ≤ L) (hD : defect G β L ≤ U) :
    vor G β (2 * L) ≤ K * Real.exp (3 * U) / 8 * vor G β L ^ 4 := by
  refine (hT β hβ L hL₀ hD).trans ?_
  have h1 := parallel_doubling h hβ hL
  have h2 : Real.exp (3 * defect G β L) ≤ Real.exp (3 * U) := Real.exp_le_exp.2 (by linarith)
  have h3 : 0 ≤ vor G β L ^ 4 := by positivity
  calc _ ≤ K * (Real.exp (3 * U) * vor G β L ^ 4 / 8) :=
        mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) hK
    _ = _ := by ring

/-- **A coarse onset improves to every `ε`**, given transverse growth and a coarse neutral gap. The
defect bound needed along the way comes from the coarse gap and is not assumed. -/
theorem onset_improve (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {U K ε₀ δ₀ : ℝ} {L₀ : ℕ}
    (hL₀ : 2 ≤ L₀) (hK : 0 ≤ K) (hT : TransverseGrowth G U K L₀) (hN : NeutralGap G ε₀ δ₀ L₀)
    (hε : 3 / 2 * ε₀ < 1) (hδ : δ₀ < 1)
    (hU : -(2 * Real.log ((1 - 3 / 2 * ε₀) * (1 - δ₀))) ≤ U)
    (hc : K * Real.exp (3 * U) * ε₀ ^ 3 ≤ 4) (hO : TwistOnset G ε₀ L₀) {ε : ℝ} (hε0 : 0 < ε) :
    TwistOnset G ε L₀ := by
  intro β hβ
  obtain ⟨L, hL, hv⟩ := hO β hβ
  have key : ∀ k : ℕ, vor G β (2 ^ k * L) ≤ ε₀ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      have hM : L₀ ≤ 2 ^ k * L := hL.trans (Nat.le_mul_of_pos_left L (pow_pos two_pos k))
      have hv0 := vor_nonneg h hβ (hL₀.trans hM)
      have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hp0 : (0 : ℝ) < (1 / 2) ^ k := by positivity
      have hε1 : 0 ≤ ε₀ := by by_contra hc'; push Not at hc'; nlinarith
      have hvk : vor G β (2 ^ k * L) ≤ ε₀ := ih.trans (mul_le_of_le_one_right hε1 hp)
      have hx := hN β hβ _ hM hvk
      have hD : defect G β (2 ^ k * L) ≤ U := by
        refine (defect_le_vor_exc h hβ (hL₀.trans hM) (by linarith)).trans (le_trans ?_ hU)
        have h1 : (1 - 3 / 2 * ε₀) * (1 - δ₀) ≤
            (1 - 3 / 2 * vor G β (2 ^ k * L)) * (1 - exc G β (2 ^ k * L)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith [Real.log_le_log (mul_pos (by linarith) (by linarith)) h1]
      have h2 := vor_contract h hK hT hβ hM (hL₀.trans hM) hD
      rw [pow_succ', mul_assoc]
      refine h2.trans ?_
      have h3 : vor G β (2 ^ k * L) ^ 3 ≤ ε₀ ^ 3 := pow_le_pow_left₀ hv0 hvk 3
      have h4 : K * Real.exp (3 * U) * vor G β (2 ^ k * L) ^ 3 ≤ 4 :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hc
      calc _ = K * Real.exp (3 * U) * vor G β (2 ^ k * L) ^ 3 * vor G β (2 ^ k * L) / 8 := by ring
        _ ≤ 4 * vor G β (2 ^ k * L) / 8 := by gcongr
        _ ≤ _ := by rw [pow_succ]; linarith
  have hlim : Filter.Tendsto (fun k : ℕ => ε₀ * (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ε₀
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const hε0).exists
  exact ⟨2 ^ k * L, hL.trans (Nat.le_mul_of_pos_left L (pow_pos two_pos k)), (key k).trans hk.le⟩

/-- **T2 from two unproved inputs**: twist onset and the neutral gap, at matching constants. -/
theorem su2AllCouplings_of_vortex {ε δ : ℝ} {L₀ : ℕ} (hL₀ : 256 ≤ L₀)
    (hc : 3 / 2 * ε + δ ≤ 0.0285) (hO : TwistOnset UGroup.su2 ε L₀)
    (hN : NeutralGap UGroup.su2 ε δ L₀) : SU2AllCouplings := fun β hβ => by
  obtain ⟨L, hL, hv⟩ := hO β hβ
  exact ⟨L, seedAt_of_vor_exc neg_one_mem_su2 hβ (hL₀.trans hL) (by linarith [hN β hβ L hL hv])⟩

/-- **T2 from a coarse onset**, transverse growth and the neutral gap at two levels. All of
`hT`, `hO`, `hN₀`, `hN` are unproved inputs. -/
theorem su2AllCouplings_of_coarse {U K ε₀ δ₀ ε δ : ℝ} {L₀ : ℕ} (hL₀ : 256 ≤ L₀) (hK : 0 ≤ K)
    (hε : 3 / 2 * ε₀ < 1) (hδ : δ₀ < 1)
    (hU : -(2 * Real.log ((1 - 3 / 2 * ε₀) * (1 - δ₀))) ≤ U)
    (hc₀ : K * Real.exp (3 * U) * ε₀ ^ 3 ≤ 4) (hε0 : 0 < ε) (hc : 3 / 2 * ε + δ ≤ 0.0285)
    (hT : TransverseGrowth UGroup.su2 U K L₀) (hO : TwistOnset UGroup.su2 ε₀ L₀)
    (hN₀ : NeutralGap UGroup.su2 ε₀ δ₀ L₀) (hN : NeutralGap UGroup.su2 ε δ L₀) :
    SU2AllCouplings :=
  su2AllCouplings_of_vortex hL₀ hc
    (onset_improve neg_one_mem_su2 (by omega) hK hT hN₀ hε hδ hU hc₀ hO hε0) hN

/-- **Twist onset is necessary for T2**, at every `ε > 0`. -/
theorem onset_of_su2AllCouplings (hT2 : SU2AllCouplings) {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    TwistOnset UGroup.su2 ε L₀ := fun β hβ => by
  obtain ⟨L, hs⟩ := hT2 β hβ
  have hL := hs.1
  have hL' : (0 : ℝ) < 100 * L := by positivity
  have hlim : Filter.Tendsto (fun S : ℕ => 2 * (2 * Real.exp (-((S : ℝ) / (100 * L)))))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const hL')).const_mul 2).const_mul 2
  obtain ⟨S, h1, h2⟩ := ((hlim.eventually_lt_const hε).and
    (Filter.eventually_ge_atTop (max L₀ L))).exists
  have hSL := (le_max_right _ _).trans h2
  have h3 := TrackA.defect_decay hβ hs hSL
  have h4 := twistRatio_ge_defect neg_one_mem_su2 hβ (by omega : 2 ≤ S) (e1 0)
  exact ⟨S, (le_max_left _ _).trans h2, by unfold vor; linarith⟩

/-- **Descent (Track BH) from its twist half and the neutral gap.** `hO` asks only for one
twist at one scale among the first `M` doublings. `hO` and `hN` are unproved inputs. -/
theorem descent_of_vortex (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {U ε δ b : ℝ}
    {M L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hc : 3 / 2 * ε + δ ≤ 0.0285)
    (hO : ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U → ∃ j ≤ M, vor G β (2 ^ j * L) ≤ ε)
    (hN : NeutralGap G ε δ L₀) :
    ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → defect G β L ≤ U →
      ∃ j ≤ M, defect G β (2 ^ j * L) ≤ 0.058 := fun β hb hβ L hL hd => by
  obtain ⟨j, hj, hv⟩ := hO β hb hβ L hL hd
  have hM : L₀ ≤ 2 ^ j * L := hL.trans (Nat.le_mul_of_pos_left L (pow_pos two_pos j))
  exact ⟨j, hj, defect_le_058 h hβ (hL₀.trans hM) (by linarith [hN β hβ _ hM hv])⟩

end YangMills.TrackBF.Vortex

#print axioms YangMills.TrackBF.Vortex.parallel_doubling
#print axioms YangMills.TrackBF.Vortex.onset_improve
#print axioms YangMills.TrackBF.Vortex.su2AllCouplings_of_vortex
#print axioms YangMills.TrackBF.Vortex.su2AllCouplings_of_coarse
#print axioms YangMills.TrackBF.Vortex.onset_of_su2AllCouplings
#print axioms YangMills.TrackBF.Vortex.descent_of_vortex
