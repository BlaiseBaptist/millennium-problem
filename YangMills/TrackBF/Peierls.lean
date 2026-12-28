import YangMills.TrackBF.Loop
import YangMills.TrackE.Z2
import YangMills.TrackH.Main
import YangMills.TrackAA.Z2

/-!
# Track BF.2: the Peierls bound

* `twPartition_z2`: the twisted ℤ₂ partition function is a finite sum over `σ : Link → ZMod 2`.
* `Sw_le`: any sign field lowers it (Griffiths comparison, `TrackAA.Zs_le`).
* `Sw_peierls`: a sign field `s` with odd flux through the `(0,1)` planes and no monopoles costs
  `X * 6^(N 2) * exp(-2β N 2)`. No cancellation of volume terms is needed: flipping the signs on a
  loop maps the numerator into a partition function that is again at most the untwisted one.
* `twistRatio_z2_le₀`: the bound for the twist ratios of Track H. The seed is treated in `Seed.lean`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.TrackE (z2 mem_z2 card_z2 haar_singleton)
open YangMills.TrackH
open scoped Classical

namespace YangMills.TrackBF

theorem neg_one_mem_z2 : (-1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ z2.carrier := Or.inr rfl

section General

variable {X : Type} [Lattice4D X] [Fintype X]

/-- Weight of `σ` with sign field `s`. -/
def Wt (β : ℝ) (s : Plaquette X → ZMod 2) (σ : Link X → ZMod 2) : ℝ :=
  Real.exp (-(β * ∑ p, (1 - sgn ((s + cob σ) p))))

/-- Sum of the weights. -/
def Sw (β : ℝ) (s : Plaquette X → ZMod 2) : ℝ := ∑ σ, Wt β s σ

/-- Bits to gauge fields. -/
def toU (σ : Link X → ZMod 2) : GaugeConfig z2 X := fun ℓ => zc neg_one_mem_z2 (σ ℓ) * 1

omit [Lattice4D X] [Fintype X] in
theorem toU_bij : Function.Bijective (toU (X := X)) := by
  have h1 : (⟨-1, neg_one_mem_z2⟩ : z2.carrier) ≠ 1 := fun e =>
    TrackE.one_ne_neg_one_mat (congrArg Subtype.val e).symm
  constructor
  · intro σ τ h
    funext ℓ
    have := congrFun h ℓ
    simp only [toU, mul_one] at this
    rcases z_cases (σ ℓ) with a | a <;> rcases z_cases (τ ℓ) with b | b <;>
      rw [a, b] at this ⊢ <;> simp [zc, h1, h1.symm] at this
  · intro U
    refine ⟨fun ℓ => if U ℓ = 1 then 0 else 1, funext fun ℓ => ?_⟩
    simp only [toU, mul_one]
    by_cases h : U ℓ = 1
    · simp [h]
    · rw [if_neg h]
      apply Subtype.ext
      rcases mem_z2 (U ℓ) with e | e
      · exact absurd (Subtype.ext e) h
      · rw [e]; simp [zc]

theorem twBoltz_toU (β : ℝ) (s : Plaquette X → ZMod 2) (σ : Link X → ZMod 2) :
    twBoltz β s (toU σ) = Wt β s σ := by
  unfold twBoltz Wt
  congr 3
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : plaquetteHolonomy (fun _ => 1 : GaugeConfig z2 X) p = 1 := by
    simp [plaquetteHolonomy]
  have h := twTerm_signed neg_one_mem_z2 s σ (fun _ => 1 : GaugeConfig z2 X) p
  refine h.trans ?_
  unfold twTerm
  rw [h1]
  simp

theorem twPartition_z2 (β : ℝ) (s : Plaquette X → ZMod 2) :
    twPartition z2 β s = ((2 : ℝ) ^ (4 * Fintype.card X))⁻¹ * Sw β s := by
  haveI := Fintype.ofFinite z2.carrier
  have hs : ∀ U : GaugeConfig z2 X, (haarConfigG z2 (Site := X)).real {U} =
      ((2 : ℝ) ^ (4 * Fintype.card X))⁻¹ := fun U => by
    have : (haarConfigG z2 (Site := X)).real {U} = ∏ ℓ, (haarG z2).real {U ℓ} := by
      simp only [Measure.real, haarConfigG, ← Set.univ_pi_singleton U, Measure.pi_pi,
        ENNReal.toReal_prod]
    rw [this, Finset.prod_congr rfl fun ℓ _ => haar_singleton (U ℓ), Finset.prod_const,
      Finset.card_univ, card_link, inv_pow, card_z2]
    norm_num
  rw [twPartition, integral_fintype (Integrable.of_finite), Sw, Finset.mul_sum]
  simp only [hs, smul_eq_mul, ← twBoltz_toU]
  exact (Function.Bijective.sum_comp toU_bij
    fun U => ((2 : ℝ) ^ (4 * Fintype.card X))⁻¹ * twBoltz β s U).symm

/-- Sign character of `ZMod 2`. -/
def usgn (a : ZMod 2) : ℤˣ := if a = 0 then 1 else -1

theorem usgn_add : ∀ a b : ZMod 2, usgn (a + b) = usgn a * usgn b := by
  intro a b
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rcases z_cases a with rfl | rfl <;> rcases z_cases b with rfl | rfl <;> simp [usgn, h]

theorem sg_usgn (a : ZMod 2) : TrackAA.sg (usgn a) = sgn a := by
  rcases z_cases a with rfl | rfl <;> simp [usgn]

/-- The plaquette characters. -/
def chP (p : Plaquette X) : Multiplicative (Link X → ZMod 2) →* ℤˣ where
  toFun σ := usgn (cob σ.toAdd p)
  map_one' := by simp [usgn]
  map_mul' σ τ := by rw [toAdd_mul, map_add, Pi.add_apply, usgn_add]

theorem Sw_eq_Zs (β : ℝ) (s : Plaquette X → ZMod 2) :
    Sw β s = Real.exp (-(β * Fintype.card (Plaquette X))) *
      TrackAA.Zs (chP (X := X)) fun p => β * sgn (s p) := by
  unfold Sw TrackAA.Zs
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv Multiplicative.ofAdd _ _ fun σ => ?_
  unfold Wt TrackAA.wt
  rw [← Real.exp_add]
  congr 1
  have : ∀ p, β * sgn (s p) * TrackAA.sg (chP p (Multiplicative.ofAdd σ)) =
      β * sgn ((s + cob σ) p) := fun p => by
    show β * sgn (s p) * TrackAA.sg (usgn (cob σ p)) = _
    rw [sg_usgn, Pi.add_apply, sgn_add, mul_assoc]
  simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  ring

/-- **Frustration lowers the partition function.** -/
theorem Sw_le {β : ℝ} (hβ : 0 ≤ β) (s : Plaquette X → ZMod 2) :
    Sw β s ≤ Sw β (0 : Plaquette X → ZMod 2) := by
  have h : ∀ p, |β * sgn (s p)| ≤ β * sgn ((0 : Plaquette X → ZMod 2) p) := fun p => by
    rw [abs_mul, abs_sgn, abs_of_nonneg hβ]
    simp
  rw [Sw_eq_Zs, Sw_eq_Zs]
  exact mul_le_mul_of_nonneg_left (TrackAA.Zs_le (chP (X := X)) h) (Real.exp_pos _).le

theorem Sw_pos (β : ℝ) (s : Plaquette X → ZMod 2) : 0 < Sw β s :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Indicator of a set of plaquettes. -/
def flp (T : Finset (Plaquette X)) : Plaquette X → ZMod 2 := fun p => if p ∈ T then 1 else 0

/-- Flipping the signs on a set of frustrated plaquettes. -/
theorem Wt_flip (β : ℝ) (s : Plaquette X → ZMod 2) (σ : Link X → ZMod 2)
    (T : Finset (Plaquette X)) (hT : ∀ p ∈ T, (s + cob σ) p = 1) :
    Wt β s σ = Real.exp (-(2 * β * T.card)) *
      Wt β (s + flp T) σ := by
  unfold Wt
  rw [← Real.exp_add]
  congr 1
  have : ∀ p, 1 - sgn ((s + cob σ) p) =
      (if p ∈ T then 2 else 0) + (1 - sgn ((s + flp T + cob σ) p)) := by
    intro p
    by_cases h : p ∈ T
    · have h1 := hT p h
      have h2 : (s + flp T + cob σ) p = 0 := by
        simp only [Pi.add_apply, flp, if_pos h] at h1 ⊢
        linear_combination h1 + two_z 1
      rw [h1, h2, if_pos h]; norm_num
    · simp [h, flp]
  rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_add_distrib, Finset.sum_ite_mem,
    Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Union bound: each weight is dominated by one of the terms `e * Wt β (F a)`. -/
theorem Sw_union {ι : Type} [Fintype ι] {β e : ℝ} (hβ : 0 ≤ β) (he : 0 ≤ e)
    (s : Plaquette X → ZMod 2) (F : ι → Plaquette X → ZMod 2)
    (h : ∀ σ, ∃ a, Wt β s σ ≤ e * Wt β (F a) σ) :
    Sw β s ≤ Fintype.card ι * (e * Sw β (0 : Plaquette X → ZMod 2)) := by
  have h1 : Sw β s ≤ ∑ σ, ∑ a, e * Wt β (F a) σ := Finset.sum_le_sum fun σ _ => by
    obtain ⟨a, ha⟩ := h σ
    exact ha.trans (Finset.single_le_sum (f := fun a => e * Wt β (F a) σ)
      (fun a _ => mul_nonneg he (Real.exp_pos _).le) (Finset.mem_univ a))
  rw [Finset.sum_comm] at h1
  simp only [← Finset.mul_sum] at h1
  refine h1.trans ?_
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Sw_le hβ (F a)) he

end General

variable {N : Fin 4 → ℕ}

theorem cube_cob (σ : Link (QTorus N) → ZMod 2) (x : QTorus N) : cube (cob σ) x = 0 := by
  have c : ∀ μ ν : Fin 4, qshift (qshift x μ) ν = qshift (qshift x ν) μ := fun μ ν => by
    funext i; simp only [qshift]; ring
  have e : ∀ (y : QTorus N) (μ ν : Fin 4) (h : μ < ν), cob σ ⟨y, μ, ν, h⟩ =
    σ ⟨y, μ⟩ + σ ⟨qshift y μ, ν⟩ + σ ⟨qshift y ν, μ⟩ + σ ⟨y, ν⟩ := fun _ _ _ _ => rfl
  rw [cube, Fin.sum_univ_three]
  simp only [pl, e]
  show _ + _ + _ + _ + (σ ⟨qshift x 0, 1⟩ + σ ⟨qshift (qshift x 0) 1, 2⟩ +
      σ ⟨qshift (qshift x 0) 2, 1⟩ + σ ⟨qshift x 0, 2⟩) +
    (_ + _ + _ + _ + (σ ⟨qshift x 1, 0⟩ + σ ⟨qshift (qshift x 1) 0, 2⟩ +
      σ ⟨qshift (qshift x 1) 2, 0⟩ + σ ⟨qshift x 1, 2⟩)) +
    (_ + _ + _ + _ + (σ ⟨qshift x 2, 0⟩ + σ ⟨qshift (qshift x 2) 0, 1⟩ +
      σ ⟨qshift (qshift x 2) 1, 0⟩ + σ ⟨qshift x 2, 1⟩)) = 0
  rw [c 1 0, c 2 0, c 2 1]
  have h2 : (2 : ZMod 2) = 0 := rfl
  ring_nf
  simp only [h2, mul_zero, add_zero]

/-- The twist field at the origin. -/
abbrev st (N : Fin 4 → ℕ) (m : K3) : Plaquette (QTorus N) → ZMod 2 := stack m fun _ => 0

theorem cube_st (m : K3) (x : QTorus N) : cube (st N m) x = 0 := by
  have h1 : ∀ i : Fin 3, st N m (pl i (qshift x i.castSucc)) = st N m (pl i x) := fun i => by
    fin_cases i <;> simp [st, stack, stack1, pl, TrackE.qshift_ne, Fin.sum_univ_three]
  exact Finset.sum_eq_zero fun i _ => by rw [h1, two_z]

theorem path_take : ∀ (n : ℕ) (l : List Mv) (x : QTorus N), path x (l.take n) = (path x l).take n
  | 0, l, x => by simp [path]
  | n + 1, [], x => by simp [path]
  | n + 1, m :: l, x => by simp [path, path_take n l]

variable [∀ μ, NeZero (N μ)]

theorem flux_cob (σ : Link (QTorus N) → ZMod 2) (c : ZMod (N 2)) : flux (cob σ) c = 0 := by
  have e : ∀ y : QTorus N, pln c y * cob σ (pl 2 y) =
      pln c y * (σ ⟨y, 1⟩ + σ ⟨qshift y 0, 1⟩) + pln c y * (σ ⟨y, 0⟩ + σ ⟨qshift y 1, 0⟩) :=
    fun y => by
      show pln c y * (σ ⟨y, 0⟩ + σ ⟨qshift y 0, 1⟩ + σ ⟨qshift y 1, 0⟩ + σ ⟨y, 1⟩) = _
      ring
  unfold flux
  rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib,
    sum_side (by decide) (by decide) c fun y => σ ⟨y, 1⟩,
    sum_side (by decide) (by decide) c fun y => σ ⟨y, 0⟩, add_zero]

theorem flux_st {m : K3} (hm : m 0 = 1) : flux (st N m) 0 = 1 := by
  have e : ∀ y : QTorus N, st N m (pl 2 y) = if y 0 = 0 ∧ y 1 = 0 then 1 else 0 := fun y => by
    simp [st, stack, stack1, pl, Fin.sum_univ_three, hm]
    congr
  unfold flux
  rw [Finset.sum_eq_single (0 : QTorus N)]
  · rw [e, pln, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, one_mul]
  · intro y _ hy
    by_contra hc
    apply hy
    have h1 : y 2 = 0 ∧ y 3 = 0 := by
      by_contra h; exact hc (by rw [pln, if_neg h, zero_mul])
    have h2 : y 0 = 0 ∧ y 1 = 0 := by
      by_contra h; exact hc (by rw [e, if_neg h, mul_zero])
    funext μ
    fin_cases μ
    · exact h2.1
    · exact h2.2
    · exact h1.1
    · exact h1.2
  · intro h; exact absurd (Finset.mem_univ _) h

/-- With `m 0 = 1` every configuration gains `exp(-2β N 2)` by flipping a loop of length `N 2`. -/
theorem long_loop {m : K3} (hm : m 0 = 1) (β : ℝ) (σ : Link (QTorus N) → ZMod 2) :
    ∃ a : QTorus N × (Fin (N 2) → Mv),
    Wt β (st N m) σ ≤ Real.exp (-(2 * β)) ^ N 2 *
      Wt β (st N m + flp (path a.1 (List.ofFn a.2)).toFinset) σ := by
  obtain ⟨y, l, -, -, h1, h2, h3⟩ := exists_loop (φ := st N m + cob σ)
    (fun x => by rw [cube_add, cube_st, cube_cob, add_zero])
    (by rw [flux_add, flux_st hm, flux_cob, add_zero])
  have hlen : (l.take (N 2)).length = N 2 := by simp [h3]
  obtain ⟨v, hv⟩ : ∃ v : Fin (N 2) → Mv, List.ofFn v = l.take (N 2) :=
    ⟨fun i => (l.take (N 2)).get (i.cast hlen.symm), List.ext_get (by simp [h3])
      fun n a b => by simp⟩
  refine ⟨(y, v), ?_⟩
  have hnd : (path y (List.ofFn v)).Nodup := by
    rw [hv, path_take]; exact h1.sublist (List.take_sublist _ _)
  have hcard : (path y (List.ofFn v)).toFinset.card = N 2 := by
    rw [List.toFinset_card_of_nodup hnd, length_path, List.length_ofFn]
  have h4 := Wt_flip β (st N m) σ (path y (List.ofFn v)).toFinset fun p hp => by
    rw [List.mem_toFinset, hv, path_take] at hp
    exact h2 p (List.mem_of_mem_take hp)
  have h5 : Real.exp (-(2 * β * (N 2 : ℝ))) = Real.exp (-(2 * β)) ^ N 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hcard, h5] at h4
  exact h4.le

/-- **Peierls bound** for the flux through the `(0,1)` planes. -/
theorem Sw_peierls {m : K3} (hm : m 0 = 1) {β : ℝ} (hβ : 0 ≤ β) :
    Sw β (st N m) ≤
      Fintype.card (QTorus N) * (6 * Real.exp (-(2 * β))) ^ N 2 *
        Sw β (0 : Plaquette (QTorus N) → ZMod 2) := by
  have h := Sw_union hβ (pow_nonneg (Real.exp_pos (-(2 * β))).le (N 2)) (st N m)
    (fun a : QTorus N × (Fin (N 2) → Mv) =>
      st N m + flp (path a.1 (List.ofFn a.2)).toFinset) (long_loop hm β)
  refine h.trans (le_of_eq ?_)
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_bool, show 3 * 2 = 6 from rfl, mul_pow]
  push_cast
  ring

/-! ## The seed -/

/-- `Z_twist(m)` and `Z` as sums. -/
theorem Ztw_z2 (β : ℝ) (N : Fin 4 → ℕ) [∀ μ, NeZero (N μ)] (m : K3) :
    Ztw z2 β N m = ((2 : ℝ) ^ (4 * Fintype.card (QTorus N)))⁻¹ * Sw β (st N m) := by
  rw [Ztw, dif_pos fun μ => Nat.pos_of_ne_zero (NeZero.ne _)]; exact twPartition_z2 β _

/-- Twist ratio on `L × (2L)³` for a twist through the `(0,1)` planes, `β ≥ 0` and `L ≥ 1`. -/
theorem twistRatio_z2_le₀ {m : K3} (hm : m 0 = 1) {β : ℝ} (hβ : 0 ≤ β) {L : ℕ} (hL : 1 ≤ L) :
    twistRatio z2 β L m ≤ 8 * (L : ℝ) ^ 4 * (6 * Real.exp (-(2 * β))) ^ (2 * L) := by
  have hN : ∀ μ, 0 < box L L μ := fun μ => by fin_cases μ <;> simp <;> omega
  haveI : ∀ μ, NeZero (box L L μ) := fun μ => ⟨(hN μ).ne'⟩
  have h0 : st (box L L) 0 = 0 := by simp [st, stack]
  have hp : (0 : ℝ) < ((2 : ℝ) ^ (4 * Fintype.card (QTorus (box L L))))⁻¹ := by positivity
  have hc : (Fintype.card (QTorus (box L L)) : ℝ) = 8 * (L : ℝ) ^ 4 := by
    simp only [Fintype.card_pi, ZMod.card, Fin.prod_univ_four]
    simp
    ring
  have h3 := Sw_peierls (N := box L L) hm hβ
  rw [hc] at h3
  rw [twistRatio, ← Ztw_zero, Ztw_z2, Ztw_z2, h0, mul_div_mul_left _ _ hp.ne',
    div_le_iff₀ (Sw_pos _ _)]
  exact h3

end YangMills.TrackBF
