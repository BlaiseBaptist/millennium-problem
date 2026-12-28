import Mathlib

/-!
# Track PP: a positive weight and the short-distance expansion do not see topological sectors

Take a theory with a positive weight and an integer charge `Q`, and keep only the configurations with `p ∣ Q`. The weight stays positive, and nothing changes
near the trivial configuration, where `Q = 0`. As a trace, the partition function is `zp p μ Q = p * μ {p ∣ Q}`.

* `universes`: it is the sum of the theories with the angles `2πk/p`; `zp_two`: for `p = 2` these are the angles `0` and `π`;
* `defect_zp_ge`: its defect is at least the old one plus `log p + 2 log P(Q = 0)`, with `P` the law on the short box;
* `exists_all_fail`: so for any finite list of boxes and any bound, some `p` exceeds the bound on every box of the list;
* `flow_count`: the restriction and the factor `p` come from a local weight with values 0 and 1, for one `ZMod p` variable on each edge of a connected graph.

The two measures are abstract. That they come from SU(2) gauge theory is not formalized. The mass gap is not proved.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

noncomputable section

namespace YangMills.TrackPP

/-! ## The restricted theory -/

section Sectors

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Partition function, as a trace, of the theory restricted to charges divisible by `p`. -/
def zp (p : ℕ) (μ : Measure Ω) (Q : Ω → ℤ) : ℝ := p * μ.real {ω | (p : ℤ) ∣ Q ω}

/-- The defect of a short box `a` and a long box `b`. -/
def defect (a b : ℝ) : ℝ := 2 * Real.log a - Real.log b

theorem sum_phase {p : ℕ} (hp : p ≠ 0) (q : ℤ) :
    ∑ k ∈ Finset.range p, Complex.exp (2 * Real.pi * Complex.I / p) ^ ((k : ℤ) * q) = if (p : ℤ) ∣ q then (p : ℂ) else 0 := by
  have h := Complex.isPrimitiveRoot_exp p hp
  set z := Complex.exp (2 * Real.pi * Complex.I / p)
  have e : ∀ k : ℕ, z ^ ((k : ℤ) * q) = (z ^ q) ^ k := fun k => by rw [mul_comm, zpow_mul, zpow_natCast]
  simp_rw [e]
  split_ifs with hq
  · rw [(h.zpow_eq_one_iff_dvd q).2 hq]; simp
  · have h1 : z ^ q ≠ 1 := fun hh => hq ((h.zpow_eq_one_iff_dvd q).1 hh)
    have h2 : (z ^ q) ^ p = 1 := by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq_one, one_zpow]
    rw [geom_sum_eq h1, h2]; simp

/-- **The restricted theory is the sum of the theories with angle `2πk/p`.** -/
theorem universes {p : ℕ} (hp : p ≠ 0) (μ : Measure Ω) [IsFiniteMeasure μ] {Q : Ω → ℤ} (hQ : Measurable Q) :
    ((zp p μ Q : ℝ) : ℂ) = ∑ k ∈ Finset.range p, ∫ ω, Complex.exp (2 * Real.pi * Complex.I / p) ^ ((k : ℤ) * Q ω) ∂μ := by
  have h := Complex.isPrimitiveRoot_exp p hp
  have hn : ‖Complex.exp (2 * Real.pi * Complex.I / p)‖ = 1 := h.norm'_eq_one hp
  rw [← integral_finsetSum]
  · simp_rw [sum_phase hp]
    have hm : MeasurableSet {ω | (p : ℤ) ∣ Q ω} := hQ (MeasurableSet.of_discrete (s := {q : ℤ | (p : ℤ) ∣ q}))
    have : (fun ω => if (p : ℤ) ∣ Q ω then (p : ℂ) else 0) = {ω | (p : ℤ) ∣ Q ω}.indicator fun _ => (p : ℂ) := by
      ext ω; simp [Set.indicator]
    rw [this, integral_indicator_const _ hm, zp]; simp [mul_comm]
  · intro k _
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun ω => ?_)
    · exact ((measurable_from_top (f := fun q : ℤ => Complex.exp (2 * Real.pi * Complex.I / p) ^ ((k : ℤ) * q))).comp hQ).aestronglyMeasurable
    · rw [norm_zpow, hn, one_zpow]

/-- For `p = 2` the angle `π` is one of the two parts of a theory with a positive weight. -/
theorem zp_two (μ : Measure Ω) [IsFiniteMeasure μ] {Q : Ω → ℤ} (hQ : Measurable Q) :
    ((zp 2 μ Q : ℝ) : ℂ) = (μ.real Set.univ : ℂ) + ∫ ω, (-1 : ℂ) ^ Q ω ∂μ := by
  have e : Complex.exp (2 * Real.pi * Complex.I / (2 : ℕ)) = -1 := by
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  rw [universes two_ne_zero μ hQ, Finset.sum_range_succ, Finset.sum_range_one, e]; simp

/-- **The kill.** Restricting the charge raises the defect by at least `log p + 2 log P(Q = 0)`. -/
theorem defect_zp_ge {p : ℕ} (hp : p ≠ 0) (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Ω') [IsFiniteMeasure ν] (Q : Ω → ℤ) (R : Ω' → ℤ)
    (h0 : 0 < μ.real {ω | Q ω = 0}) (h1 : 0 < ν.real {ω | R ω = 0}) :
    defect (μ.real Set.univ) (ν.real Set.univ) + Real.log p + 2 * Real.log (μ.real {ω | Q ω = 0} / μ.real Set.univ)
      ≤ defect (zp p μ Q) (zp p ν R) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have a : μ.real {ω | Q ω = 0} ≤ μ.real {ω | (p : ℤ) ∣ Q ω} := measureReal_mono fun ω (h : Q ω = 0) => by simp [h]
  have b : ν.real {ω | R ω = 0} ≤ ν.real {ω | (p : ℤ) ∣ R ω} := measureReal_mono fun ω (h : R ω = 0) => by simp [h]
  have c : ν.real {ω | (p : ℤ) ∣ R ω} ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
  have u : 0 < μ.real Set.univ := h0.trans_le (measureReal_mono (Set.subset_univ _))
  unfold defect zp
  rw [Real.log_mul hp'.ne' (h0.trans_le a).ne', Real.log_mul hp'.ne' (h1.trans_le b).ne', Real.log_div h0.ne' u.ne']
  have := Real.log_le_log h0 a
  have := Real.log_le_log (h1.trans_le b) c
  linarith

/-- **No list of boxes is long enough.** For finitely many pairs of boxes and any bound `M`, every large `p` has defect above `M` on each of them. -/
theorem exists_all_fail {ι : Type*} (s : Finset ι) (μ : ι → Measure Ω) (ν : ι → Measure Ω') [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    (Q : ι → Ω → ℤ) (R : ι → Ω' → ℤ) (h0 : ∀ i, 0 < (μ i).real {ω | Q i ω = 0}) (h1 : ∀ i, 0 < (ν i).real {ω | R i ω = 0}) (M : ℝ) :
    ∀ᶠ p : ℕ in atTop, ∀ i ∈ s, M < defect (zp p (μ i) (Q i)) (zp p (ν i) (R i)) := by
  rw [Filter.eventually_all_finset]
  intro i _
  have t : Tendsto (fun p : ℕ => Real.log p) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually_gt_atTop (M - defect ((μ i).real Set.univ) ((ν i).real Set.univ)
    - 2 * Real.log ((μ i).real {ω | Q i ω = 0} / (μ i).real Set.univ)), eventually_ne_atTop 0] with p hp hp0
  have := defect_zp_ge hp0 (μ i) (ν i) (Q i) (R i) (h0 i) (h1 i)
  linarith

end Sectors

/-! ## A local positive weight that restricts the charge -/

section Flow

variable {V E A : Type*} [Fintype V] [DecidableEq V] [Fintype E] [AddCommGroup A]

/-- Divergence of a flow `c` on a graph with edges from `s e` to `t e`. -/
def div (s t : E → V) : (E → A) →+ (V → A) where
  toFun c x := ∑ e, ((if t e = x then c e else 0) - if s e = x then c e else 0)
  map_zero' := by ext; simp
  map_add' c d := by
    ext x; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> abel

/-- Total charge. -/
def total : (V → A) →+ A where
  toFun n := ∑ x, n x
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]

theorem total_div (s t : E → V) (c : E → A) : total (div s t c) = 0 := by
  simp only [total, div, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finset.sum_comm]; simp [Finset.sum_sub_distrib]

omit [Fintype V] in
theorem div_single [DecidableEq E] (s t : E → V) (e : E) (a : A) : div s t (Pi.single e a) = Pi.single (t e) a - Pi.single (s e) a := by
  ext x
  simp only [div, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.sub_apply]
  rw [Finset.sum_eq_single e (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp [Pi.single_apply, eq_comm]

/-- On a connected graph every charge of total zero is a divergence. -/
theorem range_div (s t : E → V) (o : V) (hc : ∀ x, Relation.EqvGen (fun x y => ∃ e, s e = x ∧ t e = y) o x) :
    (div s t : (E → A) →+ (V → A)).range = (total : (V → A) →+ A).ker := by
  classical
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩; exact total_div s t c
  · intro n hn
    have key : ∀ x y, Relation.EqvGen (fun x y => ∃ e, s e = x ∧ t e = y) x y → ∀ a : A,
        (Pi.single y a - Pi.single x a : V → A) ∈ (div s t : (E → A) →+ (V → A)).range := by
      intro x y h
      induction h with
      | rel x y h => obtain ⟨e, rfl, rfl⟩ := h; exact fun a => ⟨Pi.single e a, div_single s t e a⟩
      | refl x => intro a; simp
      | symm x y _ ih => intro a; have := neg_mem (ih a); rwa [neg_sub] at this
      | trans x y z _ _ h1 h2 => intro a; have := add_mem (h2 a) (h1 a); rwa [sub_add_sub_cancel] at this
    have hn' : ∑ x, n x = 0 := hn
    have : n = ∑ x, (Pi.single x (n x) - Pi.single o (n x) : V → A) := by
      rw [Finset.sum_sub_distrib, Finset.univ_sum_single]
      have : ∑ x, (Pi.single o (n x) : V → A) = Pi.single o (∑ x, n x) := (map_sum (AddMonoidHom.single (fun _ : V => A) o) n Finset.univ).symm
      rw [this, hn', Pi.single_zero, sub_zero]
    rw [this]
    exact sum_mem fun x _ => key o x (hc x) (n x)

/-- **A local weight restricts the charge.** On a connected graph the number of flows with divergence `n` is `|A|^(|E|+1) / |V → A|` if the total of `n` is zero,
and zero otherwise. Its weight is a product over the sites, with the values 0 and 1. -/
theorem flow_count [DecidableEq E] [Fintype A] [DecidableEq A] (s t : E → V) (o : V) (hc : ∀ x, Relation.EqvGen (fun x y => ∃ e, s e = x ∧ t e = y) o x) (n : V → A) :
    (∑ c : E → A, ∏ x, if div s t c x = n x then 1 else 0) * Fintype.card A ^ Fintype.card V
      = if ∑ x, n x = 0 then Fintype.card A * Fintype.card A ^ Fintype.card E else 0 := by
  classical
  have h1 : (∑ c : E → A, ∏ x, if div s t c x = n x then 1 else 0) = Nat.card {c : E → A // div s t c = n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : div s t c = n
    · simp [h]
    · rw [if_neg h]
      obtain ⟨x, hx⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  rw [h1]
  split_ifs with hn
  · have hr : n ∈ (div s t : (E → A) →+ (V → A)).range := by rw [range_div s t o hc]; exact hn
    obtain ⟨c₀, h₀⟩ := hr
    have e1 : Nat.card {c : E → A // div s t c = n} = Nat.card (div s t : (E → A) →+ (V → A)).ker :=
      Nat.card_congr ((Equiv.subRight c₀).subtypeEquiv fun c => by simp [AddMonoidHom.mem_ker, h₀, sub_eq_zero])
    have hs : Function.Surjective (total : (V → A) →+ A) := fun a => ⟨Pi.single o a, by simp [total]⟩
    have e2 := (div s t : (E → A) →+ (V → A)).ker.card_mul_index
    have e3 := (total : (V → A) →+ A).ker.card_mul_index
    rw [AddSubgroup.index_ker] at e2 e3
    rw [range_div s t o hc] at e2
    have e4 : Nat.card (total : (V → A) →+ A).range = Fintype.card A := by
      rw [AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, Nat.card_eq_fintype_card]
    rw [e4] at e3
    simp only [Nat.card_eq_fintype_card (α := E → A), Nat.card_eq_fintype_card (α := V → A), Fintype.card_fun] at e2 e3
    rw [e1, ← e2, ← e3]; ring
  · have : IsEmpty {c : E → A // div s t c = n} := ⟨fun c => hn (by have := total_div s t c.1; rw [c.2] at this; exact this)⟩
    simp

end Flow

end YangMills.TrackPP

#print axioms YangMills.TrackPP.universes
#print axioms YangMills.TrackPP.zp_two
#print axioms YangMills.TrackPP.defect_zp_ge
#print axioms YangMills.TrackPP.exists_all_fail
#print axioms YangMills.TrackPP.flow_count
