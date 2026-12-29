import MassGap.CoverSeedGap

/-! # Sums of flux classes over a subgroup

**The mass gap is not proved.** This file is about real functions of a flux and four sides.

`Z φ` is the partition function of the flux class `φ`, with fluxes in a finite abelian group `A`. For a subgroup `B` the function `coarse B Z` sums `Z` over all fluxes that agree modulo `B`, in all six planes.
It is a function of fluxes in `A ⧸ B`. On the side of the states this keeps those that are neutral for `B`, and adds the magnetic fluxes in `B`.

* `Twisted.coarse`: if `Z` has positive spectral forms with characters in all four directions, so has `coarse B Z`, for every `B`. Only the symmetry of the new class zero is an extra premise;
* `Covariant`: a permutation of the axes permutes the classes, up to signs. `Covariant.symm` gives that premise for every `B`;
* `zeroClass_bot`: for `B = 0` nothing changes. For `B = A` the sum is the partition function without any condition on the flux.

So one descent (`FluxSeed.defect_le`) applies to every `B`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.CoverSeed.Neutral
open YangMillsMassGap Real Set Syl Function
open FluxSeed (Through exists_top)

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The quotient is finite. -/
instance quotFintype (B : AddSubgroup A) : Fintype (A ⧸ B) := Fintype.ofFinite _

/-- The flux modulo `B`. -/
def red (B : AddSubgroup A) (φ : Directions → A) : Directions → A ⧸ B := fun p => (φ p : A ⧸ B)

theorem red_eq_zero {B : AddSubgroup A} {φ : Directions → A} : red B φ = 0 ↔ ∀ p, φ p ∈ B :=
  ⟨fun h p => (QuotientAddGroup.eq_zero_iff _).1 (congrFun h p), fun h => funext fun p => (QuotientAddGroup.eq_zero_iff _).2 (h p)⟩

/-- **The sum of the classes that agree modulo `B`.** -/
def coarse (B : AddSubgroup A) (Z : (Directions → A) → (Axis → ℕ) → ℝ) (ψ : Directions → A ⧸ B) (s : Axis → ℕ) : ℝ :=
  open Classical in ∑ φ : Directions → A, if red B φ = ψ then Z φ s else 0

theorem coarse_nonneg {B : AddSubgroup A} {Z : (Directions → A) → (Axis → ℕ) → ℝ} (h : ∀ φ s, 0 ≤ Z φ s) (ψ : Directions → A ⧸ B) (s : Axis → ℕ) : 0 ≤ coarse B Z ψ s :=
  Finset.sum_nonneg fun φ _ => by split_ifs <;> [exact h φ s; exact le_rfl]

theorem le_coarse {B : AddSubgroup A} {Z : (Directions → A) → (Axis → ℕ) → ℝ} (h : ∀ φ s, 0 ≤ Z φ s) (φ : Directions → A) (s : Axis → ℕ) :
    Z φ s ≤ coarse B Z (red B φ) s := by
  classical
  have := Finset.single_le_sum (f := fun φ' => if red B φ' = red B φ then Z φ' s else 0) (fun φ' _ => by split_ifs <;> [exact h φ' s; exact le_rfl]) (Finset.mem_univ φ)
  simpa [coarse] using this

/-! ## Two facts about sums -/

theorem hasSum_sigma_fin {β E : Type} [Fintype β] [NormedAddCommGroup E] {γ : β → Type} {f : (Σ b, γ b) → E} {a : β → E} (h : ∀ b, HasSum (fun c => f ⟨b, c⟩) (a b)) :
    HasSum f (∑ b, a b) := by
  classical
  have e : f = fun x => ∑ b, (if x.1 = b then f x else 0) := by funext x; simp
  rw [e]
  refine hasSum_sum fun b _ => ?_
  refine (sigma_mk_injective (i := b)).hasSum_iff (fun x hx => ?_) |>.1 ?_
  · rw [if_neg]; rintro rfl; exact hx ⟨x.2, rfl⟩
  · simpa [Function.comp_def] using h b

/-- The sum of a character over a subgroup, shifted. -/
theorem sum_char {G : Type} [AddCommGroup G] (R : AddSubgroup G) [Fintype R] (χ : AddChar G ℂ) (k : G) :
    open Classical in ∑ r : R, χ (k + r) = if ∀ r ∈ R, χ r = 1 then (Fintype.card R : ℂ) * χ k else 0 := by
  classical
  have e := AddChar.sum_eq_ite (χ.compAddMonoidHom R.subtype)
  have c : χ.compAddMonoidHom R.subtype = 0 ↔ ∀ r ∈ R, χ r = 1 := by
    constructor
    · intro h r hr
      have := DFunLike.congr_fun h (⟨r, hr⟩ : R)
      simpa using this
    · intro h
      ext r; simpa using h r r.2
  simp_rw [AddChar.map_add_eq_mul, ← Finset.mul_sum]
  have e' : ∑ r : R, χ r = if ∀ r ∈ R, χ r = 1 then (Fintype.card R : ℂ) else 0 := by
    rw [← if_congr c rfl rfl, ← e]; rfl
  rw [e']
  split_ifs <;> ring

/-! ## The spectral form of the sum -/

section Spec
variable (B : AddSubgroup A) (a : Axis)

/-- The fluxes in `B` through the direction `a`. -/
def thr : AddSubgroup (Directions → A) where
  carrier := {k | (∀ p, ¬ Through a p → k p = 0) ∧ ∀ p, k p ∈ B}
  zero_mem' := ⟨fun _ _ => rfl, fun _ => B.zero_mem⟩
  add_mem' h h' := ⟨fun p hp => by rw [Pi.add_apply, h.1 p hp, h'.1 p hp, add_zero], fun p => B.add_mem (h.2 p) (h'.2 p)⟩
  neg_mem' h := ⟨fun p hp => by rw [Pi.neg_apply, h.1 p hp, neg_zero], fun p => B.neg_mem (h.2 p)⟩

instance : Fintype (thr B a) := Fintype.ofFinite _

instance decThrough (a : Axis) : DecidablePred (Through a) := fun p => by unfold Through; infer_instance

theorem card_planes : Nat.card {p : Directions // Through a p} = 3 := by
  rw [Nat.card_eq_fintype_card]; revert a; decide

theorem card_thr : Fintype.card (thr B a) = Nat.card B ^ 3 := by
  classical
  let e : thr B a ≃ ({p : Directions // Through a p} → B) :=
    { toFun := fun k p => ⟨k.1 p.1, k.2.2 p.1⟩
      invFun := fun f => ⟨fun p => if h : Through a p then (f ⟨p, h⟩ : A) else 0, fun p hp => dif_neg hp, fun p => by dsimp only; split_ifs <;> [exact (f _).2; exact B.zero_mem]⟩
      left_inv := fun k => Subtype.ext (funext fun p => by
        by_cases h : Through a p
        · simp [h]
        · simp [h, k.2.1 p h])
      right_inv := fun f => funext fun p => Subtype.ext (by simp [p.2]) }
  have c3 : Fintype.card {p : Directions // Through a p} = 3 := by rw [← Nat.card_eq_fintype_card]; exact card_planes a
  haveI : Fintype B := Fintype.ofFinite _
  rw [Fintype.card_congr e, Fintype.card_fun, c3, Nat.card_eq_fintype_card]

theorem wgt_quot : wgt A = Fintype.card (thr B a) * wgt (A ⧸ B) := by
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := A ⧸ B)] at this
  unfold wgt
  rw [card_thr, this]; push_cast; ring

/-- A representative of a class. -/
def rep (ψ : Directions → A ⧸ B) : Directions → A := fun p => (ψ p).out
theorem rep_mk (ψ : Directions → A ⧸ B) (p : Directions) : ((rep B ψ p : A) : A ⧸ B) = ψ p := QuotientAddGroup.out_eq' _

/-- The lifts of `ψ` without flux through `a`. -/
abbrev Base (ψ : Directions → A ⧸ B) : Type := {φ : Directions → A // red B φ = ψ ∧ ∀ p, Through a p → φ p = 0}
instance (ψ : Directions → A ⧸ B) : Fintype (Base B a ψ) := Fintype.ofFinite _

theorem onPart_mem {k : Directions → A} (h : ∀ p, k p ∈ B) : onPart a k ∈ thr B a :=
  ⟨fun p hp => by simp [onPart, hp], fun p => by unfold onPart; split_ifs <;> [exact h p; exact B.zero_mem]⟩

/-- A character that does not see `B` is a character of the quotient. -/
def push (χ : AddChar (Directions → A) ℂ) (h : ∀ r ∈ thr B a, χ r = 1) : AddChar (Directions → A ⧸ B) ℂ where
  toFun ψ := χ (onPart a (rep B ψ))
  map_zero_eq_one' := h _ (onPart_mem B a fun p => (QuotientAddGroup.eq_zero_iff _).1 (rep_mk B 0 p))
  map_add_eq_mul' ψ ψ' := by
    have e : onPart a (rep B (ψ + ψ')) = onPart a (rep B ψ) + onPart a (rep B ψ') + onPart a (rep B (ψ + ψ') - (rep B ψ + rep B ψ')) := by
      funext p; simp only [onPart, Pi.add_apply, Pi.sub_apply]; split_ifs <;> abel
    rw [e, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h (onPart a (rep B (ψ + ψ') - (rep B ψ + rep B ψ'))) (onPart_mem B a fun p => ?_), mul_one]
    refine (QuotientAddGroup.eq_zero_iff _).1 ?_
    rw [Pi.sub_apply, Pi.add_apply, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, rep_mk, rep_mk, rep_mk, Pi.add_apply, sub_self]

section Split
variable {ψ κ : Directions → A ⧸ B} (hψ : ∀ p, Through a p → ψ p = 0) (hκ : ∀ p, ¬ Through a p → κ p = 0)
include hκ

theorem split_red (x : Base B a ψ × thr B a) : red B (x.1.1 + (onPart a (rep B κ) + x.2.1)) = ψ + κ := by
  funext p
  have h1 := congrFun x.1.2.1 p
  have h2 := (QuotientAddGroup.eq_zero_iff _).2 (x.2.2.2 p)
  have h3 : ((onPart a (rep B κ) p : A) : A ⧸ B) = κ p := by
    unfold onPart; split_ifs with h
    · exact rep_mk B κ p
    · rw [hκ p h]; rfl
  show ((x.1.1 p + (onPart a (rep B κ) p + x.2.1 p) : A) : A ⧸ B) = ψ p + κ p
  rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, h2, h3, add_zero]
  exact congrArg (· + κ p) h1

include hψ

theorem split_off {φ : Directions → A} (hφ : red B φ = ψ + κ) : red B (offPart a φ) = ψ := funext fun p => by
  show ((offPart a φ p : A) : A ⧸ B) = ψ p
  unfold offPart; split_ifs with h
  · rw [hψ p h]; rfl
  · have := congrFun hφ p
    rw [Pi.add_apply, hκ p h, add_zero] at this; exact this

theorem split_on {φ : Directions → A} (hφ : red B φ = ψ + κ) : onPart a (φ - rep B κ) ∈ thr B a := by
  refine ⟨fun p hp => by simp [onPart, hp], fun p => ?_⟩
  unfold onPart; split_ifs with h
  · refine (QuotientAddGroup.eq_zero_iff _).1 ?_
    have := congrFun hφ p
    rw [Pi.add_apply, hψ p h, zero_add] at this
    rw [Pi.sub_apply, QuotientAddGroup.mk_sub, rep_mk, sub_eq_zero]; exact this
  · exact B.zero_mem

/-- The fluxes over `ψ + κ`: a lift of `ψ` without flux through `a`, and a lift of `κ`. -/
def split : Base B a ψ × thr B a ≃ {φ : Directions → A // red B φ = ψ + κ} where
  toFun x := ⟨x.1.1 + (onPart a (rep B κ) + x.2.1), split_red B a hκ x⟩
  invFun φ := (⟨offPart a φ.1, split_off B a hψ hκ φ.2, fun p hp => by simp [offPart, hp]⟩, ⟨onPart a (φ.1 - rep B κ), split_on B a hψ hκ φ.2⟩)
  left_inv x := by
    have h1 : offPart a (x.1.1 + (onPart a (rep B κ) + x.2.1)) = x.1.1 := funext fun p => by
      by_cases h : Through a p
      · simp [offPart, h, x.1.2.2 p h]
      · simp [offPart, onPart, h, x.2.2.1 p h]
    have h2 : onPart a (x.1.1 + (onPart a (rep B κ) + x.2.1) - rep B κ) = x.2.1 := funext fun p => by
      by_cases h : Through a p
      · simp [onPart, h, x.1.2.2 p h]
      · simp [onPart, h, x.2.2.1 p h]
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  right_inv φ := by
    have h1 : offPart a φ.1 + (onPart a (rep B κ) + onPart a (φ.1 - rep B κ)) = φ.1 := funext fun p => by
      by_cases h : Through a p <;> simp [offPart, onPart, h]
    exact Subtype.ext h1

end Split

theorem coarse_split (Z : (Directions → A) → (Axis → ℕ) → ℝ) {ψ κ : Directions → A ⧸ B} (hψ : ∀ p, Through a p → ψ p = 0) (hκ : ∀ p, ¬ Through a p → κ p = 0) (s : Axis → ℕ) :
    coarse B Z (ψ + κ) s = ∑ φ : Base B a ψ, ∑ r : thr B a, Z (φ.1 + (onPart a (rep B κ) + r.1)) s := by
  classical
  have e : coarse B Z (ψ + κ) s = ∑ φ : {φ : Directions → A // red B φ = ψ + κ}, Z φ.1 s := by
    unfold coarse
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun φ => by simp) fun φ => Z φ s)
  rw [e, ← (split B a hψ hκ).sum_comp, Fintype.sum_prod_type]
  rfl

theorem card_base {ψ : Directions → A ⧸ B} (hψ : ∀ p, Through a p → ψ p = 0) : Fintype.card (Base B a ψ) * Fintype.card (thr B a) ≤ Fintype.card (Directions → A) := by
  classical
  rw [← Fintype.card_prod, Fintype.card_congr (split B a hψ (κ := 0) fun _ _ => rfl)]
  exact Fintype.card_subtype_le _

end Spec

/-- A finite range of positive numbers has a positive lower bound. -/
theorem exists_floor {f : ℕ → ℝ} {lo hi : ℕ} (h : ∀ t, lo ≤ t → t ≤ hi → 0 < f t) : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ t, lo ≤ t → t ≤ hi → m ≤ f t := by
  by_cases e : (Finset.Icc lo hi).Nonempty
  · obtain ⟨t, ht, hm⟩ := Finset.exists_min_image _ f e
    rw [Finset.mem_Icc] at ht
    exact ⟨min (f t) 1, lt_min (h t ht.1 ht.2) one_pos, min_le_right _ _, fun u h1 h2 => (min_le_left _ _).trans (hm u (Finset.mem_Icc.2 ⟨h1, h2⟩))⟩
  · exact ⟨1, one_pos, le_rfl, fun t h1 h2 => absurd ⟨t, Finset.mem_Icc.2 ⟨h1, h2⟩⟩ e⟩

set_option maxHeartbeats 1000000 in
/-- **Summing over a subgroup keeps the structure.** The error grows by the number of fluxes, at most. -/
theorem Twisted.coarse {Z : (Directions → A) → (Axis → ℕ) → ℝ} {ε ε' : ℝ} {lo hi : ℕ} (h : Twisted Z ε lo hi) (ε0 : 0 ≤ ε) (l2 : 2 ≤ lo) (B : AddSubgroup A)
    (hε : Fintype.card (Directions → A) * ε < ε') (sy : ∀ (τ : Equiv.Perm Axis) (s : Axis → ℕ), coarse B Z 0 (s ∘ τ) = coarse B Z 0 s) : Twisted (coarse B Z) ε' lo hi where
  nonneg := coarse_nonneg h.nonneg
  pos s hs := (h.pos s hs).trans_le (le_coarse h.nonneg 0 s)
  symm := sy
  spec a ψ s hψ hs := by
    classical
    have z0 : ∀ s', Z 0 s' ≤ Neutral.coarse B Z 0 s' := fun s' => le_coarse h.nonneg 0 s'
    have w0 := wgt_pos (A := A)
    have w1 := wgt_pos (A := A ⧸ B)
    have wq := wgt_quot B a
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Fintype.card (thr B a) := ⟨_, rfl⟩
    have R0 : 0 < R := by rw [hR]; exact_mod_cast Fintype.card_pos
    rw [← hR] at wq
    have hs' : ∀ t, lo ≤ t → t ≤ hi → ∀ i, lo ≤ update s a t i ∧ update s a t i ≤ hi := fun t t1 t2 i => by
      by_cases hi' : i = a
      · subst hi'; simpa using ⟨t1, t2⟩
      · simpa [update_of_ne hi'] using hs i
    obtain ⟨ν, ν0, ν1, νm⟩ := exists_floor (lo := lo) (hi := hi) (f := fun t => (ε' - Fintype.card (Directions → A) * ε) * (wgt (A ⧸ B) * Z 0 (update s a t))) fun t t1 t2 =>
      mul_pos (sub_pos.2 hε) (mul_pos w1 (h.pos _ (hs' t t1 t2)))
    choose ι μ j0 χ m0 top mp sm cl using fun φ : Base B a ψ => h.spec a φ.1 s φ.2.2 hs
    let S : ∀ φ, Set (ι φ) := fun φ => {i | ∀ r ∈ thr B a, χ φ i r = 1}
    let J := Unit ⊕ Σ φ : Base B a ψ, S φ
    let M : J → ℝ := Sum.elim (fun _ => ν) fun x => μ x.1 x.2.1
    let X : J → AddChar (Directions → A ⧸ B) ℂ := Sum.elim (fun _ => 1) fun x => push B a (χ x.1 x.2.1) x.2.2
    have M0 : ∀ j, 0 ≤ M j := by rintro (_ | x); exacts [ν0.le, m0 _ _]
    have SM : ∀ t, 2 ≤ t → Summable fun j => M j ^ t := fun t ht => by
      refine ((hasSum_fintype _).sum (hasSum_sigma_fin fun φ => ((sm φ t ht).subtype (S φ)).hasSum)).summable
    obtain ⟨j, tj, pj⟩ := exists_top M0 two_ne_zero (SM 2 le_rfl) ((SM 2 le_rfl).tsum_pos (fun j => pow_nonneg (M0 j) 2) (Sum.inl ()) (pow_pos ν0 2))
    refine ⟨J, M, j, X, M0, tj, pj, SM, fun κ hκ t t1 t2 => ?_⟩
    have Z0 := h.pos _ (hs' t t1 t2)
    obtain ⟨z, hz⟩ : ∃ z, z = Z 0 (update s a t) := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = onPart a (rep B κ) := ⟨_, rfl⟩
    have thrk : ∀ r : thr B a, ∀ p, ¬ Through a p → (k + r.1) p = 0 := fun r p hp => by rw [hk, Pi.add_apply, r.2.1 p hp]; simp [onPart, hp]
    have ht : 2 ≤ t := l2.trans t1
    -- one lift
    have one : ∀ φ : Base B a ψ, HasSum (fun i : S φ => push B a (χ φ i) i.2 κ * ((μ φ i ^ t : ℝ) : ℂ))
        ((R : ℂ)⁻¹ * ∑ r : thr B a, ∑' i, χ φ i (k + r.1) * ((μ φ i ^ t : ℝ) : ℂ)) := fun φ => by
      have sc : ∀ r : thr B a, Summable fun i => χ φ i (k + r.1) * ((μ φ i ^ t : ℝ) : ℂ) := fun r =>
        Summable.of_norm ((sm φ t ht).congr fun i => by
          rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (m0 φ i) t)])
      have a1 := (hasSum_sum fun (r : thr B a) (_ : r ∈ Finset.univ) => (sc r).hasSum).mul_left (R : ℂ)⁻¹
      have a2 : (fun i => (R : ℂ)⁻¹ * ∑ r : thr B a, χ φ i (k + r.1) * ((μ φ i ^ t : ℝ) : ℂ)) = (S φ).indicator fun i => χ φ i k * ((μ φ i ^ t : ℝ) : ℂ) := by
        funext i
        rw [← Finset.sum_mul, sum_char]
        have Rc : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
        by_cases hi : i ∈ S φ
        · rw [Set.indicator_of_mem hi, if_pos (show ∀ r ∈ thr B a, χ φ i r = 1 from hi), hR]
          rw [hR] at Rc; push_cast at Rc ⊢; field_simp
        · rw [Set.indicator_of_notMem hi, if_neg (show ¬ ∀ r ∈ thr B a, χ φ i r = 1 from hi)]; ring
      rw [a2] at a1
      have := hasSum_subtype_iff_indicator.2 a1
      rw [hk] at this ⊢
      exact this
    have all : HasSum (fun j => X j κ * ((M j ^ t : ℝ) : ℂ)) (((ν ^ t : ℝ) : ℂ) + ∑ φ : Base B a ψ, (R : ℂ)⁻¹ * ∑ r : thr B a, ∑' i, χ φ i (k + r.1) * ((μ φ i ^ t : ℝ) : ℂ)) := by
      have u : HasSum (fun _ : Unit => (1 : ℂ) * ((ν ^ t : ℝ) : ℂ)) ((ν ^ t : ℝ) : ℂ) := by simp only [one_mul]; exact hasSum_unique fun _ : Unit => ((ν ^ t : ℝ) : ℂ)
      exact HasSum.sum u (hasSum_sigma_fin one)
    rw [all.tsum_eq, coarse_split B a Z hψ hκ, ← hk]
    have lhs : ((wgt (A ⧸ B) * ∑ φ : Base B a ψ, ∑ r : thr B a, Z (φ.1 + (k + r.1)) (update s a t) : ℝ) : ℂ) =
        ∑ φ : Base B a ψ, (R : ℂ)⁻¹ * ∑ r : thr B a, ((wgt A * Z (φ.1 + (k + r.1)) (update s a t) : ℝ) : ℂ) := by
      have Rc : (R : ℂ) ≠ 0 := by exact_mod_cast R0.ne'
      rw [wq]; push_cast
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun r _ => ?_
      field_simp
    rw [lhs, show ∀ x y w : ℂ, x - (y + w) = (x - w) - y from fun x y w => by ring, ← Finset.sum_sub_distrib]
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
    have nR : ‖(R : ℂ)⁻¹‖ = R⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg R0.le]
    have b1 : ∀ φ : Base B a ψ, ‖(R : ℂ)⁻¹ * ∑ r : thr B a, (((wgt A * Z (φ.1 + (k + r.1)) (update s a t) : ℝ) : ℂ) - ∑' i, χ φ i (k + r.1) * ((μ φ i ^ t : ℝ) : ℂ))‖ ≤ ε * (wgt A * z) := fun φ => by
      rw [norm_mul, nR, inv_mul_le_iff₀ R0]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ => cl φ (k + r.1) (thrk r) t t1 t2).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hR, hz]
    have b2 : ‖((ν ^ t : ℝ) : ℂ)‖ ≤ (ε' - Fintype.card (Directions → A) * ε) * (wgt (A ⧸ B) * z) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ν0.le t), hz]
      exact (pow_le_of_le_one ν0.le ν1 (by omega)).trans (νm t t1 t2)
    have b3 : (Fintype.card (Base B a ψ) : ℝ) * R ≤ Fintype.card (Directions → A) := by rw [hR]; exact_mod_cast card_base B a hψ
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun φ _ => b1 φ)) b2).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, wq]
    have z1 : z ≤ Neutral.coarse B Z 0 (update s a t) := hz ▸ z0 _
    have z2 : 0 ≤ ε * (wgt (A ⧸ B) * z) := by rw [hz]; positivity
    have b4 := mul_le_mul_of_nonneg_right b3 z2
    have ε1 : 0 ≤ ε' := (by positivity : (0 : ℝ) ≤ Fintype.card (Directions → A) * ε).trans hε.le
    have b5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z1 w1.le) ε1
    linarith

/-! ## Permutations of the axes -/

/-- **A permutation of the axes permutes the classes**, up to the signs of the fluxes. -/
def Covariant (Z : (Directions → A) → (Axis → ℕ) → ℝ) : Prop :=
  ∀ (τ : Equiv.Perm Axis) (s : Axis → ℕ), ∃ e : (Directions → A) → (Directions → A), Injective e ∧ (∀ φ p, ∃ q, e φ p = φ q ∨ e φ p = -φ q) ∧ ∀ φ, Z (e φ) (s ∘ τ) = Z φ s

/-- The sum over a subgroup is symmetric in the four sides. -/
theorem Covariant.symm {Z : (Directions → A) → (Axis → ℕ) → ℝ} (h : Covariant Z) (B : AddSubgroup A) (τ : Equiv.Perm Axis) (s : Axis → ℕ) :
    coarse B Z 0 (s ∘ τ) = coarse B Z 0 s := by
  classical
  obtain ⟨e, inj, he, hZ⟩ := h τ s
  unfold coarse
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have im : (Finset.univ.filter fun φ => red B φ = 0).image e = Finset.univ.filter fun φ => red B φ = 0 := by
    refine Finset.eq_of_subset_of_card_le (fun φ hφ => ?_) (Finset.card_image_of_injective _ inj).ge
    obtain ⟨φ₁, h₁, rfl⟩ := Finset.mem_image.1 hφ
    have m := red_eq_zero.1 (Finset.mem_filter.1 h₁).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, red_eq_zero.2 fun p => ?_⟩
    obtain ⟨q, hq⟩ := he φ₁ p
    rcases hq with hq | hq <;> rw [hq]
    exacts [m q, B.neg_mem (m q)]
  conv_lhs => rw [← im]
  rw [Finset.sum_image inj.injOn]
  exact Finset.sum_congr rfl fun φ _ => hZ φ

/-! ## The two ends -/

theorem wgt_bot : wgt (A ⧸ (⊥ : AddSubgroup A)) = wgt A := by
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (⊥ : AddSubgroup A)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := A ⧸ (⊥ : AddSubgroup A)), AddSubgroup.card_bot, mul_one] at this
  unfold wgt; rw [this]

theorem wgt_top : wgt (A ⧸ (⊤ : AddSubgroup A)) = 1 := by
  have : Fintype.card (A ⧸ (⊤ : AddSubgroup A)) = 1 := by
    rw [← Nat.card_eq_fintype_card]; exact AddSubgroup.index_top
  unfold wgt; rw [this]; norm_num

/-- For `B = 0` the test is the one of `CoverSeedGap.lean`. -/
theorem zeroClass_bot (Z : (Directions → A) → (Axis → ℕ) → ℝ) : zeroClass (coarse (⊥ : AddSubgroup A) Z) = zeroClass Z := by
  classical
  funext t b c d
  unfold zeroClass
  rw [wgt_bot]
  congr 1
  unfold coarse
  rw [Finset.sum_eq_single 0]
  · rw [if_pos]; funext p; rfl
  · intro φ _ hφ
    rw [if_neg fun h => hφ (funext fun p => red_eq_zero.1 h p)]
  · simp

/-- For `B = A` the test uses the sum of all classes, with the weight one. -/
theorem zeroClass_top (Z : (Directions → A) → (Axis → ℕ) → ℝ) (t b c d : ℕ) : zeroClass (coarse (⊤ : AddSubgroup A) Z) t b c d = ∑ φ, Z φ ![t, b, c, d] := by
  classical
  unfold zeroClass coarse
  rw [wgt_top, one_mul]
  exact Finset.sum_congr rfl fun φ _ => if_pos (red_eq_zero.2 fun p => AddSubgroup.mem_top _)

end YangMills.CoverSeed.Neutral

#print axioms YangMills.CoverSeed.Neutral.Twisted.coarse
#print axioms YangMills.CoverSeed.Neutral.Covariant.symm
#print axioms YangMills.CoverSeed.Neutral.zeroClass_bot
