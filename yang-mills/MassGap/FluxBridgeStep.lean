import MassGap.FluxBridgeLift

/-! # The strip rule

* `sec`: a Borel section of the cover;
* `smag`, `sele`: the magnetic flux of a slice and the electric flux of a step, for the group itself, with the lift `sec`;
* `sele_refl`: the electric flux of a step is unchanged under reflection, for all configurations;
* `class_of_good`: on a good configuration the fluxes of the steps add up to the class, and the magnetic flux is that of any slice;
* `SameMag`: the configurations with one magnetic flux in all slices. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge
open MeasureTheory Function Finset Cochain
open YangMills.LocalBox (DoubleCover)
open YangMills.FluxReach (SU quat_mul quat_one quat_inj quat_inv_mul sg quat_sg)
open YangMills.FluxSeed (liftPlaq classSet wrong Short)
open YangMills.BoxBridge
open scoped Quaternion

variable {g : GaugeGroup}

/-! ## Finite data -/

/-- Finite data given by measurable events. -/
theorem measurableSet_data {Y Q : Type*} [MeasurableSpace Y] [Finite Q] {D : Y → Set Q} (h : ∀ q, MeasurableSet {y | q ∈ D y}) (P : Set Q → Prop) :
    MeasurableSet {y | P (D y)} := by
  have : {y | P (D y)} = ⋃ (X : Set Q) (_ : P X), ⋂ q, {y | q ∈ D y ↔ q ∈ X} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun hy => ⟨D y, hy, fun _ => Iff.rfl⟩, fun ⟨X, hX, e⟩ => by rwa [show D y = X from Set.ext e]⟩
  rw [this]
  refine MeasurableSet.iUnion fun X => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q => ?_
  by_cases hq : q ∈ X
  · simpa only [hq, iff_true] using h q
  · simp only [hq, iff_false]; exact (h q).compl

theorem measurable_data {Y Q : Type*} [MeasurableSpace Y] [Finite Q] {D : Y → Set Q} (h : ∀ q, MeasurableSet {y | q ∈ D y}) (F : Set Q → ℝ) :
    Measurable fun y => F (D y) := fun T _ => measurableSet_data h fun X => F X ∈ T

/-! ## A Borel section -/

instance : CompactSpace SU := compactSpace_image Sanity.SU2

/-- The first coordinate that is not zero is positive. -/
def Up (q : ℍ) : Prop := 0 < q.re ∨ q.re = 0 ∧ (0 < q.imI ∨ q.imI = 0 ∧ (0 < q.imJ ∨ q.imJ = 0 ∧ 0 < q.imK))

theorem up_or {q : ℍ} (h : q ≠ 0) : Up q ∨ Up (-q) := by
  unfold Up
  simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, neg_pos, neg_eq_zero]
  rcases lt_trichotomy q.re 0 with a | a | a
  · exact Or.inr (Or.inl a)
  · rcases lt_trichotomy q.imI 0 with b | b | b
    · exact Or.inr (Or.inr ⟨a, Or.inl b⟩)
    · rcases lt_trichotomy q.imJ 0 with c | c | c
      · exact Or.inr (Or.inr ⟨a, Or.inr ⟨b, Or.inl c⟩⟩)
      · rcases lt_trichotomy q.imK 0 with e | e | e
        · exact Or.inr (Or.inr ⟨a, Or.inr ⟨b, Or.inr ⟨c, e⟩⟩⟩)
        · exact absurd (Quaternion.ext (a := q) (b := 0) a b c e) h
        · exact Or.inl (Or.inr ⟨a, Or.inr ⟨b, Or.inr ⟨c, e⟩⟩⟩)
      · exact Or.inl (Or.inr ⟨a, Or.inr ⟨b, Or.inl c⟩⟩)
    · exact Or.inl (Or.inr ⟨a, Or.inl b⟩)
  · exact Or.inl (Or.inl a)

theorem not_up_both {q : ℍ} (h : Up q) (h' : Up (-q)) : False := by
  unfold Up at *
  simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, neg_pos, neg_eq_zero] at h'
  rcases h with a | ⟨a, b | ⟨b, c | ⟨c, e⟩⟩⟩ <;> rcases h' with a' | ⟨a', b' | ⟨b', c' | ⟨c', e'⟩⟩⟩ <;> linarith

/-- The upper half of `SU(2)`. -/
def Upper : Set SU := {w | Up (FluxReach.quat w)}

theorem measurable_coord : Measurable (fun w : SU => (FluxReach.quat w).re) ∧ Measurable (fun w : SU => (FluxReach.quat w).imI) ∧
    Measurable (fun w : SU => (FluxReach.quat w).imJ) ∧ Measurable (fun w : SU => (FluxReach.quat w).imK) :=
  ⟨(Quaternion.continuous_re.comp FluxReach.continuous_quat).measurable, (Quaternion.continuous_imI.comp FluxReach.continuous_quat).measurable,
    (Quaternion.continuous_imJ.comp FluxReach.continuous_quat).measurable, (Quaternion.continuous_imK.comp FluxReach.continuous_quat).measurable⟩

theorem measurableSet_upper : MeasurableSet Upper := by
  obtain ⟨a, b, c, e⟩ := measurable_coord
  have p : ∀ {f : SU → ℝ}, Measurable f → MeasurableSet {w | 0 < f w} := fun h => measurableSet_lt measurable_const h
  have z : ∀ {f : SU → ℝ}, Measurable f → MeasurableSet {w | f w = 0} := fun h => measurableSet_eq_fun h measurable_const
  exact (p a).union ((z a).inter ((p b).union ((z b).inter ((p c).union ((z c).inter (p e))))))

theorem exists_upper (κ : DoubleCover g) (x : g.image) : ∃ w ∈ Upper, κ.π w = x := by
  obtain ⟨w, rfl⟩ := κ.surj x
  have h0 : FluxReach.quat w ≠ 0 := fun h => by have := FluxReach.norm_quat w; rw [h, norm_zero] at this; exact zero_ne_one this
  rcases up_or h0 with h | h
  · exact ⟨w, h, rfl⟩
  · refine ⟨sg 1 * w, ?_, by rw [map_mul, pi_sg, one_mul]⟩
    show Up _
    rw [quat_mul, quat_sg, if_neg one_ne_zero, neg_one_mul]; exact h

/-- **A Borel section of the cover.** -/
def sec (κ : DoubleCover g) (x : g.image) : SU := (exists_upper κ x).choose
theorem sec_up (κ : DoubleCover g) (x : g.image) : sec κ x ∈ Upper := (exists_upper κ x).choose_spec.1
theorem pi_sec (κ : DoubleCover g) (x : g.image) : κ.π (sec κ x) = x := (exists_upper κ x).choose_spec.2

theorem sec_unique (κ : DoubleCover g) {w : SU} (h : w ∈ Upper) : sec κ (κ.π w) = w := by
  obtain ⟨z, hz⟩ := pi_eq κ (pi_sec κ (κ.π w))
  rcases two_cases z with rfl | rfl
  · have h1 : sg 0 = 1 := by simp [sg]
    rw [h1, one_mul] at hz; exact hz.symm
  · have h1 := sec_up κ (κ.π w)
    have h2 : Up (FluxReach.quat w) := h
    rw [hz, quat_mul, quat_sg, if_neg one_ne_zero, neg_one_mul] at h2
    exact (not_up_both h1 h2).elim

instance (h : GaugeGroup) : StandardBorelSpace h.image := by
  haveI : PolishSpace (Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) ℂ) := inferInstanceAs (PolishSpace (Fin (h.n + 1) → Fin (h.n + 1) → ℂ))
  have hc : IsClosed ((Matrix.unitaryGroup (Fin (h.n + 1)) ℂ : Submonoid _) : Set (Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) ℂ)) := by
    have e : ((Matrix.unitaryGroup (Fin (h.n + 1)) ℂ : Submonoid _) : Set (Matrix (Fin (h.n + 1)) (Fin (h.n + 1)) ℂ)) = {A | A * star A = 1} := by
      ext A; exact Matrix.mem_unitaryGroup_iff
    rw [e]; exact isClosed_eq (by fun_prop) continuous_const
  haveI : PolishSpace (UnitaryRepresentation h.n) := hc.polishSpace
  haveI : PolishSpace h.image := h.imageClosed.polishSpace
  infer_instance

theorem measurable_sec (κ : DoubleCover g) : Measurable (sec κ) := fun T hT => by
  have : sec κ ⁻¹' T = κ.π '' (Upper ∩ T) := by
    ext x
    refine ⟨fun h => ⟨sec κ x, ⟨sec_up κ x, h⟩, pi_sec κ x⟩, ?_⟩
    rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    show sec κ _ ∈ T
    rwa [sec_unique κ h1]
  rw [this]
  refine (measurableSet_upper.inter hT).image_of_measurable_injOn κ.continuous.measurable fun w hw w' hw' e => ?_
  rw [← sec_unique κ hw.1, e, sec_unique κ hw'.1]

/-- **`classSet` is a Borel set.** -/
theorem measurableSet_classSet {L : Axis → ℕ+} (κ : DoubleCover g) (r : ℕ) (φ : Directions → ZMod 2) :
    MeasurableSet (classSet (L := L) κ r φ) := by
  have : classSet (L := L) κ r φ = ⋃ τ : C4 L, {U | Short r (wrong φ (tw τ fun e => sec κ (U e)))} := by
    ext U
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, h⟩
      obtain ⟨τ, -, rfl⟩ := exists_tw κ (u := fun e => sec κ (U e)) (u' := u) fun e => (pi_sec κ _).trans (hu e).symm
      exact ⟨τ, h⟩
    · rintro ⟨τ, h⟩
      exact ⟨_, fun e => (pi_tw κ τ _ e).trans (pi_sec κ _), h⟩
  rw [this]
  haveI : Finite (C4 L) := by unfold C4 Co; infer_instance
  refine MeasurableSet.iUnion fun τ => measurableSet_data (fun p => ?_) _
  have hu : ∀ e, Measurable fun U : BoxConfiguration g L => tw τ (fun e => sec κ (U e)) e := fun e =>
    ((measurable_sec κ).comp (measurable_pi_apply e)).const_mul _
  have hp : Measurable fun U : BoxConfiguration g L => (FluxReach.quat (liftPlaq (tw τ fun e => sec κ (U e)) p)).re :=
    measurable_coord.1.comp ((hu _).mul ((hu _).mul ((hu _).inv.mul (hu _).inv)))
  obtain ⟨x, q⟩ := p
  simp only [mem_wrong]
  split_ifs
  · exact measurableSet_le hp measurable_const
  · exact measurableSet_le measurable_const hp

/-! ## Signs of slices and steps -/

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]

/-- Lifted slices and links. -/
abbrev Ls (m : Fin 3 → ℕ) := Pt m × Fin 3 → SU
abbrev Lt (m : Fin 3 → ℕ) := Pt m → SU

/-- The plaquettes of a slice with negative trace. -/
def sgS (A : Ls m) : Set (Pt m × Fin 3 × Fin 3) :=
  {q | (FluxReach.quat (A (q.1, q.2.1) * (A (sh q.1 q.2.1, q.2.2) * ((A (sh q.1 q.2.2, q.2.1))⁻¹ * (A (q.1, q.2.2))⁻¹)))).re < 0}
/-- The plaquettes of a step with negative trace. -/
def sgT (A : Ls m) (w : Lt m) (B : Ls m) : Set (Pt m × Fin 3) :=
  {q | (FluxReach.quat (w q.1 * (B q * ((w (sh q.1 q.2))⁻¹ * (A q)⁻¹)))).re < 0}

open Classical in
/-- The cochain of a slice. -/
def cS (E : Set (Pt m × Fin 3 × Fin 3)) : Co m := fun y X => if ∃ k l, k < l ∧ X = {k, l} ∧ (y, k, l) ∈ E then 1 else 0
open Classical in
/-- The cochain of a step. -/
def cT (E : Set (Pt m × Fin 3)) : Co m := fun y X => if ∃ k, X = {k} ∧ (y, k) ∈ E then 1 else 0

theorem re_inv (w : SU) : (FluxReach.quat w⁻¹).re = (FluxReach.quat w).re := by
  have h := FluxReach.quat_inv_sub w
  have key : ∀ v : SU, ‖FluxReach.quat v - 1‖ * ‖FluxReach.quat v - 1‖ = 2 - 2 * (FluxReach.quat v).re := fun v => by
    have h1 := FluxReach.norm_quat v
    have h2 := Quaternion.normSq_eq_norm_mul_self (FluxReach.quat v)
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    rw [h1, Quaternion.normSq_def'] at h2
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
    linarith
  have a := key w; have b := key w⁻¹
  rw [h.1, a] at b; linarith

theorem sgT_inv (A : Ls m) (w : Lt m) (B : Ls m) : sgT B (fun y => (w y)⁻¹) A = sgT A w B := by
  ext ⟨y, k⟩
  show (FluxReach.quat _).re < 0 ↔ (FluxReach.quat _).re < 0
  have key : ∀ v v' : SU, (FluxReach.quat (v * v')).re = (FluxReach.quat (v' * v)).re := fun v v' => by
    rw [quat_mul, quat_mul, Quaternion.re_mul, Quaternion.re_mul]; ring
  have e : (w y)⁻¹ * (A (y, k) * ((w (sh y k))⁻¹⁻¹ * (B (y, k))⁻¹)) = (w y)⁻¹ * (B (y, k) * ((w (sh y k))⁻¹ * (A (y, k))⁻¹))⁻¹ := by group
  dsimp only
  rw [e, key, ← mul_inv_rev, re_inv]

variable {L : Axis → ℕ+}

/-- The slice of a lift. -/
def su (a : Axis) (u : Lf L) (t : ZMod (L a).val) : Ls (Sd (fun i => (L i).val) a) := fun e => u (ins (n := fun i => (L i).val) a t e.1, a.succAbove e.2)
/-- The time links of a lift. -/
def wu (a : Axis) (u : Lf L) (t : ZMod (L a).val) : Lt (Sd (fun i => (L i).val) a) := fun y => u (ins (n := fun i => (L i).val) a t y, a)

theorem pair_of_card {X : Finset (Fin 3)} (h : #X = 2) : ∃ k l, k < l ∧ X = {k, l} := by revert X; decide

theorem pair_uniq : ∀ k l k' l' : Fin 3, k < l → k' < l' → ({k, l} : Finset (Fin 3)) = {k', l'} → k = k' ∧ l = l' := by decide

theorem sl_sgn (a : Axis) (u : Lf L) (t : ZMod (L a).val) : sl a (sgn u) t = cS (sgS (su a u t)) := by
  funext y X
  by_cases hX : #X = 2
  · obtain ⟨k, l, hkl, rfl⟩ := pair_of_card hX
    have e1 : up a {k, l} = {a.succAbove k, a.succAbove l} := by rw [up, map_insert, map_singleton]; rfl
    have e2 := sgn_pair u (ins (n := fun i => (L i).val) a t y) ⟨(a.succAbove k, a.succAbove l), Fin.succAbove_lt_succAbove_iff.2 hkl⟩
    show sgn u _ (up a {k, l}) = _
    rw [e1]
    refine e2.trans ?_
    unfold cS
    have e3 : (∃ k' l', k' < l' ∧ ({k, l} : Finset (Fin 3)) = {k', l'} ∧ (y, k', l') ∈ sgS (su a u t)) ↔ (y, k, l) ∈ sgS (su a u t) := by
      refine ⟨fun ⟨k', l', h, h', h''⟩ => ?_, fun h => ⟨k, l, hkl, rfl, h⟩⟩
      have : k = k' ∧ l = l' := pair_uniq _ _ _ _ hkl h h'
      rw [this.1, this.2]; exact h''
    have e4 : (y, k, l) ∈ sgS (su a u t) ↔ (FluxReach.quat (liftPlaq u (ins (n := fun i => (L i).val) a t y,
        ⟨(a.succAbove k, a.succAbove l), Fin.succAbove_lt_succAbove_iff.2 hkl⟩))).re < 0 := by
      unfold sgS su liftPlaq
      simp only [Set.mem_setOf_eq, ← sh_ins, sh_eq]
    simp only [e3, e4]
  · have h1 : sl a (sgn u) t y X = 0 := by
      by_contra h; exact hX (by exact_mod_cast sl_deg (sgn_deg u) t y X h)
    rw [h1]
    refine (if_neg ?_).symm
    rintro ⟨k, l, h, rfl, -⟩
    exact hX (card_pair h.ne)

theorem st_sgn (a : Axis) (u : Lf L) (t : ZMod (L a).val) : st a (sgn u) t = cT (sgT (su a u t) (wu a u t) (su a u (t + 1))) := by
  funext y X
  by_cases hX : #X = 1
  · obtain ⟨k, rfl⟩ := card_eq_one.1 hX
    have e1 : insert a (up a {k}) = {a, a.succAbove k} := by rw [up, map_singleton]; rfl
    have e3 : (∃ k', ({k} : Finset (Fin 3)) = {k'} ∧ (y, k') ∈ sgT (su a u t) (wu a u t) (su a u (t + 1))) ↔
        (y, k) ∈ sgT (su a u t) (wu a u t) (su a u (t + 1)) :=
      ⟨fun ⟨k', h, h'⟩ => by rwa [singleton_injective h], fun h => ⟨k, rfl, h⟩⟩
    have e4 : (y, k) ∈ sgT (su a u t) (wu a u t) (su a u (t + 1)) ↔
        (FluxReach.quat (u (ins (n := fun i => (L i).val) a t y, a) * (u (ins (n := fun i => (L i).val) a t y + Pi.single a 1, a.succAbove k) *
          ((u (ins (n := fun i => (L i).val) a t y + Pi.single (a.succAbove k) 1, a))⁻¹ * (u (ins (n := fun i => (L i).val) a t y, a.succAbove k))⁻¹)))).re < 0 := by
      unfold sgT su wu
      simp only [Set.mem_setOf_eq, ← sh_ins, ← sh_ins_time, sh_eq]
    show sgn u _ (insert a (up a {k})) = _
    unfold cT
    rw [e1]; simp only [e3, e4]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne a k) with h | h
    · rw [pair_comm]
      refine (sgn_pair u _ ⟨(a.succAbove k, a), h⟩).trans ?_
      rw [← re_inv]
      simp only [liftPlaq, mul_inv_rev, inv_inv, mul_assoc]
    · exact sgn_pair u _ ⟨(a, a.succAbove k), h⟩
  · have h1 : st a (sgn u) t y X = 0 := by
      by_contra h; exact hX (by have := st_deg (sgn_deg u) t y X h; omega)
    rw [h1]
    refine (if_neg ?_).symm
    rintro ⟨k, rfl, -⟩
    exact hX (card_singleton k)

/-! ## The rule -/

/-- A slice. -/
abbrev Sc (g : GaugeGroup) (m : Fin 3 → ℕ) := Pt m × Fin 3 → g.image
/-- The time links of a step. -/
abbrev Tc (g : GaugeGroup) (m : Fin 3 → ℕ) := Pt m → g.image

/-- The slice at time `s` along the axis `a`. -/
def slc (a : Axis) (U : BoxConfiguration g L) (s : ZMod (L a).val) : Sc g (Sd (fun i => (L i).val) a) :=
  fun e => U (ins (n := fun i => (L i).val) a s e.1, a.succAbove e.2)
/-- The links from time `s` to `s + 1`. -/
def lnk (a : Axis) (U : BoxConfiguration g L) (s : ZMod (L a).val) : Tc g (Sd (fun i => (L i).val) a) :=
  fun y => U (ins (n := fun i => (L i).val) a s y, a)

/-- **The magnetic flux of a slice**; `i` stands for the plane without `i`. -/
def smag (κ : DoubleCover g) (ρ : ℕ) (A : Sc g m) : Fin 3 → ZMod 2 := fun i => mag ρ (cS (sgS fun e => sec κ (A e))) (univ.erase i)

/-- The electric flux of a step, with the lift `sec`. -/
def ele0 (κ : DoubleCover g) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → ZMod 2 :=
  ele ρ ρ' (cS (sgS fun e => sec κ (A e))) (cT (sgT (fun e => sec κ (A e)) (fun y => sec κ (W y)) fun e => sec κ (B e))) (cS (sgS fun e => sec κ (B e)))

open Classical in
/-- **The electric flux of a step**; `k` stands for the plane of time and `k`. It is zero if the two directions of time do not agree. -/
def sele (κ : DoubleCover g) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → ZMod 2 :=
  if ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = ele0 κ ρ ρ' A W B then ele0 κ ρ ρ' A W B else 0

/-- **The rule does not change under reflection.** -/
theorem sele_refl (κ : DoubleCover g) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) :
    sele κ ρ ρ' B (fun y => (W y)⁻¹) A = sele κ ρ ρ' A W B := by
  unfold sele
  simp only [inv_inv]
  by_cases h : ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = ele0 κ ρ ρ' A W B
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg fun h' => h h'.symm, if_neg h]

theorem ele0_refl (κ : DoubleCover g) (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) :
    ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = ele ρ ρ' (cS (sgS fun e => sec κ (A e)))
      (cT (sgT (fun e => sec κ (A e)) (fun y => (sec κ (W y)⁻¹)⁻¹) fun e => sec κ (B e))) (cS (sgS fun e => sec κ (B e))) := by
  unfold ele0
  rw [ele_symm, ← sgT_inv]

/-! ## Measurability -/

theorem measurableSet_sgS (κ : DoubleCover g) (q : Pt m × Fin 3 × Fin 3) : MeasurableSet {A : Sc g m | q ∈ sgS fun e => sec κ (A e)} := by
  have hu : ∀ e, Measurable fun A : Sc g m => sec κ (A e) := fun e => (measurable_sec κ).comp (measurable_pi_apply e)
  exact measurableSet_lt (measurable_coord.1.comp ((hu _).mul ((hu _).mul ((hu _).inv.mul (hu _).inv)))) measurable_const

theorem measurableSet_sgT (κ : DoubleCover g) (q : Pt m × Fin 3) :
    MeasurableSet {x : Sc g m × Tc g m × Sc g m | q ∈ sgT (fun e => sec κ (x.1 e)) (fun y => sec κ (x.2.1 y)) fun e => sec κ (x.2.2 e)} := by
  have h1 : ∀ e, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.1 e) := fun e => (measurable_sec κ).comp ((measurable_pi_apply e).comp measurable_fst)
  have h2 : ∀ y, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.2.1 y) := fun y =>
    (measurable_sec κ).comp ((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd))
  have h3 : ∀ e, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.2.2 e) := fun e =>
    (measurable_sec κ).comp ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))
  exact measurableSet_lt (measurable_coord.1.comp ((h2 _).mul ((h3 _).mul ((h2 _).inv.mul (h1 _).inv)))) measurable_const

theorem measurableSet_smag (κ : DoubleCover g) (ρ : ℕ) (v : Fin 3 → ZMod 2) : MeasurableSet {A : Sc g m | smag κ ρ A = v} :=
  measurableSet_data (D := fun A : Sc g m => sgS fun e => sec κ (A e)) (measurableSet_sgS κ) fun E => (fun i => mag ρ (cS E) (univ.erase i)) = v

theorem measurableSet_ele0 (κ : DoubleCover g) (ρ ρ' : ℕ) (v : Fin 3 → ZMod 2) :
    MeasurableSet {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
  refine measurableSet_data (Q := (Pt m × Fin 3 × Fin 3) ⊕ (Pt m × Fin 3) ⊕ (Pt m × Fin 3 × Fin 3))
    (D := fun x : Sc g m × Tc g m × Sc g m => {q | Sum.elim (· ∈ sgS fun e => sec κ (x.1 e))
      (Sum.elim (· ∈ sgT (fun e => sec κ (x.1 e)) (fun y => sec κ (x.2.1 y)) fun e => sec κ (x.2.2 e)) (· ∈ sgS fun e => sec κ (x.2.2 e))) q})
    (fun q => ?_) fun E => ele ρ ρ' (cS {q | Sum.inl q ∈ E}) (cT {q | Sum.inr (Sum.inl q) ∈ E}) (cS {q | Sum.inr (Sum.inr q) ∈ E}) = v
  rcases q with q | q | q
  · exact measurable_fst (measurableSet_sgS κ q)
  · exact measurableSet_sgT κ q
  · exact (measurable_snd.comp measurable_snd) (measurableSet_sgS κ q)

/-- **The rule is a Borel function.** -/
theorem measurableSet_sele (κ : DoubleCover g) (ρ ρ' : ℕ) (v : Fin 3 → ZMod 2) :
    MeasurableSet {x : Sc g m × Tc g m × Sc g m | sele κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
  have hr : Measurable fun x : Sc g m × Tc g m × Sc g m => ((x.2.2, (fun y => (x.2.1 y)⁻¹), x.1) : Sc g m × Tc g m × Sc g m) :=
    (measurable_snd.comp measurable_snd).prodMk ((measurable_pi_lambda _ fun y =>
      ((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)).inv).prodMk measurable_fst)
  have h1 : MeasurableSet {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = ele0 κ ρ ρ' x.1 x.2.1 x.2.2} := by
    have : {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = ele0 κ ρ ρ' x.1 x.2.1 x.2.2} =
        ⋃ v, {x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = v} ∩ {x | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
      ext x; simp [eq_comm]
    rw [this]
    exact MeasurableSet.iUnion fun v => (hr (measurableSet_ele0 κ ρ ρ' v)).inter (measurableSet_ele0 κ ρ ρ' v)
  have : {x : Sc g m × Tc g m × Sc g m | sele κ ρ ρ' x.1 x.2.1 x.2.2 = v} =
      ({x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = ele0 κ ρ ρ' x.1 x.2.1 x.2.2} ∩ {x | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v}) ∪
      ({x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = ele0 κ ρ ρ' x.1 x.2.1 x.2.2}ᶜ ∩ {_x | (0 : Fin 3 → ZMod 2) = v}) := by
    ext x
    by_cases h : ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = ele0 κ ρ ρ' x.1 x.2.1 x.2.2 <;> simp [sele, h]
  rw [this]
  exact (h1.inter (measurableSet_ele0 κ ρ ρ' v)).union (h1.compl.inter (MeasurableSet.const _))

/-! ## The set `G` -/

/-- **One magnetic flux in all slices** across the axis `a`. -/
def SameMag (κ : DoubleCover g) (ρ : ℕ) (a : Axis) (L : Axis → ℕ+) : Set (BoxConfiguration g L) :=
  {U | ∀ s s', smag κ ρ (slc a U s) = smag κ ρ (slc a U s')}

theorem measurable_slc (a : Axis) (s : ZMod (L a).val) : Measurable fun U : BoxConfiguration g L => slc a U s :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem measurable_lnk (a : Axis) (s : ZMod (L a).val) : Measurable fun U : BoxConfiguration g L => lnk a U s :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem measurableSet_sameMag (κ : DoubleCover g) (ρ : ℕ) (a : Axis) (L : Axis → ℕ+) : MeasurableSet (SameMag κ ρ a L) := by
  have : SameMag κ ρ a L = ⋃ v, ⋂ s, (fun U => slc a U s) ⁻¹' {A | smag κ ρ A = v} := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_, fun s => h s 0⟩, fun ⟨v, h⟩ s s' => (h s).trans (h s').symm⟩
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iInter fun s => measurable_slc a s (measurableSet_smag κ ρ v)

/-! ## The class -/

theorem planes (a : Axis) : (∀ i j, up a (univ.erase i) = up a (univ.erase j) ↔ i = j) ∧ (∀ i k, up a (univ.erase i) ≠ {a, a.succAbove k}) ∧
    ∀ k l, ({a, a.succAbove k} : Finset Axis) = {a, a.succAbove l} ↔ k = l := by revert a; decide

/-- Any fluxes through the planes are those of some `φ`. -/
theorem exists_flx (a : Axis) (M S : Fin 3 → ZMod 2) : ∃ φ : Directions → ZMod 2, (∀ i, flx φ (up a (univ.erase i)) = M i) ∧ ∀ k, flx φ {a, a.succAbove k} = S k := by
  let F : Finset Axis → ZMod 2 := fun B => (∑ i, if B = up a (univ.erase i) then M i else 0) + ∑ k, if B = {a, a.succAbove k} then S k else 0
  have hF : ∀ B : Finset Axis, #B = 2 → flx (fun p => F {p.val.1, p.val.2}) B = F B := fun B hB => by
    obtain ⟨p, hp⟩ : ∃ p : Directions, B = {p.val.1, p.val.2} := by
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hB
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨⟨(x, y), h⟩, rfl⟩
      · exact ⟨⟨(y, x), h⟩, pair_comm _ _⟩
    rw [hp, flx_pair]
  obtain ⟨e1, e2, e3⟩ := planes a
  refine ⟨fun p => F {p.val.1, p.val.2}, fun i => ?_, fun k => ?_⟩
  · rw [hF _ ((card_two a).1 i)]
    simp only [F, e1, e2, if_false, sum_const_zero, add_zero, sum_ite_eq, mem_univ, if_true]
  · rw [hF _ ((card_two a).2 k)]
    simp only [F, e3, fun i => (e2 i k).symm, if_false, sum_const_zero, zero_add, sum_ite_eq, mem_univ, if_true]

/-- The size of a large plaquette. -/
def cut (κ : DoubleCover g) : ℝ := (mem_class_iff κ).choose
theorem cut_pos (κ : DoubleCover g) : 0 < cut κ := (mem_class_iff κ).choose_spec.1

/-- **The class of a good configuration is the sum of the fluxes of the steps**, along any axis. -/
theorem class_of_good (κ : DoubleCover g) (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (n1 : ∀ i, 2 * ρ₁ + 2 < (L i).val)
    (n3 : ∀ i, 2 * ρ₃ + 2 < (L i).val) (nr : ∀ i, 2 * r + 2 < (L i).val) (n5 : ∀ i, 2 * ρ₅ + 2 < (L i).val)
    (U : BoxConfiguration g L) (G : Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U) :
    (∃ φ, U ∈ classSet κ r φ) ∧ ∀ a : Axis, U ∈ SameMag κ ρ₂ a L ∧
      ∀ φ : Directions → ZMod 2, U ∈ classSet κ r φ ↔ (∀ i, smag κ ρ₂ (slc a U 0) i = flx φ (up a (univ.erase i))) ∧
        ∀ k, ∑ s, sele κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) k = flx φ {a, a.succAbove k} := by
  have key := fun u hu a => (mem_class_iff κ).choose_spec.2 L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G u hu a
  simp only [sl_sgn, st_sgn] at key
  have main := key (fun e => sec κ (U e)) fun e => pi_sec κ _
  have ex : ∀ a : Axis, ∃ φ, U ∈ classSet κ r φ := fun a => by
    obtain ⟨φ, h1, h2⟩ := exists_flx a (fun i => smag κ ρ₂ (slc a U 0) i)
      fun k => ∑ s, ele0 κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) k
    exact ⟨φ, ((main a).2 φ).2 ⟨fun i => (h1 i).symm, fun k => (h2 k).symm⟩⟩
  refine ⟨ex 0, fun a => ⟨fun s s' => funext fun i => congrFun ((main a).1 s s') _, fun φ => ?_⟩⟩
  have agree : ∀ s, sele κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) =
      ele0 κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) := fun s => by
    refine if_pos ?_
    rw [ele0_refl]
    obtain ⟨ψ, hψ⟩ := ex a
    let u' : Lf L := fun e => if e.2 = a ∧ e.1 a = s then (sec κ (U e)⁻¹)⁻¹ else sec κ (U e)
    have hu' : ∀ e, κ.π (u' e) = U e := fun e => by
      show κ.π (if _ then _ else _) = _
      split_ifs
      · rw [map_inv, pi_sec, inv_inv]
      · exact pi_sec κ _
    have s1 : ∀ s', su a u' s' = su a (fun e => sec κ (U e)) s' := fun s' => funext fun e => if_neg fun h => Fin.succAbove_ne a e.2 h.1
    have s2 : ∀ s', s' ≠ s → wu a u' s' = wu a (fun e => sec κ (U e)) s' := fun s' h => funext fun y =>
      if_neg fun h' => h ((ins_same (n := fun i => (L i).val) a s' y).symm.trans h'.2)
    have s3 : wu a u' s = fun y => (sec κ (lnk a U s y)⁻¹)⁻¹ := funext fun y => if_pos ⟨rfl, ins_same (n := fun i => (L i).val) a s y⟩
    funext k
    have a1 := (((main a).2 ψ).1 hψ).2 k
    have a2 := (((key u' hu' a).2 ψ).1 hψ).2 k
    rw [← a1, ← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ _ (mem_univ s)] at a2
    simp only [s1] at a2
    have a3 : ∀ s' ∈ univ.erase s, ele ρ₂ (ρ₃ + 1 + ρ₂) (cS (sgS (su a (fun e => sec κ (U e)) s')))
        (cT (sgT (su a (fun e => sec κ (U e)) s') (wu a u' s') (su a (fun e => sec κ (U e)) (s' + 1)))) (cS (sgS (su a (fun e => sec κ (U e)) (s' + 1)))) k =
        ele ρ₂ (ρ₃ + 1 + ρ₂) (cS (sgS (su a (fun e => sec κ (U e)) s')))
        (cT (sgT (su a (fun e => sec κ (U e)) s') (wu a (fun e => sec κ (U e)) s') (su a (fun e => sec κ (U e)) (s' + 1))))
        (cS (sgS (su a (fun e => sec κ (U e)) (s' + 1)))) k := fun s' hs' => by rw [s2 s' (ne_of_mem_erase hs')]
    rw [sum_congr rfl a3] at a2
    have a4 := add_right_cancel a2
    rw [s3] at a4
    exact a4
  simp only [agree]
  exact (main a).2 φ

/-- **Good configurations lie in `SameMag`.** -/
theorem good_subset_sameMag (κ : DoubleCover g) (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (n1 : ∀ i, 2 * ρ₁ + 2 < (L i).val)
    (n3 : ∀ i, 2 * ρ₃ + 2 < (L i).val) (nr : ∀ i, 2 * r + 2 < (L i).val) (n5 : ∀ i, 2 * ρ₅ + 2 < (L i).val) (a : Axis) :
    {U : BoxConfiguration g L | Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U} ⊆ SameMag κ ρ₂ a L :=
  fun U G => ((class_of_good κ L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G).2 a).1

end YangMills.FluxBridge

#print axioms YangMills.FluxBridge.measurableSet_classSet
#print axioms YangMills.FluxBridge.sele_refl
#print axioms YangMills.FluxBridge.measurableSet_smag
#print axioms YangMills.FluxBridge.measurableSet_sele
#print axioms YangMills.FluxBridge.measurableSet_sameMag
#print axioms YangMills.FluxBridge.class_of_good
#print axioms YangMills.FluxBridge.good_subset_sameMag
