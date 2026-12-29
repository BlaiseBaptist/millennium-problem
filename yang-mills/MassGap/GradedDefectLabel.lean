import MassGap.GradedDefectSlice
import MassGap.GradedDefectThermal

/-! # The slices of a core configuration determine its magnetic flux

**The mass gap is not proved.** Configurations only.

* `flux_eq_of_slice`: two configurations of the core with a common slice have the same flux in the spatial planes;
* `shconf`: the smooth references, moved by a quarter period in time. Within a quarter period of time `0` they depend only on the flux
  in the spatial planes (`shconf_agree`). The references of `RefereeGraded` agree only near the origin. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset Cochain
open YangMills.LocalBox YangMills.Transfer YangMills.FluxReach.RefereeGraded BoxBridge
open scoped Quaternion

variable {g : GaugeGroup}

/-! ## The core -/

theorem sparseBy_mono {κ κ' : Cover g} {P D : ℕ+} {c c' L : ℕ} (hc : c ≤ c')
    (h : ∀ e, clean (l := P * D) κ' e ⊆ clean κ e) : sparseBy c' κ' P D L ⊆ sparseBy c κ P D L := fun U hU x A h1 h2 => by
  obtain ⟨e, he, h3⟩ := hU x A h1 (h2.trans_le (Nat.mul_le_mul_right _ hc))
  exact ⟨e, he, h e h3⟩

theorem clean_at_mono (κ : DoubleCover g) {δ δ' : ℝ} (h : δ' ≤ δ) {l : ℕ+} (e : Cube l) :
    clean (κ.coverAt δ') e ⊆ clean (κ.coverAt δ) e := by
  rintro U ⟨u, hu, hn⟩
  refine ⟨u, hu, fun p hp => ?_⟩
  have h1 : 2 - δ' < ((coverPlaq u p : SU).val.val.trace).re := hn p hp
  show 2 - δ < ((coverPlaq u p : SU).val.val.trace).re
  linarith

theorem clean_at_cover (κ : DoubleCover g) {δ : ℝ} (h : δ ≤ 2) {l : ℕ+} (e : Cube l) :
    clean (κ.coverAt δ) e ⊆ clean κ.toCover e := by
  rintro U ⟨u, hu, hn⟩
  refine ⟨u, hu, fun p hp => ?_⟩
  have h1 : 2 - δ < ((coverPlaq u p : SU).val.val.trace).re := hn p hp
  show 0 < ((coverPlaq u p : SU).val.val.trace).re
  linarith

theorem few_bad (κ : DoubleCover g) {δ : ℝ} (hδ : δ ≤ 2) {P D : ℕ+} {c L : ℕ} {U : Configuration g (P * D)}
    (hU : U ∈ sparseBy c (κ.coverAt δ) P D L) : Few c L (Bad κ.toCover U) := fun x A hA hAB => by
  by_contra h
  obtain ⟨e, he, hcle⟩ := hU x A hA (not_le.1 h)
  exact hAB e he (clean_at_cover κ hδ e hcle)

theorem few_mono {l : ℕ+} {c c' L : ℕ} (h : c' ≤ c) {B : Set (Cube l)} (hB : Few c L B) : Few c' L B := fun x A h1 h2 =>
  (Nat.mul_le_mul_right _ h).trans (hB x A h1 h2)

theorem few_union {l : ℕ+} {L : ℕ} {B B' : Set (Cube l)} (h : Few 16 L B) (h' : Few 16 L B') (v : Site l) :
    Few 8 L (B ∪ {e | mv (-v) e ∈ B'}) := fun x A h1 h2 => by
  classical
  have a1 := h x (A.filter (· ∈ B)) (fun e he => h1 e (mem_filter.1 he).1) fun e he => (mem_filter.1 he).2
  have inj : Injective (mv (-v) : Cube l → Cube l) := fun a b hab => by
    have e1 : a.1 + -v = b.1 + -v := (congrArg Prod.fst hab : (mv (-v) a).1 = (mv (-v) b).1)
    have e2 : a.2 = b.2 := (congrArg Prod.snd hab : (mv (-v) a).2 = (mv (-v) b).2)
    exact Prod.ext (add_right_cancel e1) e2
  have a2 := h' (x - v) ((A.filter fun e => mv (-v) e ∈ B').image (mv (-v))) (fun e he a => by
      obtain ⟨e', h3, rfl⟩ := mem_image.1 he
      have := h1 e' (mem_filter.1 h3).1 a
      show ((e'.1 a + -v a) - (x a - v a)).valMinAbs.natAbs ≤ L
      rw [show (e'.1 a + -v a) - (x a - v a) = e'.1 a - x a by ring]; exact this)
    fun e he => by obtain ⟨e', h3, rfl⟩ := mem_image.1 he; exact (mem_filter.1 h3).2
  rw [card_image_of_injective _ inj] at a2
  have a3 : #A ≤ #(A.filter (· ∈ B)) + #(A.filter fun e => mv (-v) e ∈ B') := by
    refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
    rcases h2 e he with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨he, h⟩)
  omega

theorem links_of_slice {l : ℕ+} {U V : Configuration g l} {t t' : ZMod l.val}
    (h : Ultra.slice t U = Ultra.slice t' V) (x : Site l) {i : Axis} (hi : i ≠ tm) :
    U (update x tm t, i) = V (update x tm t', i) := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = k.castSucc := ⟨i.castPred hi, (Fin.castSucc_castPred i hi).symm⟩
  have e : ∀ s : ZMod l.val, update x tm s = at' l s fun k => x k.castSucc := fun s => by
    funext a
    fin_cases a <;> rfl
  rw [e, e]
  exact (imageEquiv g).injective (congrFun h (fun k => x k.castSucc, k))

theorem sgn_of_slice (κ : DoubleCover g) {l : ℕ+} {U V : Configuration g l} {t t' : ZMod l.val}
    (h : Ultra.slice t U = Ultra.slice t' V) (x : Site l) {A : Finset Axis} (hA : tm ∉ A) :
    sgn (lft κ U) (update x tm t) A = sgn (lft κ V) (update x tm t') A := by
  have up : ∀ (s : ZMod l.val) {a : Axis} (_ : a ≠ tm), update x tm s + Pi.single a 1 = update (x + Pi.single a 1) tm s := fun s a ha => by
    funext b
    by_cases hb : b = tm
    · subst hb; simp [Pi.single_eq_of_ne ha.symm]
    · simp [hb]
  have lk : ∀ (y : Site l) {i : Axis} (_ : i ≠ tm), lft κ U (update y tm t, i) = lft κ V (update y tm t', i) := fun y i hi =>
    congrArg (fun z : g.image => (κ.surj z).choose) (links_of_slice h y hi)
  have pl : ∀ p : Directions, A = {p.val.1, p.val.2} →
      coverPlaq (lft κ U) (update x tm t, p) = coverPlaq (lft κ V) (update x tm t', p) := fun p hp => by
    have h1 : p.val.1 ≠ tm := fun e => hA (by rw [hp, e]; simp)
    have h2 : p.val.2 ≠ tm := fun e => hA (by rw [hp, e]; simp)
    simp only [coverPlaq]
    rw [up t h1, up t h2, up t' h1, up t' h2, lk _ h1, lk _ h2, lk _ h1, lk _ h2]
  unfold sgn
  congr 1
  refine propext (exists_congr fun p => and_congr_right fun hp => ?_)
  rw [pl p hp]

/-- **Two core configurations with a common slice have the same magnetic flux.** -/
theorem flux_eq_of_slice (κ : DoubleCover g) {δ : ℝ} (hδ : δ ≤ 2) {P D : ℕ+} (hP : 4 ≤ (P : ℕ)) (hD2 : 2 ≤ (D : ℕ)) {c L : ℕ} (hc : 16 ≤ c) (hLD : L ≤ D)
    {U V : Configuration g (P * D)} (hU : U ∈ sparseBy c (κ.coverAt δ) P D L) (hV : V ∈ sparseBy c (κ.coverAt δ) P D L)
    {t t' : ZMod (P * D : ℕ+).val} (h : Ultra.slice t U = Ultra.slice t' V) {S : Finset Axis} (hS : tm ∉ S) :
    flux κ U S = flux κ V S := by
  have f1 := few_bad κ hδ hU
  have f2 := few_bad κ hδ hV
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hD : 0 < (D : ℕ) := D.pos
  have big : 4 * (D : ℕ) ≤ (P * D : ℕ+).val := by rw [hside]; exact Nat.mul_le_mul_right _ hP
  set v : Site (P * D) := Pi.single tm (t - t') with hv
  have f3 := few_union (few_mono hc f1) (few_mono hc f2) v
  have lt8 : ∀ {B : Set (Cube (P * D))}, Few 8 L B → ∀ K ∈ parts B, diam K < L / 8 + 1 := fun hB K hK =>
    Nat.lt_succ_of_le (diam_le_of_few le_rfl hB hK)
  refine period_eq_of_slice (n := L / 8 + 1) (W := Bad κ.toCover U ∪ {e | mv (-v) e ∈ Bad κ.toCover V}) (sgn_deg _) (sgn_deg _)
    (closed_off κ U (lft_spec κ U)) (closed_off κ V (lft_spec κ V)) (t := t) (t' := t')
    (fun e he => Or.inl (by rwa [show mv 0 e = e from Prod.ext (add_zero _) rfl])) (fun e he => Or.inr ?_) (by omega)
    (lt8 (few_mono (by omega) f1)) (lt8 (few_mono (by omega) f2)) (lt8 f3) (fun x A hA => sgn_of_slice κ h x hA) hS
  show mv (-v) (mv v e) ∈ Bad κ.toCover V
  rwa [show mv (-v) (mv v e) = e from Prod.ext (add_neg_cancel_right _ _) rfl]

/-! ## The references, moved in time -/

section Shift
variable (P D : ℕ+)

/-- A quarter period in time. -/
def quarter : Site (P * D) := Pi.single tm ((((P : ℕ) / 4 * D : ℕ)) : ZMod (P * D : ℕ+).val)

/-- The smooth reference of flux `φ`, moved by a quarter period. -/
def shref (φ : Directions → ZMod 2) (e : Site (P * D) × Axis) : SU := sref P D φ (e.1 + quarter P D, e.2)

/-- The same in the group. -/
def shconf (κ : DoubleCover g) (φ : Directions → ZMod 2) : Configuration g (P * D) := fun e => κ.π (shref P D φ e)

variable {P D}

theorem plaq_shref (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    coverPlaq (shref P D φ) (x, p) = coverPlaq (sref P D φ) (x + quarter P D, p) := by
  simp only [coverPlaq, shref]
  rw [add_right_comm x (Pi.single p.val.1 1), add_right_comm x (Pi.single p.val.2 1)]

theorem shref_small (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) (x : Site (P * D)) (p : Directions) :
    dist (quat (coverPlaq (shref P D φ) (x, p))) (quat (sg (ssign φ (x + quarter P D) p))) ≤ Real.pi / ((D : ℕ) : ℝ) ^ 2 := by
  rw [plaq_shref]; exact sref_small hP φ _ p

theorem shconf_flat (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) (φ : Directions → ZMod 2) : Flat κ P D (shconf P D κ φ) :=
  ⟨shref P D φ, fun _ => rfl, fun q => ⟨_, shref_small hP φ q.1 q.2⟩⟩

theorem shref_period (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2) (p : Directions) :
    period (n := (P * D : ℕ+).val) (sgn (shref P D φ)) {p.val.1, p.val.2} = φ p := by
  have hl := (P * D : ℕ+).pos
  have hv : (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val).val = (P * D : ℕ+).val - 1 :=
    ZMod.val_natCast_of_lt (by change 0 < (P * D : ℕ+).val at hl; omega)
  change 0 < (P * D : ℕ+).val at hl
  set b := quarter P D
  let x0 : Site (P * D) := fun c => if c = p.val.1 ∨ c = p.val.2 then (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) - b c else 0
  have x1 : x0 p.val.1 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) - b p.val.1 := if_pos (Or.inl rfl)
  have x2 : x0 p.val.2 = (((P * D : ℕ+).val - 1 : ℕ) : ZMod (P * D : ℕ+).val) - b p.val.2 := if_pos (Or.inr rfl)
  have hs : ∀ x : Site (P * D), sgn (shref P D φ) x {p.val.1, p.val.2} = ssign φ (x + b) p := fun x => by
    rw [sgn_pair]; exact (sign_of_near (small_lt hD) (shref_small hP φ x p)).2
  unfold period
  rw [sum_congr rfl fun x _ => hs x, sum_eq_single x0]
  · rw [ssign, Pi.add_apply, Pi.add_apply, x1, x2, sub_add_cancel, sub_add_cancel, hv, if_pos ⟨by omega, by omega⟩]
  · intro x hx hne
    rw [ssign, if_neg]
    rintro ⟨h1, h2⟩
    refine hne (funext fun c => ?_)
    have hx' : ∀ c ∉ ({p.val.1, p.val.2} : Finset Axis), x c = 0 := by
      simp only [plane, mem_filter, mem_univ, true_and] at hx; exact hx
    by_cases c1 : c = p.val.1
    · rw [c1, x1]; exact eq_sub_of_add_eq (ZMod.val_injective _ (by rw [hv]; exact Nat.eq_sub_of_add_eq h1))
    · by_cases c2 : c = p.val.2
      · rw [c2, x2]; exact eq_sub_of_add_eq (ZMod.val_injective _ (by rw [hv]; exact Nat.eq_sub_of_add_eq h2))
      · rw [hx' c (by simp [c1, c2])]; simp [x0, c1, c2]
  · intro h
    refine absurd ?_ h
    simp only [plane, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact fun c hc => by simp [x0, hc.1, hc.2]

theorem shref_flux (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) (hD : 4 ≤ (D : ℕ)) (φ : Directions → ZMod 2)
    (hB : ∀ c, shconf P D κ φ ∈ clean κ.toCover c) (p : Directions) :
    flux κ (shconf P D κ φ) {p.val.1, p.val.2} = φ p := by
  classical
  have hB : Bad κ.toCover (shconf P D κ φ) = ∅ := by
    ext c
    simp only [Bad, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact hB c
  have hpt : parts (∅ : Set (Cube (P * D))) = ∅ := by
    ext K; simp [mem_parts]
  obtain ⟨τ, hτ⟩ := exists_tw κ (u := shref P D φ) (u' := lft κ (shconf P D κ φ)) fun e => (lft_spec κ (shconf P D κ φ) e).symm
  have h1 : period (n := (P * D : ℕ+).val) (sgn (tw τ (shref P D φ))) {p.val.1, p.val.2} =
      period (n := (P * D : ℕ+).val) (sgn (shref P D φ) + d τ) {p.val.1, p.val.2} := sum_congr rfl fun x _ =>
    sgn_tw τ _ x p (sign_of_near (small_lt hD) (shref_small hP φ x p)).1
  rw [flux, hB, Fl, hpt, sum_empty, add_zero, hτ, h1, period_add, period_d, add_zero, shref_period hP hD]

/-- Within a quarter period of time `0`, the moved time coordinate lies in the first half of the period. -/
theorem quarter_low (hP : 4 ≤ (P : ℕ)) {x : Site (P * D)} (h : cdist (cellOf P D x tm) 0 ≤ (P : ℕ) / 4 - 1) :
    ((x + quarter P D) tm).val < mid P D := by
  have hside : (P * D : ℕ+).val = (P : ℕ) * D := rfl
  have hD : 0 < (D : ℕ) := D.pos
  have hmid : mid P D = (P : ℕ) / 2 * D := rfl
  obtain ⟨s, hs⟩ : ∃ s, s = (P : ℕ) / 4 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (x tm).val := ⟨_, rfl⟩
  have hyl : y < (P : ℕ) * D := hy ▸ ZMod.val_lt (x tm)
  obtain ⟨k, hk⟩ : ∃ k, k = y / (D : ℕ) := ⟨_, rfl⟩
  have hkP : k < P := by rw [hk]; exact (Nat.div_lt_iff_lt_mul hD).2 hyl
  have hc : cellOf P D x tm = ((k : ℕ) : ZMod P.val) := by rw [hk, hy]; rfl
  have hyk : y < (k + 1) * D := by rw [hk]; exact (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self _)
  have hky : k * D ≤ y := by rw [hk]; exact Nat.div_mul_le_self _ _
  have ex : (x + quarter P D) tm = ((y + s * D : ℕ) : ZMod (P * D : ℕ+).val) := by
    have : x tm = ((y : ℕ) : ZMod (P * D : ℕ+).val) := by rw [hy, ZMod.natCast_zmod_val]
    rw [Pi.add_apply, quarter, Pi.single_eq_same, this, hs, Nat.cast_add]
  have s2 : 2 * s * D ≤ mid P D := by rw [hmid]; exact Nat.mul_le_mul_right _ (by omega)
  have hm : mid P D ≤ (P : ℕ) * D := by rw [hmid]; exact Nat.mul_le_mul_right _ (by omega)
  rw [ex]
  rw [hc, cdist, sub_zero] at h
  by_cases hk2 : k ≤ P.val / 2
  · rw [ZMod.valMinAbs_natCast_of_le_half hk2, Int.natAbs_natCast] at h
    have h1 : (k + 1) * (D : ℕ) ≤ s * D := Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * s * (D : ℕ) = s * D + s * D := by ring
    rw [ZMod.val_natCast_of_lt (by rw [hside]; omega)]; omega
  · rw [ZMod.valMinAbs_natCast_of_half_lt (not_le.1 hk2) hkP] at h
    have h0 : (P : ℕ) - k ≤ s - 1 := by
      have : ((k : ℤ) - (P.val : ℕ)).natAbs = P - k := by have : P.val = (P : ℕ) := rfl
                                                          omega
      omega
    have h1 : (P : ℕ) * D ≤ (k + s) * D := Nat.mul_le_mul_right _ (by omega)
    have h2 : (k + s) * (D : ℕ) = k * D + s * D := by ring
    obtain ⟨z, hz⟩ : ∃ z, y + s * (D : ℕ) = z + (P * D : ℕ+).val := ⟨y + s * D - (P : ℕ) * D, by rw [hside]; omega⟩
    have h3 : 2 * s * (D : ℕ) = s * D + s * D := by ring
    have h4 : 0 < s * (D : ℕ) := Nat.mul_pos (by omega) hD
    rw [hside] at hz
    rw [← hside] at hz
    rw [hz, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.val_natCast_of_lt (by omega)]
    rw [hside] at hz
    omega

theorem ramp_low {z : ZMod (P * D : ℕ+).val} (h : z.val ≤ mid P D) : ramp P D z = 0 := by
  rw [ramp, Nat.sub_eq_zero_of_le h]; simp

/-- **Near time `0` the moved references depend only on the flux in the spatial planes.** -/
theorem shconf_agree (κ : DoubleCover g) (hP : 4 ≤ (P : ℕ)) {φ ψ : Directions → ZMod 2}
    (h : ∀ p : Directions, p.val.2 ≠ tm → φ p = ψ p) (e : Site (P * D) × Axis)
    (he : cdist (linkCell P D e tm) 0 ≤ (P : ℕ) / 4 - 1) : shconf P D κ φ e = shconf P D κ ψ e := by
  have low := quarter_low (D := D) hP (x := e.1) he
  have hm := mid_le (D := D) hP
  have hD : 0 < (D : ℕ) := D.pos
  show κ.π (rot _) = κ.π (rot _)
  congr 2
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.val.2 = tm
  · have z : fang P D p (e.1 + quarter P D) e.2 = 0 := by
      unfold fang
      rw [hp, ramp_low low.le]
      split_ifs with h1 h2 h3
      · exact mul_zero _
      · omega
      · rfl
      · rfl
    rw [z, mul_zero, ite_self, ite_self]
  · rw [h p hp]

end Shift

end YangMills.FluxReach

#print axioms YangMills.FluxReach.flux_eq_of_slice
#print axioms YangMills.FluxReach.shref_flux
#print axioms YangMills.FluxReach.shconf_agree
