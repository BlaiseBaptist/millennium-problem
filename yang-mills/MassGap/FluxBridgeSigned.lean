import MassGap.FluxBridgeStep
import MassGap.FluxRareMoreCover

/-! # The strip rule for a finite central cover

This is `FluxBridgeStep.lean` for `YangMills.FiniteCover`, with fluxes in `κ.Z` and signs. The signed slices are in `FluxRareMoreSlice.lean`, the class of a lift is in `FluxRareMoreCover.lean`.

* `sec`: a Borel section of the cover;
* `smag`, `sele`: the magnetic flux of a slice and the electric flux of a step;
* `sele_refl`: reflection reverses the electric flux of a step, for all configurations;
* `class_of_good`: on a good configuration the fluxes of the steps add up to the class, and the magnetic flux is that of any slice;
* `SameMag`: the configurations with one magnetic flux in all slices. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.BridgeSigned
open MeasureTheory Function Finset
open YangMills.FiniteCover (cls cls_eq sep sep_pos sep_eq coverAt)
open YangMills.FluxBridge (measurableSet_data Sc Tc slc lnk Good planes card_two pair_of_card pair_uniq up Sd ins ins_same sh_ins sh_ins_time sh_eq measurable_slc measurable_lnk)
open YangMills.FluxBridge.Cochain (Pt sh)
open YangMills.FluxRare.Cochain (Co Deg)
open YangMills.FluxRare.Signed (sl st mag ele ele_neg ts ts_sq sl_deg st_deg)
open YangMills.CoverSeed (liftPlaq classSet wrong sheet)
open YangMills.FluxSeed (Short)
open YangMills.FluxRare.Lift (Lf sgn sgn_pair sgn_deg flx flx_pair cls_inv cls_conj mem_class_iff)
open YangMills.BoxBridge

attribute [local instance] FluxCover.imageMetric

variable {g : GaugeGroup} (κ : YangMills.FiniteCover g)

/-! ## A Borel section -/

theorem continuous_dist' (h : GaugeGroup) (c : h.image) : Continuous fun u : h.image => dist u c := by
  have : Continuous fun u : h.image => dist u c := Continuous.dist continuous_id continuous_const
  exact this

theorem pi_eq {w w' : κ.H.image} (h : κ.π w = κ.π w') : ∃ z, w' = κ.ι z * w := by
  obtain ⟨z, hz⟩ := (κ.kernel (w' * w⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  exact ⟨z, by rw [hz, inv_mul_cancel_right]⟩

theorem pi_ι (z : κ.Z) : κ.π (κ.ι z) = 1 := (κ.kernel _).2 ⟨z, rfl⟩

/-- The cover is injective on small balls. -/
theorem inj_ball {c u v : κ.H.image} (hu : dist u c < sep κ) (hv : dist v c < sep κ) (h : κ.π u = κ.π v) : u = v := by
  obtain ⟨z, rfl⟩ := pi_eq κ h
  have h1 : dist (κ.ι z) (κ.ι 0) < 2 * sep κ := by
    rw [FiniteCover.ι_zero, ← dist_mul_right (κ.ι z) 1 u, one_mul]
    linarith [dist_triangle_right (κ.ι z * u) u c]
  rw [sep_eq κ h1, FiniteCover.ι_zero, one_mul]

/-- Centres of balls that cover the group. -/
def ctr (n : ℕ) : κ.H.image := TopologicalSpace.denseSeq κ.H.image n
/-- The balls. -/
def Bl (n : ℕ) : Set κ.H.image := {u | dist u (ctr κ n) < sep κ}

theorem isOpen_bl (n : ℕ) : IsOpen (Bl κ n) := isOpen_lt (continuous_dist' _ _) continuous_const

theorem exists_bl (u : κ.H.image) : ∃ n, u ∈ Bl κ n := by
  have ho : IsOpen {v : κ.H.image | dist v u < sep κ} := isOpen_lt (continuous_dist' _ _) continuous_const
  obtain ⟨n, h⟩ := (TopologicalSpace.denseRange_denseSeq κ.H.image).exists_mem_open ho ⟨u, by simpa using sep_pos κ⟩
  exact ⟨n, by rw [Bl, Set.mem_setOf_eq, dist_comm]; exact h⟩

/-- One lift of each element: the one in the first ball that has a lift. -/
def Upper : Set κ.H.image := {w | ∃ n, w ∈ Bl κ n ∧ ∀ m < n, κ.π w ∉ κ.π '' Bl κ m}

theorem measurableSet_upper : MeasurableSet (Upper κ) := by
  have : Upper κ = ⋃ n, Bl κ n ∩ ⋂ m, ⋂ (_ : m < n), κ.π ⁻¹' (κ.π '' Bl κ m)ᶜ := by ext w; simp [Upper]
  rw [this]
  refine MeasurableSet.iUnion fun n => (isOpen_bl κ n).measurableSet.inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_)
  exact κ.continuous.measurable ((coverAt κ 1).isOpenMap _ (isOpen_bl κ m)).measurableSet.compl

theorem upper_inj {w w' : κ.H.image} (h : w ∈ Upper κ) (h' : w' ∈ Upper κ) (e : κ.π w = κ.π w') : w = w' := by
  obtain ⟨n, h1, h2⟩ := h
  obtain ⟨n', h1', h2'⟩ := h'
  have : n = n' := le_antisymm (not_lt.1 fun hl => h2 _ hl (e ▸ Set.mem_image_of_mem _ h1')) (not_lt.1 fun hl => h2' _ hl (e ▸ Set.mem_image_of_mem _ h1))
  subst this
  exact inj_ball κ h1 h1' e

theorem exists_upper (x : g.image) : ∃ w ∈ Upper κ, κ.π w = x := by
  classical
  have h : ∃ n, x ∈ κ.π '' Bl κ n := by
    obtain ⟨w, rfl⟩ := κ.surj x
    obtain ⟨n, hn⟩ := exists_bl κ w
    exact ⟨n, w, hn, rfl⟩
  obtain ⟨w, hw, rfl⟩ := Nat.find_spec h
  exact ⟨w, ⟨_, hw, fun m hm => Nat.find_min h hm⟩, rfl⟩

/-- **A Borel section of the cover.** -/
def sec (x : g.image) : κ.H.image := (exists_upper κ x).choose
theorem sec_up (x : g.image) : sec κ x ∈ Upper κ := (exists_upper κ x).choose_spec.1
theorem pi_sec (x : g.image) : κ.π (sec κ x) = x := (exists_upper κ x).choose_spec.2

theorem measurable_sec : Measurable (sec κ) := fun T hT => by
  have : sec κ ⁻¹' T = κ.π '' (Upper κ ∩ T) := by
    ext x
    refine ⟨fun h => ⟨sec κ x, ⟨sec_up κ x, h⟩, pi_sec κ x⟩, ?_⟩
    rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    show sec κ _ ∈ T
    rwa [upper_inj κ (sec_up κ _) h1 (pi_sec κ _)]
  rw [this]
  exact ((measurableSet_upper κ).inter hT).image_of_measurable_injOn κ.continuous.measurable fun w hw w' hw' e => upper_inj κ hw.1 hw'.1 e

/-! ## The central element near a plaquette -/

theorem measurableSet_cls (z : κ.Z) : MeasurableSet {x | cls κ x = z} := by
  classical
  have := measurableSet_data (D := fun x : κ.H.image => {z : κ.Z | dist x (κ.ι z) < sep κ})
    (fun z => (isOpen_lt (continuous_dist' _ (κ.ι z)) continuous_const).measurableSet) fun E => (if h : ∃ z, z ∈ E then h.choose else 0) = z
  have e : ∀ x, cls κ x = if h : ∃ z, z ∈ {z : κ.Z | dist x (κ.ι z) < sep κ} then h.choose else 0 := fun x => by unfold cls; rfl
  simp only [e]
  exact this

/-! ## Finite data -/

theorem measurableSet_vals {Y Q Z : Type*} [MeasurableSpace Y] [Finite Q] [Finite Z] {D : Y → Q → Z} (h : ∀ q z, MeasurableSet {y | D y q = z})
    (P : (Q → Z) → Prop) : MeasurableSet {y | P (D y)} := by
  have : {y | P (D y)} = ⋃ (f : Q → Z) (_ : P f), ⋂ q, {y | D y q = f q} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter]
    exact ⟨fun hy => ⟨D y, hy, fun _ => rfl⟩, fun ⟨f, hf, e⟩ => by rwa [show D y = f from funext e]⟩
  rw [this]
  exact MeasurableSet.iUnion fun f => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun q => h q _

/-! ## Lifts of slices and steps -/

variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]

abbrev Ls (m : Fin 3 → ℕ) := Pt m × Fin 3 → κ.H.image
abbrev Lt (m : Fin 3 → ℕ) := Pt m → κ.H.image

/-- The plaquettes of a slice. -/
def plS (A : Ls κ m) (q : Pt m × Fin 3 × Fin 3) : κ.H.image := A (q.1, q.2.1) * (A (sh q.1 q.2.1, q.2.2) * ((A (sh q.1 q.2.2, q.2.1))⁻¹ * (A (q.1, q.2.2))⁻¹))
/-- The plaquettes of a step, first along the time axis. -/
def plT (A : Ls κ m) (w : Lt κ m) (B : Ls κ m) (q : Pt m × Fin 3) : κ.H.image := w q.1 * (B q * ((w (sh q.1 q.2))⁻¹ * (A q)⁻¹))

variable {κ} in
/-- The cochain of a slice. -/
def cS (E : Pt m × Fin 3 × Fin 3 → κ.Z) : Co m κ.Z := fun y X => ∑ p : {p : Fin 3 × Fin 3 // p.1 < p.2}, if X = {p.1.1, p.1.2} then E (y, p.1) else 0
variable {κ} in
/-- The cochain of a step. -/
def cT (E : Pt m × Fin 3 → κ.Z) : Co m κ.Z := fun y X => ∑ k, if X = {k} then E (y, k) else 0

theorem plT_inv (A : Ls κ m) (w : Lt κ m) (B : Ls κ m) :
    cT (fun q => cls κ (plT κ B (fun y => (w y)⁻¹) A q)) = - cT fun q => cls κ (plT κ A w B q) := by
  funext y X
  simp only [cT, Pi.neg_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · have e : plT κ B (fun y => (w y)⁻¹) A (y, k) = (w y)⁻¹ * (plT κ A w B (y, k))⁻¹ * w y := by simp only [plT]; group
    have h := cls_conj κ (w y)⁻¹ (plT κ A w B (y, k))⁻¹
    rw [inv_inv] at h
    rw [e, h, cls_inv]
  · rw [neg_zero]

variable {L : Axis → ℕ+}

/-- The slice of a lift. -/
def su (a : Axis) (u : Lf κ L) (t : ZMod (L a).val) : Ls κ (Sd (fun i => (L i).val) a) := fun e => u (ins (n := fun i => (L i).val) a t e.1, a.succAbove e.2)
/-- The time links of a lift. -/
def wu (a : Axis) (u : Lf κ L) (t : ZMod (L a).val) : Lt κ (Sd (fun i => (L i).val) a) := fun y => u (ins (n := fun i => (L i).val) a t y, a)

theorem sl_sgn (a : Axis) (u : Lf κ L) (t : ZMod (L a).val) : sl a (sgn κ u) t = cS fun q => cls κ (plS κ (su κ a u t) q) := by
  funext y X
  by_cases hX : #X = 2
  · obtain ⟨k, l, hkl, rfl⟩ := pair_of_card hX
    have e1 : up a {k, l} = {a.succAbove k, a.succAbove l} := by rw [up, map_insert, map_singleton]; rfl
    show sgn κ u _ (up a {k, l}) = _
    rw [e1]
    refine (sgn_pair κ u _ ⟨(a.succAbove k, a.succAbove l), Fin.succAbove_lt_succAbove_iff.2 hkl⟩).trans ?_
    unfold cS
    rw [sum_eq_single ⟨(k, l), hkl⟩ (fun q _ hq => if_neg fun h => hq ?_) fun h => absurd (mem_univ _) h, if_pos rfl]
    · unfold plS su liftPlaq
      simp only [← sh_ins, sh_eq]
    · obtain ⟨h1, h2⟩ := pair_uniq _ _ _ _ hkl q.2 h
      exact Subtype.ext (Prod.ext h1.symm h2.symm)
  · have h1 : sl a (sgn κ u) t y X = 0 := by
      by_contra h; exact hX (by exact_mod_cast sl_deg (sgn_deg κ u) t y X h)
    rw [h1]
    exact (sum_eq_zero fun p _ => if_neg fun h => hX (by rw [h, card_pair p.2.ne])).symm

theorem ts_one (a : Axis) (k : Fin 3) : (a < a.succAbove k → ts a {k} = 1) ∧ (a.succAbove k < a → ts a {k} = -1) := by revert a k; decide

theorem st_sgn (a : Axis) (u : Lf κ L) (t : ZMod (L a).val) : st a (sgn κ u) t = cT fun q => cls κ (plT κ (su κ a u t) (wu κ a u t) (su κ a u (t + 1)) q) := by
  funext y X
  by_cases hX : #X = 1
  · obtain ⟨k, rfl⟩ := card_eq_one.1 hX
    have e1 : insert a (up a {k}) = {a, a.succAbove k} := by rw [up, map_singleton]; rfl
    have e2 : cT (fun q => cls κ (plT κ (su κ a u t) (wu κ a u t) (su κ a u (t + 1)) q)) y {k} = cls κ (plT κ (su κ a u t) (wu κ a u t) (su κ a u (t + 1)) (y, k)) := by
      unfold cT
      rw [sum_eq_single k (fun q _ hq => if_neg fun h => hq (singleton_injective h).symm) fun h => absurd (mem_univ _) h, if_pos rfl]
    rw [e2]
    show ts a {k} • sgn κ u _ (insert a (up a {k})) = _
    rw [e1]
    unfold plT su wu
    simp only [← sh_ins, ← sh_ins_time, sh_eq]
    rcases lt_or_gt_of_ne (Fin.succAbove_ne a k) with h | h
    · rw [pair_comm, (ts_one a k).2 h, neg_one_smul, sgn_pair κ u _ ⟨(a.succAbove k, a), h⟩, ← cls_inv]
      simp only [liftPlaq, mul_inv_rev, inv_inv, mul_assoc]
    · rw [(ts_one a k).1 h, one_smul, sgn_pair κ u _ ⟨(a, a.succAbove k), h⟩]
      rfl
  · have h1 : st a (sgn κ u) t y X = 0 := by
      by_contra h; exact hX (by have := st_deg (sgn_deg κ u) t y X h; omega)
    rw [h1]
    exact (sum_eq_zero fun k _ => if_neg fun h => hX (by rw [h, card_singleton])).symm

/-! ## The rule -/

/-- **The magnetic flux of a slice**; `i` stands for the plane without `i`. -/
def smag (ρ : ℕ) (A : Sc g m) : Fin 3 → κ.Z := fun i => mag ρ (cS fun q => cls κ (plS κ (fun e => sec κ (A e)) q)) (univ.erase i)

/-- The electric flux of a step, with the lift `sec`. -/
def ele0 (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → κ.Z :=
  ele ρ ρ' (cS fun q => cls κ (plS κ (fun e => sec κ (A e)) q)) (cT fun q => cls κ (plT κ (fun e => sec κ (A e)) (fun y => sec κ (W y)) (fun e => sec κ (B e)) q))
    (cS fun q => cls κ (plS κ (fun e => sec κ (B e)) q))

open Classical in
/-- **The electric flux of a step**; `k` stands for the plane of time and `k`, time first. It is zero if the two directions of time do not agree. -/
def sele (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : Fin 3 → κ.Z :=
  if ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = - ele0 κ ρ ρ' A W B then ele0 κ ρ ρ' A W B else 0

/-- **Reflection reverses the electric flux of a step.** -/
theorem sele_refl (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) : sele κ ρ ρ' B (fun y => (W y)⁻¹) A = - sele κ ρ ρ' A W B := by
  have e : (fun y => (W y)⁻¹⁻¹) = W := funext fun y => inv_inv _
  unfold sele
  rw [e]
  by_cases h : ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = - ele0 κ ρ ρ' A W B
  · rw [if_pos (by rw [h, neg_neg]), if_pos h, h]
  · rw [if_neg fun h' => h (by rw [h', neg_neg]), if_neg h, neg_zero]

theorem ele0_refl (ρ ρ' : ℕ) (A : Sc g m) (W : Tc g m) (B : Sc g m) :
    ele0 κ ρ ρ' B (fun y => (W y)⁻¹) A = - ele ρ ρ' (cS fun q => cls κ (plS κ (fun e => sec κ (A e)) q))
      (cT fun q => cls κ (plT κ (fun e => sec κ (A e)) (fun y => (sec κ (W y)⁻¹)⁻¹) (fun e => sec κ (B e)) q)) (cS fun q => cls κ (plS κ (fun e => sec κ (B e)) q)) := by
  unfold ele0
  rw [← ele_neg, ← plT_inv]
  simp only [inv_inv]

/-! ## Measurability -/

theorem measurableSet_eS (q : Pt m × Fin 3 × Fin 3) (z : κ.Z) : MeasurableSet {A : Sc g m | cls κ (plS κ (fun e => sec κ (A e)) q) = z} := by
  have hu : ∀ e, Measurable fun A : Sc g m => sec κ (A e) := fun e => (measurable_sec κ).comp (measurable_pi_apply e)
  exact ((hu _).mul ((hu _).mul ((hu _).inv.mul (hu _).inv))) (measurableSet_cls κ z)

theorem measurableSet_eT (q : Pt m × Fin 3) (z : κ.Z) :
    MeasurableSet {x : Sc g m × Tc g m × Sc g m | cls κ (plT κ (fun e => sec κ (x.1 e)) (fun y => sec κ (x.2.1 y)) (fun e => sec κ (x.2.2 e)) q) = z} := by
  have h1 : ∀ e, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.1 e) := fun e => (measurable_sec κ).comp ((measurable_pi_apply e).comp measurable_fst)
  have h2 : ∀ y, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.2.1 y) := fun y =>
    (measurable_sec κ).comp ((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd))
  have h3 : ∀ e, Measurable fun x : Sc g m × Tc g m × Sc g m => sec κ (x.2.2 e) := fun e =>
    (measurable_sec κ).comp ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))
  exact ((h2 _).mul ((h3 _).mul ((h2 _).inv.mul (h1 _).inv))) (measurableSet_cls κ z)

theorem measurableSet_smag (ρ : ℕ) (v : Fin 3 → κ.Z) : MeasurableSet {A : Sc g m | smag κ ρ A = v} :=
  measurableSet_vals (D := fun A : Sc g m => fun q => cls κ (plS κ (fun e => sec κ (A e)) q)) (measurableSet_eS κ)
    fun E => (fun i => mag ρ (cS E) (univ.erase i)) = v

theorem measurableSet_ele0 (ρ ρ' : ℕ) (v : Fin 3 → κ.Z) : MeasurableSet {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
  refine measurableSet_vals (Q := (Pt m × Fin 3 × Fin 3) ⊕ (Pt m × Fin 3) ⊕ (Pt m × Fin 3 × Fin 3)) (Z := κ.Z)
    (D := fun x : Sc g m × Tc g m × Sc g m => Sum.elim (fun q => cls κ (plS κ (fun e => sec κ (x.1 e)) q))
      (Sum.elim (fun q => cls κ (plT κ (fun e => sec κ (x.1 e)) (fun y => sec κ (x.2.1 y)) (fun e => sec κ (x.2.2 e)) q))
        fun q => cls κ (plS κ (fun e => sec κ (x.2.2 e)) q)))
    (fun q z => ?_) fun E => ele ρ ρ' (cS fun q => E (Sum.inl q)) (cT fun q => E (Sum.inr (Sum.inl q))) (cS fun q => E (Sum.inr (Sum.inr q))) = v
  rcases q with q | q | q
  · exact measurable_fst (measurableSet_eS κ q z)
  · exact measurableSet_eT κ q z
  · exact (measurable_snd.comp measurable_snd) (measurableSet_eS κ q z)

/-- **The rule is a Borel function.** -/
theorem measurableSet_sele (ρ ρ' : ℕ) (v : Fin 3 → κ.Z) : MeasurableSet {x : Sc g m × Tc g m × Sc g m | sele κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
  have hr : Measurable fun x : Sc g m × Tc g m × Sc g m => ((x.2.2, (fun y => (x.2.1 y)⁻¹), x.1) : Sc g m × Tc g m × Sc g m) :=
    (measurable_snd.comp measurable_snd).prodMk ((measurable_pi_lambda _ fun y =>
      ((measurable_pi_apply y).comp (measurable_fst.comp measurable_snd)).inv).prodMk measurable_fst)
  have h1 : MeasurableSet {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = - ele0 κ ρ ρ' x.1 x.2.1 x.2.2} := by
    have : {x : Sc g m × Tc g m × Sc g m | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = - ele0 κ ρ ρ' x.1 x.2.1 x.2.2} =
        ⋃ v, {x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = -v} ∩ {x | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v} := by
      ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun v => (hr (measurableSet_ele0 κ ρ ρ' (-v))).inter (measurableSet_ele0 κ ρ ρ' v)
  have : {x : Sc g m × Tc g m × Sc g m | sele κ ρ ρ' x.1 x.2.1 x.2.2 = v} =
      ({x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = - ele0 κ ρ ρ' x.1 x.2.1 x.2.2} ∩ {x | ele0 κ ρ ρ' x.1 x.2.1 x.2.2 = v}) ∪
      ({x | ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = - ele0 κ ρ ρ' x.1 x.2.1 x.2.2}ᶜ ∩ {_x | (0 : Fin 3 → κ.Z) = v}) := by
    ext x
    by_cases h : ele0 κ ρ ρ' x.2.2 (fun y => (x.2.1 y)⁻¹) x.1 = - ele0 κ ρ ρ' x.1 x.2.1 x.2.2 <;> simp [sele, h]
  rw [this]
  exact (h1.inter (measurableSet_ele0 κ ρ ρ' v)).union (h1.compl.inter (MeasurableSet.const _))

/-- **`classSet` is a Borel set.** -/
theorem measurableSet_classSet (r : ℕ) (φ : Directions → κ.Z) : MeasurableSet (classSet (L := L) κ r φ) := by
  have : classSet (L := L) κ r φ = ⋃ τ : BoxSite L × Axis → κ.Z, {U | Short r (wrong κ φ fun e => κ.ι (τ e) * sec κ (U e))} := by
    ext U
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨u, hu, h⟩
      choose τ hτ using fun e => pi_eq κ ((pi_sec κ (U e)).trans (hu e).symm)
      refine ⟨τ, ?_⟩
      rwa [show u = fun e => κ.ι (τ e) * sec κ (U e) from funext hτ] at h
    · rintro ⟨τ, h⟩
      exact ⟨_, fun e => by rw [map_mul, pi_ι, one_mul, pi_sec], h⟩
  rw [this]
  refine MeasurableSet.iUnion fun τ => measurableSet_data (fun p => ?_) _
  have hu : ∀ e, Measurable fun U : BoxConfiguration g L => κ.ι (τ e) * sec κ (U e) := fun e =>
    ((measurable_sec κ).comp (measurable_pi_apply e)).const_mul _
  exact measurableSet_le measurable_const
    ((continuous_dist' _ _).measurable.comp ((hu _).mul ((hu _).mul ((hu _).inv.mul (hu _).inv))))

/-! ## The set `G` -/

/-- **One magnetic flux in all slices** across the axis `a`. -/
def SameMag (ρ : ℕ) (a : Axis) (L : Axis → ℕ+) : Set (BoxConfiguration g L) := {U | ∀ s s', smag κ ρ (slc a U s) = smag κ ρ (slc a U s')}

theorem measurableSet_sameMag (ρ : ℕ) (a : Axis) (L : Axis → ℕ+) : MeasurableSet (SameMag κ ρ a L) := by
  have : SameMag κ ρ a L = ⋃ v, ⋂ s, (fun U => slc a U s) ⁻¹' {A | smag κ ρ A = v} := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_, fun s => h s 0⟩, fun ⟨v, h⟩ s s' => (h s).trans (h s').symm⟩
  rw [this]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iInter fun s => measurable_slc a s (measurableSet_smag κ ρ v)

/-! ## The class -/

/-- The size of a large plaquette. -/
def cut : ℝ := (mem_class_iff κ).choose
theorem cut_pos : 0 < cut κ := (mem_class_iff κ).choose_spec.1

/-- Any fluxes through the planes are those of some `φ`. -/
theorem exists_flx {A : Type} [AddCommGroup A] (a : Axis) (M S : Fin 3 → A) :
    ∃ φ : Directions → A, (∀ i, flx φ (up a (univ.erase i)) = M i) ∧ ∀ k, ts a {k} • flx φ {a, a.succAbove k} = S k := by
  let F : Finset Axis → A := fun B => (∑ i, if B = up a (univ.erase i) then M i else 0) + ∑ k, if B = {a, a.succAbove k} then ts a {k} • S k else 0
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
    rw [smul_smul, ts_sq, one_smul]

/-- **The class of a good configuration is the sum of the fluxes of the steps**, along any axis. -/
theorem class_of_good (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (n1 : ∀ i, 2 * ρ₁ + 2 < (L i).val)
    (n3 : ∀ i, 2 * ρ₃ + 2 < (L i).val) (nr : ∀ i, 2 * r + 2 < (L i).val) (n5 : ∀ i, 2 * ρ₅ + 2 < (L i).val)
    (U : BoxConfiguration g L) (G : Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U) :
    (∃ φ, U ∈ classSet κ r φ) ∧ ∀ a : Axis, U ∈ SameMag κ ρ₂ a L ∧
      ∀ φ : Directions → κ.Z, U ∈ classSet κ r φ ↔ (∀ i, smag κ ρ₂ (slc a U 0) i = flx φ (up a (univ.erase i))) ∧
        ∀ k, ∑ s, sele κ ρ₂ (ρ₃ + 1 + ρ₂) (slc a U s) (lnk a U s) (slc a U (s + 1)) k = ts a {k} • flx φ {a, a.succAbove k} := by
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
    rw [ele0_refl, neg_inj]
    obtain ⟨ψ, hψ⟩ := ex a
    let u' : Lf κ L := fun e => if e.2 = a ∧ e.1 a = s then (sec κ (U e)⁻¹)⁻¹ else sec κ (U e)
    have hu' : ∀ e, κ.π (u' e) = U e := fun e => by
      show κ.π (if _ then _ else _) = _
      split_ifs
      · rw [map_inv, pi_sec, inv_inv]
      · exact pi_sec κ _
    have s1 : ∀ s', su κ a u' s' = su κ a (fun e => sec κ (U e)) s' := fun s' => funext fun e => if_neg fun h => Fin.succAbove_ne a e.2 h.1
    have s2 : ∀ s', s' ≠ s → wu κ a u' s' = wu κ a (fun e => sec κ (U e)) s' := fun s' h => funext fun y =>
      if_neg fun h' => h ((ins_same (n := fun i => (L i).val) a s' y).symm.trans h'.2)
    have s3 : wu κ a u' s = fun y => (sec κ (lnk a U s y)⁻¹)⁻¹ := funext fun y => if_pos ⟨rfl, ins_same (n := fun i => (L i).val) a s y⟩
    funext k
    have a1 := (((main a).2 ψ).1 hψ).2 k
    have a2 := (((key u' hu' a).2 ψ).1 hψ).2 k
    rw [← a1, ← add_sum_erase _ _ (mem_univ s), ← add_sum_erase _ _ (mem_univ s)] at a2
    simp only [s1] at a2
    rw [sum_congr rfl fun s' hs' => by rw [s2 s' (ne_of_mem_erase hs')]] at a2
    have a4 := add_right_cancel a2
    rw [s3] at a4
    exact a4
  simp only [agree]
  exact (main a).2 φ

/-- **Good configurations lie in `SameMag`.** -/
theorem good_subset_sameMag (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ) (n1 : ∀ i, 2 * ρ₁ + 2 < (L i).val)
    (n3 : ∀ i, 2 * ρ₃ + 2 < (L i).val) (nr : ∀ i, 2 * r + 2 < (L i).val) (n5 : ∀ i, 2 * ρ₅ + 2 < (L i).val) (a : Axis) :
    {U : BoxConfiguration g L | Good (cut κ) ρ₁ ρ₂ ρ₃ r ρ₅ U} ⊆ SameMag κ ρ₂ a L :=
  fun U G => ((class_of_good κ L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G).2 a).1

end YangMills.BridgeSigned

#print axioms YangMills.BridgeSigned.measurableSet_classSet
#print axioms YangMills.BridgeSigned.sele_refl
#print axioms YangMills.BridgeSigned.measurableSet_smag
#print axioms YangMills.BridgeSigned.measurableSet_sele
#print axioms YangMills.BridgeSigned.measurableSet_sameMag
#print axioms YangMills.BridgeSigned.class_of_good
#print axioms YangMills.BridgeSigned.good_subset_sameMag
