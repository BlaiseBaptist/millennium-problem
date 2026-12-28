import MassGap.FluxBridgeSlice
import MassGap.FluxBridgeGood
import MassGap.FluxReachFlux
import MassGap.FluxReachRef
import MassGap.FluxSeedGap

/-! # The class of a configuration from any lift

`sgn u` are the signs of the traces of a lift `u`, on a torus with four different sides.

* `sgn_closed`: they are closed at a cube without large plaquettes. This is the lattice Bianchi identity;
* `mem_class_iff`: a good configuration is in `classSet κ r φ` exactly when the magnetic flux `mag` of one slice and the sum of the electric fluxes `ele`
  of the steps are `φ`. The lift is arbitrary, and the time axis is arbitrary. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxBridge
open Function Finset Cochain
open YangMills.LocalBox (DoubleCover)
open YangMills.FluxReach (SU quat_mul quat_one norm_quat quat_inj trace_eq quat_inv_mul sg quat_sg sg_add sg_comm sg_inv pair_inj)
open YangMills.FluxSeed (liftPlaq sheet wrong Beside Short classSet)
open scoped Quaternion

variable {g : GaugeGroup} {L : Axis → ℕ+}

/-- Lifts of configurations. -/
abbrev Lf (L : Axis → ℕ+) := BoxSite L × Axis → SU
abbrev C4 (L : Axis → ℕ+) := Co fun i => (L i).val

theorem sh_eq (x : BoxSite L) (a : Axis) : sh (n := fun i => (L i).val) x a = x + Pi.single a 1 := by
  funext b; by_cases h : b = a
  · subst h; simp [sh]
  · simp [sh, h]

/-! ## Signs -/

/-- The signs of the traces. -/
def sgn (u : Lf L) : C4 L := fun x A => if ∃ p : Directions, A = {p.val.1, p.val.2} ∧ (FluxReach.quat (liftPlaq u (x, p))).re < 0 then 1 else 0

theorem sgn_pair (u : Lf L) (x : BoxSite L) (p : Directions) : sgn u x {p.val.1, p.val.2} = if (FluxReach.quat (liftPlaq u (x, p))).re < 0 then 1 else 0 := by
  unfold sgn
  congr 1
  exact propext ⟨fun ⟨q, h, h'⟩ => pair_inj h ▸ h', fun h => ⟨p, rfl, h⟩⟩

theorem sgn_deg (u : Lf L) : Deg 2 (sgn u) := fun x A h => by
  unfold sgn at h
  split_ifs at h with h1
  · obtain ⟨p, rfl, -⟩ := h1
    rw [card_pair p.2.ne]; rfl
  · exact absurd rfl h

theorem deg_two {ω : C4 L} (h : Deg 2 ω) {x : BoxSite L} {A : Finset Axis} (hA : ω x A ≠ 0) : ∃ p : Directions, A = {p.val.1, p.val.2} := by
  have h2 : #A = 2 := by exact_mod_cast h x A hA
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨(a, b), h⟩, rfl⟩
  · exact ⟨⟨(b, a), h⟩, pair_comm _ _⟩

/-- Change of signs by a 1-cochain. -/
def tw (τ : C4 L) (u : Lf L) : Lf L := fun e => sg (τ e.1 {e.2}) * u e

theorem d_pair (τ : C4 L) (x : BoxSite L) {a b : Axis} (hab : a ≠ b) :
    d τ x {a, b} = τ x {a} + τ (x + Pi.single a 1) {b} + τ (x + Pi.single b 1) {a} + τ x {b} := by
  have h1 : ({a, b} : Finset Axis).erase a = {b} := by ext c; simp; aesop
  have h2 : ({a, b} : Finset Axis).erase b = {a} := by ext c; simp; aesop
  rw [d, sum_pair hab, h1, h2, sh_eq, sh_eq]; ring

theorem plaq_tw (τ : C4 L) (u : Lf L) (p : BoxSite L × Directions) :
    liftPlaq (tw τ u) p = sg (d τ p.1 {p.2.val.1, p.2.val.2}) * liftPlaq u p := by
  rw [d_pair τ p.1 p.2.2.ne]
  simp only [liftPlaq, tw, mul_inv_rev, sg_inv, sg_add]
  generalize u (p.1, p.2.val.1) = A
  generalize u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = B
  generalize u (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = C
  generalize u (p.1, p.2.val.2) = E
  have c := sg_comm
  generalize τ p.1 {p.2.val.1} = z1
  generalize τ (p.1 + Pi.single p.2.val.1 1) {p.2.val.2} = z2
  generalize τ (p.1 + Pi.single p.2.val.2 1) {p.2.val.1} = z3
  generalize τ p.1 {p.2.val.2} = z4
  calc sg z1 * A * (sg z2 * B * (C⁻¹ * sg z3 * (E⁻¹ * sg z4))) =
      sg z1 * (A * sg z2) * B * (C⁻¹ * sg z3) * (E⁻¹ * sg z4) := by group
    _ = sg z1 * (sg z2 * A) * B * (sg z3 * C⁻¹) * (sg z4 * E⁻¹) := by rw [c z2, c z3, c z4]
    _ = sg z1 * sg z2 * (A * B * sg z3) * (C⁻¹ * sg z4) * E⁻¹ := by group
    _ = sg z1 * sg z2 * (sg z3 * (A * B)) * (sg z4 * C⁻¹) * E⁻¹ := by rw [c z3, c z4]
    _ = sg z1 * sg z2 * sg z3 * (A * B * sg z4) * C⁻¹ * E⁻¹ := by group
    _ = sg z1 * sg z2 * sg z3 * (sg z4 * (A * B)) * C⁻¹ * E⁻¹ := by rw [c z4]
    _ = _ := by group

/-- The sites of plaquettes with trace zero. The sign means nothing there. -/
def Zr (u : Lf L) : Set (BoxSite L) := {x | ∃ p : Directions, (FluxReach.quat (liftPlaq u (x, p))).re = 0}

theorem two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

theorem sgn_tw (τ : C4 L) (u : Lf L) (x : BoxSite L) (p : Directions) (h : (FluxReach.quat (liftPlaq u (x, p))).re ≠ 0) :
    sgn (tw τ u) x {p.val.1, p.val.2} = sgn u x {p.val.1, p.val.2} + d τ x {p.val.1, p.val.2} := by
  rw [sgn_pair, sgn_pair, plaq_tw, quat_mul, quat_sg]
  rcases two_cases (d τ x {p.val.1, p.val.2}) with h1 | h1 <;> simp only [h1]
  · simp
  · rcases lt_or_gt_of_ne h with h2 | h2
    · simp [h2, not_lt.2 h2.le, show (1 : ZMod 2) + 1 = 0 from rfl]
    · simp [h2, not_lt.2 h2.le]

theorem deg_one {τ : C4 L} (hτ : Deg 1 τ) : Deg 2 (d τ) := d_deg hτ

theorem sp_tw {τ : C4 L} (hτ : Deg 1 τ) (u : Lf L) : Sp (sgn (tw τ u) + sgn u + d τ) ⊆ Zr u := fun x ⟨A, hA⟩ => by
  obtain ⟨p, rfl⟩ := deg_two (((sgn_deg _).add (sgn_deg _)).add (deg_one hτ)) hA
  refine ⟨p, ?_⟩
  by_contra h
  refine hA ?_
  show sgn (tw τ u) x _ + sgn u x _ + d τ x _ = 0
  rw [sgn_tw τ u x p h]
  generalize sgn u x _ = z; generalize d τ x _ = w; revert z w; decide

/-! ## Lifts -/

theorem pi_sg (κ : DoubleCover g) (z : ZMod 2) : κ.π (sg z) = 1 := by
  refine (κ.kernel _).2 ?_
  rcases two_cases z with rfl | rfl
  · left; have : sg 0 = 1 := by simp [sg]
    rw [this]; rfl
  · right
    have h : FluxReach.quat (sg 1) = -1 := by rw [quat_sg]; simp
    generalize sg 1 = w at h ⊢
    have hw : LocalBox.SO3.mat w 1 1 = star (LocalBox.SO3.mat w 0 0) ∧ LocalBox.SO3.mat w 1 0 = -star (LocalBox.SO3.mat w 0 1) := w.2
    have h00 : LocalBox.SO3.mat w 0 0 = -1 := Complex.ext (by simpa [FluxReach.quat] using congrArg QuaternionAlgebra.re h) (by simpa [FluxReach.quat] using congrArg QuaternionAlgebra.imI h)
    have h01 : LocalBox.SO3.mat w 0 1 = 0 := Complex.ext (by simpa [FluxReach.quat] using congrArg QuaternionAlgebra.imJ h) (by simpa [FluxReach.quat] using congrArg QuaternionAlgebra.imK h)
    show LocalBox.SO3.mat w = -1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, hw.1, hw.2]

theorem pi_eq (κ : DoubleCover g) {w w' : SU} (h : κ.π w = κ.π w') : ∃ z, w' = sg z * w := by
  have h2 : κ.π (w' * w⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have h1 : FluxReach.quat (w' * w⁻¹) = 1 ∨ FluxReach.quat (w' * w⁻¹) = -1 := by
    generalize w' * w⁻¹ = v at h2 ⊢
    rcases (κ.kernel _).1 h2 with h3 | h3
    · have h4 : LocalBox.SO3.mat v = (1 : Matrix (Fin 2) (Fin 2) ℂ) := h3
      left; ext <;> simp [FluxReach.quat, h4]
    · have h4 : LocalBox.SO3.mat v = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := h3
      right; ext <;> simp [FluxReach.quat, h4]
  rcases h1 with h3 | h3
  · exact ⟨0, eq_mul_of_mul_inv_eq (quat_inj (by rw [h3, quat_sg]; simp))⟩
  · exact ⟨1, eq_mul_of_mul_inv_eq (quat_inj (by rw [h3, quat_sg]; simp))⟩

theorem pi_tw (κ : DoubleCover g) (τ : C4 L) (u : Lf L) (e : BoxSite L × Axis) : κ.π (tw τ u e) = κ.π (u e) := by
  rw [tw, map_mul, pi_sg, one_mul]

/-- Two lifts differ by signs. -/
theorem exists_tw (κ : DoubleCover g) {u u' : Lf L} (h : ∀ e, κ.π (u e) = κ.π (u' e)) : ∃ τ : C4 L, Deg 1 τ ∧ u' = tw τ u := by
  classical
  choose z hz using fun e => pi_eq κ (h e)
  refine ⟨fun x A => if h : ∃ a, A = {a} then z (x, h.choose) else 0, fun x A hA => ?_, funext fun ⟨x, a⟩ => ?_⟩
  · dsimp only at hA
    split_ifs at hA with h1
    · obtain ⟨a, rfl⟩ := h1; simp
    · exact absurd rfl hA
  · have h1 : ∃ b, ({a} : Finset Axis) = {b} := ⟨a, rfl⟩
    have h2 : h1.choose = a := (singleton_injective h1.choose_spec).symm
    rw [hz]; simp only [tw, dif_pos h1, h2]

/-! ## The sheet -/

/-- Flux as a function of the plane. -/
def flx (φ : Directions → ZMod 2) (A : Finset Axis) : ZMod 2 := ∑ p : Directions, if A = {p.val.1, p.val.2} then φ p else 0

theorem flx_pair (φ : Directions → ZMod 2) (p : Directions) : flx φ {p.val.1, p.val.2} = φ p := by
  unfold flx
  rw [sum_eq_single p (fun q _ hq => if_neg fun h => hq (pair_inj h).symm) fun h => absurd (mem_univ p) h, if_pos rfl]

theorem flx_card {φ : Directions → ZMod 2} {A : Finset Axis} (h : flx φ A ≠ 0) : #A = 2 := by
  obtain ⟨p, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h1 with h2
  · rw [h2, card_pair p.2.ne]
  · exact absurd rfl h1

/-- The standard sheet as a cochain. -/
def sht (φ : Directions → ZMod 2) : C4 L := fun x A => if ∀ i ∈ A, x i = 0 then flx φ A else 0

theorem sht_pair (φ : Directions → ZMod 2) (x : BoxSite L) (p : Directions) : (sht φ : C4 L) x {p.val.1, p.val.2} = sheet φ (x, p) := by
  unfold sht sheet
  rw [flx_pair]; simp

theorem sht_deg (φ : Directions → ZMod 2) : Deg 2 (sht φ : C4 L) := fun x A h => by
  unfold sht at h; split_ifs at h
  · exact_mod_cast flx_card h
  · exact absurd rfl h

theorem d_sht (φ : Directions → ZMod 2) : d (sht φ : C4 L) = 0 := by
  funext x A
  refine sum_eq_zero fun a _ => ?_
  have : (sht φ : C4 L) (sh x a) (A.erase a) = (sht φ : C4 L) x (A.erase a) := by
    unfold sht
    have : (∀ i ∈ A.erase a, sh x a i = 0) ↔ ∀ i ∈ A.erase a, x i = 0 :=
      forall₂_congr fun i hi => by rw [sh, update_of_ne (ne_of_mem_erase hi)]
    simp only [this]
  rw [this, two]

theorem period_sht (φ : Directions → ZMod 2) (B : Finset Axis) : period (sht φ : C4 L) B = flx φ B := by
  unfold period
  rw [sum_eq_single 0]
  · exact if_pos fun _ _ => rfl
  · intro x hx h0
    refine if_neg fun h => h0 (funext fun i => ?_)
    by_cases hi : i ∈ B
    · exact h i hi
    · exact (mem_plane.1 hx) i hi
  · exact fun h => absurd (mem_plane.2 fun _ _ => rfl) h

/-! ## Wrong plaquettes -/

theorem mem_wrong {φ : Directions → ZMod 2} {u : Lf L} {x : BoxSite L} {p : Directions} :
    (x, p) ∈ wrong φ u ↔ if sheet φ (x, p) = 0 then (FluxReach.quat (liftPlaq u (x, p))).re ≤ 0 else 0 ≤ (FluxReach.quat (liftPlaq u (x, p))).re := by
  show (if _ then _ else _) ↔ _
  rw [trace_eq]
  split_ifs <;> constructor <;> intro h <;> linarith

/-- The sites of wrong plaquettes. -/
def Ws (φ : Directions → ZMod 2) (u : Lf L) : Set (BoxSite L) := {x | ∃ p, (x, p) ∈ wrong φ u}

theorem sp_wrong (φ : Directions → ZMod 2) (u : Lf L) : Sp (sgn u + sht φ) ⊆ Ws φ u := fun x ⟨A, hA⟩ => by
  obtain ⟨p, rfl⟩ := deg_two ((sgn_deg _).add (sht_deg _)) hA
  refine ⟨p, mem_wrong.2 ?_⟩
  replace hA : sgn u x _ + (sht φ : C4 L) x _ ≠ 0 := hA
  rw [sgn_pair, sht_pair] at hA
  split_ifs with h
  · rw [h] at hA
    by_contra h2
    rw [if_neg (by linarith)] at hA; exact hA (add_zero _)
  · by_contra h2
    rw [if_pos (not_le.1 h2), (two_cases _).resolve_left h] at hA
    exact hA rfl

theorem beside_iff {a b : BoxSite L × Directions} : Beside a b ↔ Nr (n := fun i => (L i).val) 1 a.1 b.1 := Iff.rfl

theorem tame_of_short {r : ℕ} {φ : Directions → ZMod 2} {u : Lf L} (h : Short r (wrong φ u)) : Tame (n := fun i => (L i).val) 1 r (Ws φ u) := by
  intro a b hab
  by_cases hne : a = b
  · subst hne; exact Nr.refl _ _
  have ha : a ∈ Ws φ u := by
    rcases Relation.ReflTransGen.cases_head hab with h1 | ⟨c, h1, -⟩
    · exact absurd h1 hne
    · exact h1.1
  obtain ⟨p, hp⟩ := ha
  have key : ∃ q, Relation.ReflTransGen (fun a b => a ∈ wrong φ u ∧ b ∈ wrong φ u ∧ Beside a b) (a, p) (b, q) := by
    clear hne
    induction hab with
    | refl => exact ⟨p, .refl⟩
    | tail _ h' ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨q', hq'⟩ := h'.2.1
      refine ⟨q', hq.tail ⟨?_, hq', h'.2.2⟩⟩
      rcases Relation.ReflTransGen.cases_tail hq with h1 | ⟨_, -, h1⟩
      · rw [h1]; exact hp
      · exact h1.2.1
  obtain ⟨q, hq⟩ := key
  exact fun i => h _ _ hq i

theorem short_of_tame {r : ℕ} {φ : Directions → ZMod 2} {u : Lf L} {T : Set (BoxSite L)} (h : Tame (n := fun i => (L i).val) 1 r T)
    (hT : Ws φ u ⊆ T) : Short r (wrong φ u) := by
  intro a b hab
  refine h a.1 b.1 ?_
  induction hab with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail ⟨hT ⟨_, h'.1⟩, hT ⟨_, h'.2.1⟩, h'.2.2⟩

/-! ## The class -/

/-- **The class from a closed cochain.** `Q` makes the signs closed and lives near a tame set `S`. -/
theorem class_iff_period (κ : DoubleCover g) {U : BoxConfiguration g L} {u : Lf L} (hu : ∀ e, κ.π (u e) = U e) {Q : C4 L} (hQ : Deg 2 Q)
    (hd : d (sgn u + Q) = 0) {T : Set (BoxSite L)} (hT : Sp Q ⊆ T) (hZ : Zr u ⊆ T) {r ρ : ℕ} (T4 : Tame (n := fun i => (L i).val) 1 r T)
    (T5 : Tame (n := fun i => (L i).val) 1 ρ (Nb (n := fun i => (L i).val) (r + 1) T)) (rn : ∀ i, 2 * r + 2 < (L i).val) (hn : ∀ i, 2 * ρ + 2 < (L i).val)
    (φ : Directions → ZMod 2) : U ∈ classSet κ r φ ↔ ∀ B, #B = 2 → period (sgn u + Q) B = flx φ B := by
  constructor
  · rintro ⟨u', hu', hs⟩ B -
    obtain ⟨τ, hτ, rfl⟩ := exists_tw κ (u := u) (u' := u') fun e => (hu e).trans (hu' e).symm
    have e : (sgn (tw τ u) + sht φ) + (sgn (tw τ u) + sgn u + d τ + Q) = (sgn u + Q) + sht φ + d τ := by
      funext x A
      simp only [Pi.add_apply]
      generalize sgn (tw τ u) x A = a; generalize (sht φ : C4 L) x A = b; generalize sgn u x A = c
      generalize d τ x A = f; generalize Q x A = h; revert a b c f h; decide
    have h := period_two ((sgn_deg _).add (sht_deg _)) ((((sgn_deg _).add (sgn_deg _)).add (deg_one hτ)).add hQ) (by simp)
      (by rw [e, d_add, d_add, hd, d_sht, d_d]; simp) (sp_wrong φ (tw τ u))
      ((sp_add _ _).trans (Set.union_subset ((sp_tw hτ u).trans hZ) hT)) (tame_of_short hs) T5 rn hn B
    rw [e, period_add, period_add, period_d, add_zero, period_sht] at h
    exact CharTwo.add_eq_zero.1 h
  · intro h
    have dg : Deg 2 (sgn u + Q + sht φ) := ((sgn_deg _).add hQ).add (sht_deg _)
    obtain ⟨τ, hτ, e⟩ := torus_exact dg (by rw [d_add, hd, d_sht, add_zero]) fun B => by
      by_cases hB : #B = 2
      · rw [period_add, h B hB, period_sht, two]
      · refine sum_eq_zero fun x _ => ?_
        by_contra h1
        exact hB (by exact_mod_cast dg x B h1)
    refine ⟨tw τ u, fun e => (pi_tw κ τ u e).trans (hu e), short_of_tame T4 fun x ⟨p, hp⟩ => ?_⟩
    by_contra hx
    have z0 : (FluxReach.quat (liftPlaq u (x, p))).re ≠ 0 := fun h => hx (hZ ⟨p, h⟩)
    have q0 : Q x {p.val.1, p.val.2} = 0 := not_sp (fun h => hx (hT h)) _
    have s1 : sgn (tw τ u) x {p.val.1, p.val.2} = sheet φ (x, p) := by
      rw [sgn_tw τ u x p z0, e, ← sht_pair]
      simp only [Pi.add_apply]
      rw [q0]
      generalize sgn u x _ = a; generalize (sht φ : C4 L) x _ = b; revert a b; decide
    have z1 : (FluxReach.quat (liftPlaq (tw τ u) (x, p))).re ≠ 0 := by
      rw [plaq_tw, quat_mul, quat_sg]; split_ifs
      · rwa [one_mul]
      · rwa [neg_one_mul, Quaternion.re_neg, neg_ne_zero]
    rw [sgn_pair] at s1
    rw [mem_wrong, ← s1] at hp
    by_cases h2 : (FluxReach.quat (liftPlaq (tw τ u) (x, p))).re < 0
    · rw [if_pos h2, if_neg one_ne_zero] at hp; linarith
    · rw [if_neg h2, if_pos rfl] at hp; exact z1 (le_antisymm hp (not_lt.1 h2))

/-! ## Small plaquettes -/

/-- Near to the sign `z`. -/
def Nz (η : ℝ) (z : ZMod 2) (w : SU) : Prop := ‖FluxReach.quat w - FluxReach.quat (sg z)‖ ≤ η

theorem Nz.mul {η η' : ℝ} {z z' : ZMod 2} {w w' : SU} (h : Nz η z w) (h' : Nz η' z' w') : Nz (η + η') (z + z') (w * w') := by
  unfold Nz at *
  rw [sg_add, quat_mul, quat_mul]
  have e : FluxReach.quat w * FluxReach.quat w' - FluxReach.quat (sg z) * FluxReach.quat (sg z') =
      (FluxReach.quat w - FluxReach.quat (sg z)) * FluxReach.quat w' + FluxReach.quat (sg z) * (FluxReach.quat w' - FluxReach.quat (sg z')) := by
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_quat, norm_quat, mul_one, one_mul]
  exact add_le_add h h'

theorem Nz.inv {η : ℝ} {z : ZMod 2} {w : SU} (h : Nz η z w) : Nz η z w⁻¹ := by
  unfold Nz at *
  have e : FluxReach.quat w⁻¹ - FluxReach.quat (sg z) =
      -(FluxReach.quat w⁻¹ * (FluxReach.quat w - FluxReach.quat (sg z)) * FluxReach.quat (sg z)) := by
    have h1 : FluxReach.quat (sg z) * FluxReach.quat (sg z) = 1 := by rw [← quat_mul, ← sg_add, two]; simp [sg, quat_one]
    rw [mul_sub, quat_inv_mul, sub_mul, mul_assoc, h1, one_mul, mul_one]; abel
  rw [e, norm_neg, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]; exact h

theorem Nz.conj {η : ℝ} {z : ZMod 2} {w : SU} (h : Nz η z w) (a : SU) : Nz η z (a * w * a⁻¹) := by
  unfold Nz at *
  have e : FluxReach.quat (a * w * a⁻¹) - FluxReach.quat (sg z) = FluxReach.quat a * (FluxReach.quat w - FluxReach.quat (sg z)) * FluxReach.quat a⁻¹ := by
    have h1 : FluxReach.quat (sg z) = FluxReach.quat a * FluxReach.quat (sg z) * FluxReach.quat a⁻¹ := by
      rw [← quat_mul, ← quat_mul, ← sg_comm, mul_inv_cancel_right]
    rw [quat_mul, quat_mul, mul_sub, sub_mul, ← h1]
  rw [e, norm_mul, norm_mul, norm_quat, norm_quat, one_mul, mul_one]; exact h

/-- The lattice Bianchi identity. -/
theorem bianchi {G : Type*} [Group G] (i j k ij ik ji jk ki kj ijk jik kij : G) :
    (i * (ji * (ij⁻¹ * j⁻¹))) * (j * (ij * (kij * (ijk⁻¹ * kj⁻¹))) * j⁻¹) * (j * (kj * (jk⁻¹ * k⁻¹))) * (k * (ik * (jik * (ijk⁻¹ * jk⁻¹)))⁻¹ * k⁻¹) *
      (i * (ki * (ik⁻¹ * k⁻¹)))⁻¹ * (i * (ji * (kij * (jik⁻¹ * ki⁻¹)))⁻¹ * i⁻¹) = 1 := by group

/-- The sign of a lift. -/
def sz (w : SU) : ZMod 2 := if (FluxReach.quat w).re < 0 then 1 else 0

/-- An element with small action has lifts near to `1` or `-1`. -/
theorem exists_near (κ : DoubleCover g) : ∃ t : ℝ, 0 < t ∧ ∀ w : SU, LocalBox.act (κ.π w) < t → Nz (1 / 4) (sz w) w ∧ (FluxReach.quat w).re ≠ 0 := by
  have hO : IsOpen (κ.π '' {w : SU | ‖FluxReach.quat w - 1‖ < 1 / 4}) :=
    κ.toCover.isOpenMap _ (isOpen_lt (FluxReach.continuous_quat.sub continuous_const).norm continuous_const)
  obtain ⟨t, t0, ht⟩ := LocalBox.exists_act hO ⟨1, by simp [quat_one], map_one _⟩
  refine ⟨t, t0, fun w hw => ?_⟩
  obtain ⟨a, ha, h⟩ := ht _ hw
  replace ha : ‖FluxReach.quat a - 1‖ < 1 / 4 := ha
  obtain ⟨z, rfl⟩ := pi_eq κ h
  have re : 3 / 4 < (FluxReach.quat a).re := by
    have h1 : |(FluxReach.quat a - 1).re| ≤ ‖FluxReach.quat a - 1‖ := by
      have := Quaternion.normSq_eq_norm_mul_self (FluxReach.quat a - 1)
      rw [Quaternion.normSq_def'] at this
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
      nlinarith [sq_nonneg (FluxReach.quat a - 1).imI, sq_nonneg (FluxReach.quat a - 1).imJ, sq_nonneg (FluxReach.quat a - 1).imK]
    have h2 := (abs_lt.1 (h1.trans_lt ha)).1
    rw [Quaternion.re_sub, Quaternion.re_one] at h2; linarith
  have hz : sz (sg z * a) = z ∧ (FluxReach.quat (sg z * a)).re ≠ 0 := by
    unfold sz
    rw [quat_mul, quat_sg]
    rcases two_cases z with rfl | rfl
    · rw [if_pos rfl, one_mul]; exact ⟨if_neg (by linarith), by linarith⟩
    · rw [if_neg one_ne_zero, neg_one_mul, Quaternion.re_neg]; exact ⟨if_pos (by linarith), by linarith⟩
  refine ⟨?_, hz.2⟩
  rw [hz.1]
  have h0 : Nz (1 / 4) 0 a := by
    unfold Nz; rw [quat_sg, if_pos rfl]; exact ha.le
  have h1 : Nz 0 z (sg z) := by unfold Nz; rw [sub_self, norm_zero]
  simpa using h1.mul h0

theorem act_lift (κ : DoubleCover g) {U : BoxConfiguration g L} {u : Lf L} (hu : ∀ e, κ.π (u e) = U e) (x : BoxSite L) (p : Directions) :
    boxPlaquette U x p.val.1 p.val.2 = κ.π (liftPlaq u (x, p)) := by
  simp only [boxPlaquette, liftPlaq, map_mul, map_inv, hu]

theorem three_axes : ∀ A : Finset Axis, #A = 3 → ∃ i j k, i < j ∧ j < k ∧ A = {i, j, k} := by decide

theorem d_triple (ω : C4 L) (x : BoxSite L) {i j k : Axis} (hij : i < j) (hjk : j < k) :
    d ω x {i, j, k} = (ω x {j, k} + ω (x + Pi.single i 1) {j, k}) + ((ω x {i, k} + ω (x + Pi.single j 1) {i, k}) +
      (ω x {i, j} + ω (x + Pi.single k 1) {i, j})) := by
  have nij := hij.ne; have njk := hjk.ne; have nik := (hij.trans hjk).ne
  have e1 : ({i, j, k} : Finset Axis).erase i = {j, k} := by ext c; simp; aesop
  have e2 : ({i, j, k} : Finset Axis).erase j = {i, k} := by ext c; simp; aesop
  have e3 : ({i, j, k} : Finset Axis).erase k = {i, j} := by ext c; simp; aesop
  rw [d, sum_insert (by simp [nij, nik]), sum_pair njk, e1, e2, e3, sh_eq, sh_eq, sh_eq]

/-- **Lines sit at large plaquettes.** The threshold depends on the group only. -/
theorem lines_big (κ : DoubleCover g) : ∃ t : ℝ, 0 < t ∧ ∀ (L : Axis → ℕ+) (U : BoxConfiguration g L) (u : Lf L), (∀ e, κ.π (u e) = U e) →
    Sp (d (sgn u)) ⊆ Nb 1 (Big t U) ∧ Zr u ⊆ Nb 1 (Big t U) := by
  obtain ⟨t, t0, ht⟩ := exists_near κ
  refine ⟨t, t0, fun L U u hu => ?_⟩
  have small : ∀ x y : BoxSite L, x ∉ Nb (n := fun i => (L i).val) 1 (Big t U) → Nr (n := fun i => (L i).val) 1 x y → ∀ p : Directions,
      Nz (1 / 4) (sz (liftPlaq u (y, p))) (liftPlaq u (y, p)) ∧ (FluxReach.quat (liftPlaq u (y, p))).re ≠ 0 := fun x y hx hxy p => by
    refine ht _ ?_
    rw [← act_lift κ hu]
    by_contra h
    exact hx ⟨y, ⟨p, not_lt.1 h⟩, hxy⟩
  constructor
  · rintro x ⟨A, hA⟩
    by_contra hx
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := three_axes A (by exact_mod_cast d_deg (sgn_deg u) x A hA)
    have hik := hij.trans hjk
    have near : ∀ a : Axis, Nr (n := fun i => (L i).val) 1 x (x + Pi.single a 1) := fun a => by rw [← sh_eq]; exact (Nr.sh _ a).symm
    have nz : ∀ (y : BoxSite L) (a b : Axis) (hab : a < b), Nr (n := fun i => (L i).val) 1 x y → Nz (1 / 4) (sgn u y {a, b}) (liftPlaq u (y, ⟨(a, b), hab⟩)) :=
      fun y a b hab hy => by
        have := (small x y hx hy ⟨(a, b), hab⟩).1
        rwa [show sgn u y {a, b} = sz (liftPlaq u (y, ⟨(a, b), hab⟩)) from sgn_pair u y ⟨(a, b), hab⟩]
    have r := Nr.refl (n := fun i => (L i).val) 1 x
    have key := (((((nz x i j hij r).mul ((nz _ i k hik (near j)).conj (u (x, j)))).mul (nz x j k hjk r)).mul
      ((nz _ i j hij (near k)).inv.conj (u (x, k)))).mul (nz x i k hik r).inv).mul ((nz _ j k hjk (near i)).inv.conj (u (x, i)))
    have c1 : x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1 := add_right_comm _ _ _
    have c2 : x + Pi.single k 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single k 1 := add_right_comm _ _ _
    have c3 : x + Pi.single k 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single k 1 := add_right_comm _ _ _
    simp only [liftPlaq, c1, c2, c3] at key
    rw [bianchi] at key
    rw [d_triple _ x hij hjk] at hA
    generalize sgn u x {i, j} = a1 at key hA
    generalize sgn u x {i, k} = a2 at key hA
    generalize sgn u x {j, k} = a3 at key hA
    generalize sgn u (x + Pi.single i 1) {j, k} = a4 at key hA
    generalize sgn u (x + Pi.single j 1) {i, k} = a5 at key hA
    generalize sgn u (x + Pi.single k 1) {i, j} = a6 at key hA
    have e : a1 + a5 + a3 + a6 + a2 + a4 = 1 := by
      revert hA; clear key; revert a1 a2 a3 a4 a5 a6; decide
    rw [e] at key
    unfold Nz at key
    rw [quat_one, quat_sg, if_neg one_ne_zero, sub_neg_eq_add, show (1 : ℍ) + 1 = ((2 : ℝ) : ℍ) by rw [show (2 : ℝ) = 1 + 1 by norm_num, Quaternion.coe_add, Quaternion.coe_one], Quaternion.norm_coe] at key
    norm_num at key
  · rintro x ⟨p, hp⟩
    by_contra hx
    exact (small x x hx (Nr.refl _ _) p).2 hp

/-! ## The class of a good configuration -/

theorem two_axes (a : Axis) (B : Finset Axis) (h : #B = 2) : (∃ i, B = up a (univ.erase i)) ∨ ∃ k, B = {a, a.succAbove k} := by
  revert h B a; decide

theorem card_two (a : Axis) : (∀ i, #(up a (univ.erase i)) = 2) ∧ ∀ k, #({a, a.succAbove k} : Finset Axis) = 2 := by revert a; decide

/-- **The class of a good configuration**, from any lift and any time axis. -/
theorem mem_class_iff (κ : DoubleCover g) : ∃ t : ℝ, 0 < t ∧ ∀ (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ), (∀ i, 2 * ρ₁ + 2 < (L i).val) →
    (∀ i, 2 * ρ₃ + 2 < (L i).val) → (∀ i, 2 * r + 2 < (L i).val) → (∀ i, 2 * ρ₅ + 2 < (L i).val) →
    ∀ (U : BoxConfiguration g L), Good t ρ₁ ρ₂ ρ₃ r ρ₅ U → ∀ (u : Lf L), (∀ e, κ.π (u e) = U e) → ∀ a : Axis,
      (∀ s s', mag ρ₂ (sl a (sgn u) s) = mag ρ₂ (sl a (sgn u) s')) ∧
      ∀ φ : Directions → ZMod 2, U ∈ classSet κ r φ ↔
        (∀ i, mag ρ₂ (sl a (sgn u) 0) (univ.erase i) = flx φ (up a (univ.erase i))) ∧
        ∀ k, ∑ s, ele ρ₂ (ρ₃ + 1 + ρ₂) (sl a (sgn u) s) (st a (sgn u) s) (sl a (sgn u) (s + 1)) k = flx φ {a, a.succAbove k} := by
  obtain ⟨t, t0, ht⟩ := lines_big κ
  refine ⟨t, t0, fun L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G u hu a => ?_⟩
  obtain ⟨hJ, hZ⟩ := ht L U u hu
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_flux a (sgn_deg u) hJ G.one
    (G.two.mono ((nb_mono le_rfl hJ).trans (nb_nb _ _ _)) le_rfl le_rfl) (G.three.mono (nb_nb _ _ _) le_rfl le_rfl) n1 n3
  refine ⟨fun s s' => funext fun B => (q4 s B).trans (q4 s' B).symm, fun φ => ?_⟩
  have hc := class_iff_period κ hu q1 q2 (T := Nb (n := fun i => (L i).val) (ρ₂ + ρ₃ + 3) (Big t U)) (q3.trans (nb_nb _ _ _))
    (hZ.trans (nb_mono (by omega) subset_rfl)) G.four (G.five.mono ((nb_nb _ _ _).trans (nb_mono (by omega) subset_rfl)) le_rfl le_rfl) nr n5 φ
  rw [hc]
  constructor
  · intro h
    exact ⟨fun i => (q4 0 _).trans (h _ ((card_two a).1 i)), fun k => (q5 k).trans (h _ ((card_two a).2 k))⟩
  · rintro ⟨h1, h2⟩ B hB
    rcases two_axes a B hB with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact (q4 0 _).symm.trans (h1 i)
    · exact (q5 k).symm.trans (h2 k)

end YangMills.FluxBridge

#print axioms YangMills.FluxBridge.class_iff_period
#print axioms YangMills.FluxBridge.mem_class_iff
