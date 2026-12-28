import MassGap.FluxRareMoreSlice
import MassGap.FluxBridgeLift
import MassGap.CoverSeedReferee

/-! # The class of a configuration from any lift, for a finite central cover

**The mass gap is not proved.** This is `FluxBridgeLift.lean` for any `FluxCover`, that is, for fluxes in any finite abelian group, on a torus with four different sides. `sgn κ u` are the central elements next
to the plaquettes of a lift `u`.

* `exists_near`: an element with small action has all its lifts near the kernel. The threshold depends on the cover only;
* `near_kernel`: a plaquette of a lift that is not near its central element is a large plaquette;
* `lines_big`: the central elements are closed at a cube without large plaquettes near it (six plaquettes, `Referee.cube_sum`);
* `class_iff_period`: the class of a configuration is the set of periods of the closed cochain;
* `mem_class_iff`: a good configuration is in `classSet κ r φ` exactly when `mag` of one slice and the sum of `ele` over the steps are `φ`. The lift is arbitrary, and the time axis is arbitrary;
* `cls_inv`, `cls_conj`: the central element of a plaquette with the other orientation or another base point.

Of the cover only `Z`, `ι`, `π`, the kernel and the separation `sep` are used. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare.Lift
open Function Finset YangMills.FluxRare.Cochain YangMills.FluxRare.Signed
open YangMills.FluxBridge.Cochain (Pt sh plane)
open YangMills.FluxBridge (Nr Tame Nb Big Good subset_nb nb_mono nb_nb sh_eq up three_axes two_axes card_two bianchi mem_plane)
open YangMills.CoverSeed (liftPlaq sheet wrong classSet)
open YangMills.FluxCover (sep sep_pos sep_eq cls cls_eq ι_zero ι_neg dist_ι_mul)
open YangMills.FluxSeed (Beside Short)
open YangMills.FluxReach (pair_inj)

attribute [local instance] FluxCover.imageMetric

variable {g : GaugeGroup} {L : Axis → ℕ+} (κ : YangMills.FluxCover g)

/-- Lifts of configurations. -/
abbrev Lf (L : Axis → ℕ+) := BoxSite L × Axis → κ.H.image
abbrev C4 (L : Axis → ℕ+) (Z : Type) := Co (fun i => (L i).val) Z

/-! ## Central elements -/

theorem dist_conj (a x : κ.H.image) (z : κ.Z) : dist (a * x * a⁻¹) (κ.ι z) = dist x (κ.ι z) := by
  have h : κ.ι z = a * κ.ι z * a⁻¹ := by rw [← κ.central, mul_inv_cancel_right]
  conv_lhs => rw [h]
  rw [dist_mul_right, dist_mul_left]

theorem dist_inv (x : κ.H.image) (z : κ.Z) : dist x⁻¹ (κ.ι (-z)) = dist x (κ.ι z) := by
  have h : dist (x * x⁻¹ * κ.ι z) (x * κ.ι (-z) * κ.ι z) = dist x⁻¹ (κ.ι (-z)) := by rw [mul_assoc, mul_assoc, dist_mul_left, dist_mul_right]
  rw [← h, mul_inv_cancel, one_mul, mul_assoc, ← κ.ι_add, neg_add_cancel, ι_zero, mul_one, dist_comm]

theorem cls_far {x : κ.H.image} (h : ¬ ∃ z, dist x (κ.ι z) < sep κ) : cls κ x = 0 := by unfold cls; rw [dif_neg h]

/-- The other orientation. -/
theorem cls_inv (x : κ.H.image) : cls κ x⁻¹ = - cls κ x := by
  by_cases h : ∃ z, dist x (κ.ι z) < sep κ
  · obtain ⟨z, h⟩ := h
    rw [cls_eq κ h]; exact cls_eq κ (by rwa [dist_inv])
  · rw [cls_far κ h, cls_far κ fun ⟨z, h'⟩ => h ⟨-z, by rwa [← dist_inv, neg_neg]⟩, neg_zero]

/-- Another base point. -/
theorem cls_conj (a x : κ.H.image) : cls κ (a * x * a⁻¹) = cls κ x := by
  by_cases h : ∃ z, dist x (κ.ι z) < sep κ
  · obtain ⟨z, h⟩ := h
    rw [cls_eq κ h]; exact cls_eq κ (by rwa [dist_conj])
  · rw [cls_far κ h, cls_far κ fun ⟨z, h'⟩ => h ⟨z, by rwa [← dist_conj κ a]⟩]

/-- **An element with small action has its lifts near the kernel.** -/
theorem exists_near : ∃ t : ℝ, 0 < t ∧ ∀ w : κ.H.image, LocalBox.act (κ.π w) < t → dist w (κ.ι (cls κ w)) < sep κ / 6 := by
  have s0 := sep_pos κ
  have hS : IsOpen {w : κ.H.image | dist w 1 < sep κ / 6} := isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hO : IsOpen (κ.π '' {w : κ.H.image | dist w 1 < sep κ / 6}) := (FluxCover.coverAt κ 1).isOpenMap _ hS
  obtain ⟨t, t0, ht⟩ := LocalBox.exists_act hO ⟨1, by show dist (1 : κ.H.image) 1 < _; rw [dist_self]; positivity, map_one _⟩
  refine ⟨t, t0, fun w hw => ?_⟩
  obtain ⟨a, ha, h⟩ := ht _ hw
  replace ha : dist a 1 < sep κ / 6 := ha
  obtain ⟨z, hz⟩ := (κ.kernel (w * a⁻¹)).1 (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have e : w = κ.ι z * a := by rw [hz, inv_mul_cancel_right]
  have h1 : dist w (κ.ι z) < sep κ / 6 := by
    have := dist_ι_mul κ z a 1
    rw [mul_one] at this
    rw [e, this]; exact ha
  rwa [cls_eq κ (h1.trans (by linarith))]

/-! ## The cochain of a lift -/

/-- The central elements next to the plaquettes. -/
def sgn (u : Lf κ L) : C4 L κ.Z := fun x A => by
  classical exact if h : ∃ p : Directions, A = {p.val.1, p.val.2} then cls κ (liftPlaq κ u (x, h.choose)) else 0

theorem sgn_pair (u : Lf κ L) (x : BoxSite L) (p : Directions) : sgn κ u x {p.val.1, p.val.2} = cls κ (liftPlaq κ u (x, p)) := by
  have h : ∃ q : Directions, ({p.val.1, p.val.2} : Finset Axis) = {q.val.1, q.val.2} := ⟨p, rfl⟩
  unfold sgn; rw [dif_pos h, ← pair_inj h.choose_spec]

theorem sgn_deg (u : Lf κ L) : Deg 2 (sgn κ u) := fun x A h => by
  unfold sgn at h
  split_ifs at h with h1
  · obtain ⟨p, rfl⟩ := h1
    rw [card_pair p.2.ne]; rfl
  · exact absurd rfl h

theorem deg_two {Z : Type} [AddCommGroup Z] {ω : C4 L Z} (h : Deg 2 ω) {x : BoxSite L} {A : Finset Axis} (hA : ω x A ≠ 0) :
    ∃ p : Directions, A = {p.val.1, p.val.2} := by
  have h2 : #A = 2 := by exact_mod_cast h x A hA
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨⟨(a, b), h⟩, rfl⟩
  · exact ⟨⟨(b, a), h⟩, pair_comm _ _⟩

/-- Change of a lift by a 1-cochain. -/
def tw (τ : C4 L κ.Z) (u : Lf κ L) : Lf κ L := fun e => κ.ι (τ e.1 {e.2}) * u e

theorem d_pair {Z : Type} [AddCommGroup Z] (τ : C4 L Z) (x : BoxSite L) {a b : Axis} (hab : a < b) :
    d τ x {a, b} = τ x {a} + (τ (x + Pi.single a 1) {b} + (-τ (x + Pi.single b 1) {a} + -τ x {b})) := by
  have h1 : ({a, b} : Finset Axis).erase a = {b} := by ext c; simp; aesop
  have h2 : ({a, b} : Finset Axis).erase b = {a} := by ext c; simp; aesop
  have s1 : sn a ({a, b} : Finset Axis) = 1 := sn_min (by simpa using hab)
  have s2 : sn b ({a, b} : Finset Axis) = -1 := by
    rw [sn_insert (by simpa using hab.ne) hab]; simp [sn, filter_singleton]
  rw [d, sum_pair hab.ne, h1, h2, sh_eq, sh_eq, s1, s2, one_smul, neg_one_smul]; abel

theorem plaq_tw (τ : C4 L κ.Z) (u : Lf κ L) (p : BoxSite L × Directions) :
    liftPlaq κ (tw κ τ u) p = κ.ι (d τ p.1 {p.2.val.1, p.2.val.2}) * liftPlaq κ u p := by
  rw [d_pair τ p.1 p.2.2]
  exact CoverSeed.Referee.liftPlaq_twist κ u (fun e => τ e.1 {e.2}) p

theorem pi_tw (τ : C4 L κ.Z) (u : Lf κ L) (e : BoxSite L × Axis) : κ.π (tw κ τ u e) = κ.π (u e) := by
  rw [tw, map_mul, (κ.kernel _).2 ⟨_, rfl⟩, one_mul]

/-- Two lifts differ by a 1-cochain. -/
theorem exists_tw {u u' : Lf κ L} (h : ∀ e, κ.π (u e) = κ.π (u' e)) : ∃ τ : C4 L κ.Z, Deg 1 τ ∧ u' = tw κ τ u := by
  classical
  obtain ⟨z, rfl⟩ := CoverSeed.Referee.exists_twist κ h
  refine ⟨fun x A => if h : ∃ a, A = {a} then z (x, h.choose) else 0, fun x A hA => ?_, funext fun ⟨x, a⟩ => ?_⟩
  · dsimp only at hA
    split_ifs at hA with h1
    · obtain ⟨a, rfl⟩ := h1; simp
    · exact absurd rfl hA
  · have h1 : ∃ b, ({a} : Finset Axis) = {b} := ⟨a, rfl⟩
    have h2 : h1.choose = a := (singleton_injective h1.choose_spec).symm
    simp only [tw, dif_pos h1, h2]

/-- The sites of plaquettes that are not near the kernel. The central element means nothing there. -/
def Zr (u : Lf κ L) : Set (BoxSite L) := {x | ∃ p : Directions, sep κ / 6 ≤ dist (liftPlaq κ u (x, p)) (κ.ι (cls κ (liftPlaq κ u (x, p))))}

theorem near_tw (τ : C4 L κ.Z) (u : Lf κ L) (x : BoxSite L) (p : Directions) (h : dist (liftPlaq κ u (x, p)) (κ.ι (cls κ (liftPlaq κ u (x, p)))) < sep κ / 6) :
    dist (liftPlaq κ (tw κ τ u) (x, p)) (κ.ι (sgn κ u x {p.val.1, p.val.2} + d τ x {p.val.1, p.val.2})) < sep κ / 6 := by
  rw [plaq_tw, sgn_pair, add_comm (cls κ _) (d τ x _), κ.ι_add, dist_ι_mul]; exact h

theorem sgn_tw (τ : C4 L κ.Z) (u : Lf κ L) (x : BoxSite L) (p : Directions) (h : dist (liftPlaq κ u (x, p)) (κ.ι (cls κ (liftPlaq κ u (x, p)))) < sep κ / 6) :
    sgn κ (tw κ τ u) x {p.val.1, p.val.2} = sgn κ u x {p.val.1, p.val.2} + d τ x {p.val.1, p.val.2} := by
  rw [sgn_pair κ (tw κ τ u)]
  exact cls_eq κ ((near_tw κ τ u x p h).trans (by linarith [sep_pos κ]))

theorem deg_one {Z : Type} [AddCommGroup Z] {τ : C4 L Z} (hτ : Deg 1 τ) : Deg 2 (d τ) := d_deg hτ

theorem sp_tw {τ : C4 L κ.Z} (hτ : Deg 1 τ) (u : Lf κ L) : Sp (sgn κ (tw κ τ u) - sgn κ u - d τ) ⊆ Zr κ u := fun x ⟨A, hA⟩ => by
  obtain ⟨p, rfl⟩ := deg_two (((sgn_deg κ _).sub (sgn_deg κ _)).sub (deg_one hτ)) hA
  refine ⟨p, ?_⟩
  by_contra h
  refine hA ?_
  show sgn κ (tw κ τ u) x _ - sgn κ u x _ - d τ x _ = 0
  rw [sgn_tw κ τ u x p (not_le.1 h)]; abel

/-! ## The sheet -/

section Sheet
variable {Z : Type} [AddCommGroup Z]

/-- Flux as a function of the plane. -/
def flx (φ : Directions → Z) (A : Finset Axis) : Z := ∑ p : Directions, if A = {p.val.1, p.val.2} then φ p else 0

theorem flx_pair (φ : Directions → Z) (p : Directions) : flx φ {p.val.1, p.val.2} = φ p := by
  unfold flx
  rw [sum_eq_single p (fun q _ hq => if_neg fun h => hq (pair_inj h).symm) fun h => absurd (mem_univ p) h, if_pos rfl]

theorem flx_card {φ : Directions → Z} {A : Finset Axis} (h : flx φ A ≠ 0) : #A = 2 := by
  obtain ⟨p, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h1 with h2
  · rw [h2, card_pair p.2.ne]
  · exact absurd rfl h1

/-- The standard sheet as a cochain. -/
def sht (φ : Directions → Z) : C4 L Z := fun x A => if ∀ i ∈ A, x i = 0 then flx φ A else 0

theorem sht_pair (φ : Directions → Z) (x : BoxSite L) (p : Directions) : (sht φ : C4 L Z) x {p.val.1, p.val.2} = sheet φ (x, p) := by
  unfold sht sheet
  rw [flx_pair]; simp

theorem sht_deg (φ : Directions → Z) : Deg 2 (sht φ : C4 L Z) := fun x A h => by
  unfold sht at h; split_ifs at h
  · exact_mod_cast flx_card h
  · exact absurd rfl h

theorem d_sht (φ : Directions → Z) : d (sht φ : C4 L Z) = 0 := by
  funext x A
  refine sum_eq_zero fun a _ => ?_
  have : (sht φ : C4 L Z) (sh x a) (A.erase a) = (sht φ : C4 L Z) x (A.erase a) := by
    unfold sht
    have : (∀ i ∈ A.erase a, sh x a i = 0) ↔ ∀ i ∈ A.erase a, x i = 0 :=
      forall₂_congr fun i hi => by rw [sh, update_of_ne (ne_of_mem_erase hi)]
    simp only [this]
  rw [this, sub_self, smul_zero]

theorem period_sht (φ : Directions → Z) (B : Finset Axis) : period (sht φ : C4 L Z) B = flx φ B := by
  unfold period
  rw [sum_eq_single 0]
  · exact if_pos fun _ _ => rfl
  · intro x hx h0
    refine if_neg fun h => h0 (funext fun i => ?_)
    by_cases hi : i ∈ B
    · exact h i hi
    · exact (mem_plane.1 hx) i hi
  · exact fun h => absurd (mem_plane.2 fun _ _ => rfl) h

end Sheet

/-! ## Wrong plaquettes -/

/-- The sites of wrong plaquettes. -/
def Ws (φ : Directions → κ.Z) (u : Lf κ L) : Set (BoxSite L) := {x | ∃ p, (x, p) ∈ wrong κ φ u}

theorem sp_wrong (φ : Directions → κ.Z) (u : Lf κ L) : Sp (sgn κ u - sht φ) ⊆ Ws κ φ u := fun x ⟨A, hA⟩ => by
  obtain ⟨p, rfl⟩ := deg_two ((sgn_deg κ _).sub (sht_deg _)) hA
  refine ⟨p, ?_⟩
  by_contra h
  have h1 : dist (liftPlaq κ u (x, p)) (κ.ι (sheet φ (x, p))) < sep κ / 6 := not_le.1 h
  refine hA ?_
  show sgn κ u x _ - (sht φ : C4 L κ.Z) x _ = 0
  rw [sgn_pair, sht_pair, cls_eq κ (h1.trans (by linarith [sep_pos κ])), sub_self]

theorem tame_of_short {r : ℕ} {φ : Directions → κ.Z} {u : Lf κ L} (h : Short r (wrong κ φ u)) : Tame (n := fun i => (L i).val) 1 r (Ws κ φ u) := by
  intro a b hab
  by_cases hne : a = b
  · subst hne; exact Nr.refl _ _
  have ha : a ∈ Ws κ φ u := by
    rcases Relation.ReflTransGen.cases_head hab with h1 | ⟨c, h1, -⟩
    · exact absurd h1 hne
    · exact h1.1
  obtain ⟨p, hp⟩ := ha
  have key : ∃ q, Relation.ReflTransGen (fun a b => a ∈ wrong κ φ u ∧ b ∈ wrong κ φ u ∧ Beside a b) (a, p) (b, q) := by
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

theorem short_of_tame {r : ℕ} {φ : Directions → κ.Z} {u : Lf κ L} {T : Set (BoxSite L)} (h : Tame (n := fun i => (L i).val) 1 r T)
    (hT : Ws κ φ u ⊆ T) : Short r (wrong κ φ u) := by
  intro a b hab
  refine h a.1 b.1 ?_
  induction hab with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail ⟨hT ⟨_, h'.1⟩, hT ⟨_, h'.2.1⟩, h'.2.2⟩

/-! ## The class -/

/-- **The class from a closed cochain.** `Q` makes the central elements closed and lives near a tame set `T`. -/
theorem class_iff_period {U : BoxConfiguration g L} {u : Lf κ L} (hu : ∀ e, κ.π (u e) = U e) {Q : C4 L κ.Z} (hQ : Deg 2 Q)
    (hd : d (sgn κ u - Q) = 0) {T : Set (BoxSite L)} (hT : Sp Q ⊆ T) (hZ : Zr κ u ⊆ T) {r ρ : ℕ} (T4 : Tame (n := fun i => (L i).val) 1 r T)
    (T5 : Tame (n := fun i => (L i).val) 1 ρ (Nb (n := fun i => (L i).val) (r + 1) T)) (rn : ∀ i, 2 * r + 2 < (L i).val) (hn : ∀ i, 2 * ρ + 2 < (L i).val)
    (φ : Directions → κ.Z) : U ∈ classSet κ r φ ↔ ∀ B, #B = 2 → period (sgn κ u - Q) B = flx φ B := by
  constructor
  · rintro ⟨u', hu', hs⟩ B -
    obtain ⟨τ, hτ, rfl⟩ := exists_tw κ (u := u) (u' := u') fun e => (hu e).trans (hu' e).symm
    have e : (sgn κ (tw κ τ u) - sht φ) + -(sgn κ (tw κ τ u) - sgn κ u - d τ + Q) = (sgn κ u - Q) - sht φ + d τ := by abel
    have h := period_two ((sgn_deg κ _).sub (sht_deg _)) ((((sgn_deg κ _).sub (sgn_deg κ _)).sub (deg_one hτ)).add hQ).neg (by simp)
      (by rw [e, d_add, d_sub, hd, d_sht, d_d]; simp) (sp_wrong κ φ (tw κ τ u))
      (by rw [sp_neg]; exact (sp_add _ _).trans (Set.union_subset ((sp_tw κ hτ u).trans hZ) hT)) (tame_of_short κ hs) T5 rn hn B
    rw [e, period_add, period_sub, period_d, add_zero, period_sht] at h
    exact sub_eq_zero.1 h
  · intro h
    have dg : Deg 2 (sht φ - (sgn κ u - Q)) := (sht_deg _).sub ((sgn_deg κ _).sub hQ)
    obtain ⟨τ, hτ, e⟩ := torus_exact dg (by rw [d_sub, hd, d_sht, sub_zero]) fun B => by
      by_cases hB : #B = 2
      · rw [period_sub, h B hB, period_sht, sub_self]
      · refine sum_eq_zero fun x _ => ?_
        by_contra h1
        exact hB (by exact_mod_cast dg x B h1)
    refine ⟨tw κ τ u, fun e => (pi_tw κ τ u e).trans (hu e), short_of_tame κ T4 fun x ⟨p, hp⟩ => ?_⟩
    by_contra hx
    have z0 : dist (liftPlaq κ u (x, p)) (κ.ι (cls κ (liftPlaq κ u (x, p)))) < sep κ / 6 := by
      by_contra h; exact hx (hZ ⟨p, not_lt.1 h⟩)
    have q0 : Q x {p.val.1, p.val.2} = 0 := not_sp (fun h => hx (hT h)) _
    have h1 := near_tw κ τ u x p z0
    have h2 : sgn κ u x {p.val.1, p.val.2} + d τ x {p.val.1, p.val.2} = sheet φ (x, p) := by
      rw [e, ← sht_pair]
      simp only [Pi.sub_apply]
      rw [q0]; abel
    rw [h2] at h1
    exact absurd h1 (not_lt.2 hp)

/-! ## Small plaquettes -/

theorem act_lift {U : BoxConfiguration g L} {u : Lf κ L} (hu : ∀ e, κ.π (u e) = U e) (x : BoxSite L) (p : Directions) :
    boxPlaquette U x p.val.1 p.val.2 = κ.π (liftPlaq κ u (x, p)) := by
  simp only [boxPlaquette, liftPlaq, map_mul, map_inv, hu]

theorem d_triple {Z : Type} [AddCommGroup Z] (ω : C4 L Z) (x : BoxSite L) {i j k : Axis} (hij : i < j) (hjk : j < k) :
    d ω x {i, j, k} = (ω (x + Pi.single i 1) {j, k} - ω x {j, k}) - (ω (x + Pi.single j 1) {i, k} - ω x {i, k}) +
      (ω (x + Pi.single k 1) {i, j} - ω x {i, j}) := by
  have hik := hij.trans hjk
  have nij := hij.ne; have njk := hjk.ne; have nik := hik.ne
  have e1 : ({i, j, k} : Finset Axis).erase i = {j, k} := by ext c; simp; aesop
  have e2 : ({i, j, k} : Finset Axis).erase j = {i, k} := by ext c; simp; aesop
  have e3 : ({i, j, k} : Finset Axis).erase k = {i, j} := by ext c; simp; aesop
  have s1 : sn i ({i, j, k} : Finset Axis) = 1 := sn_min (by simp [hij, hik])
  have s2 : sn j ({i, j, k} : Finset Axis) = -1 := by
    rw [sn_insert (by simp [nij, nik]) hij, sn_min (by simpa using hjk)]
  have s3 : sn k ({i, j, k} : Finset Axis) = 1 := by
    rw [sn_insert (by simp [nij, nik]) hik, sn_insert (by simpa using njk) hjk]; simp [sn, filter_singleton]
  rw [d, sum_insert (by simp [nij, nik]), sum_pair njk, e1, e2, e3, sh_eq, sh_eq, sh_eq, s1, s2, s3, one_smul, one_smul, neg_one_smul]; abel

/-- **Lines sit at large plaquettes**, and so do the plaquettes of a lift that are not near the kernel. The threshold depends on the cover only. -/
theorem lines_big : ∃ t : ℝ, 0 < t ∧ ∀ (L : Axis → ℕ+) (U : BoxConfiguration g L) (u : Lf κ L), (∀ e, κ.π (u e) = U e) →
    Sp (d (sgn κ u)) ⊆ Nb 1 (Big t U) ∧ Zr κ u ⊆ Big t U := by
  obtain ⟨t, t0, ht⟩ := exists_near κ
  refine ⟨t, t0, fun L U u hu => ?_⟩
  have big : ∀ (y : BoxSite L), y ∉ Big t U → ∀ p : Directions, dist (liftPlaq κ u (y, p)) (κ.ι (cls κ (liftPlaq κ u (y, p)))) < sep κ / 6 := fun y hy p => by
    refine ht _ ?_
    rw [← act_lift κ hu]
    by_contra h
    exact hy ⟨p, not_lt.1 h⟩
  constructor
  · rintro x ⟨A, hA⟩
    by_contra hx
    obtain ⟨i, j, k, hij, hjk, rfl⟩ := three_axes A (by exact_mod_cast d_deg (sgn_deg κ u) x A hA)
    have hik := hij.trans hjk
    have near : ∀ a : Axis, Nr (n := fun i => (L i).val) 1 x (x + Pi.single a 1) := fun a => by rw [← sh_eq]; exact (Nr.sh _ a).symm
    have nz : ∀ (y : BoxSite L) (a b : Axis) (hab : a < b), Nr (n := fun i => (L i).val) 1 x y →
        dist (liftPlaq κ u (y, ⟨(a, b), hab⟩)) (κ.ι (sgn κ u y {a, b})) < sep κ / 6 := fun y a b hab hy => by
      rw [show sgn κ u y {a, b} = cls κ (liftPlaq κ u (y, ⟨(a, b), hab⟩)) from sgn_pair κ u y ⟨(a, b), hab⟩]
      exact big y (fun h => hx ⟨y, h, hy⟩) _
    have r := Nr.refl (n := fun i => (L i).val) 1 x
    have c1 : x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1 := add_right_comm _ _ _
    have c2 : x + Pi.single k 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single k 1 := add_right_comm _ _ _
    have c3 : x + Pi.single k 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single k 1 := add_right_comm _ _ _
    have key := CoverSeed.Referee.cube_sum κ
      (x := ![liftPlaq κ u (x, ⟨(i, j), hij⟩), u (x, j) * liftPlaq κ u (x + Pi.single j 1, ⟨(i, k), hik⟩) * (u (x, j))⁻¹, liftPlaq κ u (x, ⟨(j, k), hjk⟩),
        u (x, k) * (liftPlaq κ u (x + Pi.single k 1, ⟨(i, j), hij⟩))⁻¹ * (u (x, k))⁻¹, (liftPlaq κ u (x, ⟨(i, k), hik⟩))⁻¹,
        u (x, i) * (liftPlaq κ u (x + Pi.single i 1, ⟨(j, k), hjk⟩))⁻¹ * (u (x, i))⁻¹])
      (z := ![sgn κ u x {i, j}, sgn κ u (x + Pi.single j 1) {i, k}, sgn κ u x {j, k}, -sgn κ u (x + Pi.single k 1) {i, j}, -sgn κ u x {i, k},
        -sgn κ u (x + Pi.single i 1) {j, k}])
      (fun m => by
        fin_cases m
        · exact nz x i j hij r
        · exact (dist_conj κ _ _ _).trans_lt (nz _ i k hik (near j))
        · exact nz x j k hjk r
        · exact ((dist_conj κ _ _ _).trans (dist_inv κ _ _)).trans_lt (nz _ i j hij (near k))
        · exact (dist_inv κ _ _).trans_lt (nz x i k hik r)
        · exact ((dist_conj κ _ _ _).trans (dist_inv κ _ _)).trans_lt (nz _ j k hjk (near i)))
      (by
        show liftPlaq κ u (x, ⟨(i, j), hij⟩) * (u (x, j) * liftPlaq κ u (x + Pi.single j 1, ⟨(i, k), hik⟩) * (u (x, j))⁻¹) * liftPlaq κ u (x, ⟨(j, k), hjk⟩) *
          (u (x, k) * (liftPlaq κ u (x + Pi.single k 1, ⟨(i, j), hij⟩))⁻¹ * (u (x, k))⁻¹) * (liftPlaq κ u (x, ⟨(i, k), hik⟩))⁻¹ *
          (u (x, i) * (liftPlaq κ u (x + Pi.single i 1, ⟨(j, k), hjk⟩))⁻¹ * (u (x, i))⁻¹) = 1
        simp only [liftPlaq, c1, c2, c3]
        exact bianchi _ _ _ _ _ _ _ _ _ _ _ _)
    change sgn κ u x {i, j} + sgn κ u (x + Pi.single j 1) {i, k} + sgn κ u x {j, k} + -sgn κ u (x + Pi.single k 1) {i, j} + -sgn κ u x {i, k} +
      -sgn κ u (x + Pi.single i 1) {j, k} = 0 at key
    refine hA ?_
    rw [d_triple _ x hij hjk, ← neg_eq_zero, ← key]; abel
  · rintro x ⟨p, hp⟩
    by_contra hx
    exact absurd (big x hx p) (not_lt.2 hp)

/-- **A plaquette of a lift that is not near its central element is large.** -/
theorem near_kernel : ∃ t : ℝ, 0 < t ∧ ∀ (L : Axis → ℕ+) (U : BoxConfiguration g L) (u : Lf κ L), (∀ e, κ.π (u e) = U e) →
    ∀ x ∉ Big t U, ∀ p : Directions, dist (liftPlaq κ u (x, p)) (κ.ι (sgn κ u x {p.val.1, p.val.2})) < sep κ / 6 := by
  obtain ⟨t, t0, h⟩ := lines_big κ
  refine ⟨t, t0, fun L U u hu x hx p => ?_⟩
  by_contra h1
  rw [sgn_pair] at h1
  exact hx ((h L U u hu).2 ⟨p, not_lt.1 h1⟩)

/-! ## The class of a good configuration -/

/-- **The class of a good configuration**, from any lift and any time axis. The sign `ts a {k}` is `1` if the time axis comes before the space axis, and `-1` if it comes after it. -/
theorem mem_class_iff : ∃ t : ℝ, 0 < t ∧ ∀ (L : Axis → ℕ+) (ρ₁ ρ₂ ρ₃ r ρ₅ : ℕ), (∀ i, 2 * ρ₁ + 2 < (L i).val) →
    (∀ i, 2 * ρ₃ + 2 < (L i).val) → (∀ i, 2 * r + 2 < (L i).val) → (∀ i, 2 * ρ₅ + 2 < (L i).val) →
    ∀ (U : BoxConfiguration g L), Good t ρ₁ ρ₂ ρ₃ r ρ₅ U → ∀ (u : Lf κ L), (∀ e, κ.π (u e) = U e) → ∀ a : Axis,
      (∀ s s', mag ρ₂ (sl a (sgn κ u) s) = mag ρ₂ (sl a (sgn κ u) s')) ∧
      ∀ φ : Directions → κ.Z, U ∈ classSet κ r φ ↔
        (∀ i, mag ρ₂ (sl a (sgn κ u) 0) (univ.erase i) = flx φ (up a (univ.erase i))) ∧
        ∀ k, ∑ s, ele ρ₂ (ρ₃ + 1 + ρ₂) (sl a (sgn κ u) s) (st a (sgn κ u) s) (sl a (sgn κ u) (s + 1)) k = ts a {k} • flx φ {a, a.succAbove k} := by
  obtain ⟨t, t0, ht⟩ := lines_big κ
  refine ⟨t, t0, fun L ρ₁ ρ₂ ρ₃ r ρ₅ n1 n3 nr n5 U G u hu a => ?_⟩
  obtain ⟨hJ, hZ⟩ := ht L U u hu
  obtain ⟨Q, q1, q2, q3, q4, q5⟩ := exists_flux a (sgn_deg κ u) hJ G.one
    (G.two.mono ((nb_mono le_rfl hJ).trans (nb_nb _ _ _)) le_rfl le_rfl) (G.three.mono (nb_nb _ _ _) le_rfl le_rfl)
    (G.four.mono ((nb_nb _ _ _).trans (nb_mono (by omega) subset_rfl)) le_rfl le_rfl) n1 n3 nr
  refine ⟨fun s s' => funext fun B => (q4 s B).trans (q4 s' B).symm, fun φ => ?_⟩
  have hc := class_iff_period κ hu q1 q2 (T := Nb (n := fun i => (L i).val) (ρ₂ + ρ₃ + 3) (Big t U)) (q3.trans (nb_nb _ _ _))
    (hZ.trans (subset_nb _ _)) G.four (G.five.mono ((nb_nb _ _ _).trans (nb_mono (by omega) subset_rfl)) le_rfl le_rfl) nr n5 φ
  rw [hc]
  constructor
  · intro h
    exact ⟨fun i => (q4 0 _).trans (h _ ((card_two a).1 i)), fun k => (q5 k).trans (by rw [h _ ((card_two a).2 k)])⟩
  · rintro ⟨h1, h2⟩ B hB
    rcases two_axes a B hB with ⟨i, rfl⟩ | ⟨k, rfl⟩
    · exact (q4 0 _).symm.trans (h1 i)
    · exact ts_smul_inj a _ ((q5 k).symm.trans (h2 k))

end YangMills.FluxRare.Lift

#print axioms YangMills.FluxRare.Lift.cls_inv
#print axioms YangMills.FluxRare.Lift.near_kernel
#print axioms YangMills.FluxRare.Lift.lines_big
#print axioms YangMills.FluxRare.Lift.class_iff_period
#print axioms YangMills.FluxRare.Lift.mem_class_iff
