import MassGap.FluxRareMoreCochain

/-! # The flux of a 2-cochain with signs, slice by slice

`FluxBridgeTame.lean` and `FluxBridgeSlice.lean` with values in any abelian group `Z`. The tame sets, the slices of sites and the cells are those of these files.

* `exists_fill`, `exists_drop`, `period_two`: fillings near the support;
* `st` has the sign of the time axis in the cell. So `st_d` is the same for every time axis: the coboundary on a step is the later slice minus the earlier slice minus the coboundary of the step;
* `mag` is the magnetic flux of one slice, `ele` the electric flux of one step. `ele` takes the value that all fillings give. So it is odd under reflection (`ele_neg`), for every cochain;
* `mag_add_d`: a change of the lift does not change `mag`;
* `exists_flux`: `mag` of any slice and the sum of `ele` over all steps are the periods of one closed cochain that differs from `ω` near its lines only. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxRare.Signed
open Function Finset YangMills.FluxRare.Cochain
open YangMills.FluxBridge.Cochain (Pt sh plane)
open YangMills.FluxBridge (cd cd_self cd_comm cd_step Nr Tame Nb Ch St subset_nb nb_mono nb_nb Cp Cp.near inside_of_nr nr_of_inside)

section General
variable {ι : Type} [Fintype ι] [LinearOrder ι] {n : ι → ℕ} [∀ i, NeZero (n i)] {Z : Type} [AddCommGroup Z]

/-- The sites that carry a nonzero cell. -/
def Sp (ω : Co n Z) : Set (Pt n) := {x | ∃ A, ω x A ≠ 0}

theorem sp_add (ω η : Co n Z) : Sp (ω + η) ⊆ Sp ω ∪ Sp η := fun x ⟨A, h⟩ => by
  by_cases h1 : ω x A = 0
  · exact Or.inr ⟨A, fun h2 => h (by simp [h1, h2])⟩
  · exact Or.inl ⟨A, h1⟩

theorem sp_neg (ω : Co n Z) : Sp (-ω) = Sp ω := by ext x; simp [Sp]

theorem sp_sub (ω η : Co n Z) : Sp (ω - η) ⊆ Sp ω ∪ Sp η := by rw [sub_eq_add_neg, ← sp_neg η]; exact sp_add _ _

theorem _root_.YangMills.FluxRare.Cochain.Deg.neg {k : ℤ} {ω : Co n Z} (h : Deg k ω) : Deg k (-ω) := fun x A hA => h x A fun h1 => hA (by simp [h1])
theorem _root_.YangMills.FluxRare.Cochain.Deg.sub {k : ℤ} {ω η : Co n Z} (h : Deg k ω) (h' : Deg k η) : Deg k (ω - η) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

theorem not_sp {ω : Co n Z} {x : Pt n} (h : x ∉ Sp ω) (A : Finset ι) : ω x A = 0 := by
  by_contra hn; exact h ⟨A, hn⟩

open Classical in
/-- The part of a cochain on the sites in `K`. -/
def rs (K : Set (Pt n)) (ω : Co n Z) : Co n Z := fun x A => if x ∈ K then ω x A else 0

theorem rs_deg {K : Set (Pt n)} {ω : Co n Z} {k : ℤ} (h : Deg k ω) : Deg k (rs K ω) := fun x A hA => by
  unfold rs at hA; split_ifs at hA
  · exact h x A hA
  · exact absurd rfl hA

theorem sp_rs (K : Set (Pt n)) (ω : Co n Z) : Sp (rs K ω) ⊆ Sp ω ∩ K := fun x ⟨A, hA⟩ => by
  unfold rs at hA; split_ifs at hA with h
  · exact ⟨⟨A, hA⟩, h⟩
  · exact absurd rfl hA

theorem d_congr_cp {ω η : Co n Z} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → ∀ B, ω y B = η y B) : d ω x A = d η x A :=
  sum_congr rfl fun a ha => by rw [h x (Or.inl rfl), h _ (Or.inr ⟨a, ha, rfl⟩)]

theorem d_eq_zero_cp {ω : Co n Z} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → y ∉ Sp ω) : d ω x A = 0 :=
  sum_eq_zero fun a ha => by rw [not_sp (h x (Or.inl rfl)), not_sp (h _ (Or.inr ⟨a, ha, rfl⟩)), sub_zero, smul_zero]

theorem sp_d (ω : Co n Z) : Sp (d ω) ⊆ Nb 1 (Sp ω) := fun x ⟨A, hA⟩ => by
  by_contra hn
  refine hA (d_eq_zero_cp fun y hy h => hn ⟨y, h, ?_⟩)
  exact Cp.near (Or.inl rfl) hy

/-- `K` does not cut the pieces of `ω`. -/
def Sat (K : Set (Pt n)) (ω : Co n Z) : Prop := ∀ x y, x ∈ Sp ω → y ∈ Sp ω → Nr 1 x y → x ∈ K → y ∈ K

theorem d_rs {K : Set (Pt n)} {ω : Co n Z} (hK : Sat K ω) {x : Pt n} {A : Finset ι} {y : Pt n} (hy : Cp x A y) (h1 : y ∈ Sp ω) (h2 : y ∈ K) :
    d (rs K ω) x A = d ω x A := d_congr_cp fun z hz B => by
  unfold rs; split_ifs with h
  · rfl
  · exact (not_sp (fun h' => h (hK y z h1 h' (hy.near hz) h2)) B).symm

theorem d_rs_zero {K : Set (Pt n)} {ω : Co n Z} {x : Pt n} {A : Finset ι} (h : ∀ y, Cp x A y → y ∈ Sp ω → y ∉ K) : d (rs K ω) x A = 0 :=
  d_eq_zero_cp fun y hy h' => h y hy (sp_rs K ω h').1 (sp_rs K ω h').2

theorem d_rs_closed {K : Set (Pt n)} {ω : Co n Z} (hK : Sat K ω) (hd : d ω = 0) : d (rs K ω) = 0 := by
  funext x A
  by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp ω ∧ y ∈ K
  · obtain ⟨y, h1, h2, h3⟩ := h
    rw [d_rs hK h1 h2 h3, hd]
  · push Not at h
    exact d_rs_zero h

/-! ## Filling -/

theorem deg_zero (k : ℤ) : Deg k (0 : Co n Z) := fun _ _ h => absurd rfl h

theorem deg_sum {J : Type*} (s : Finset J) {k : ℤ} {f : J → Co n Z} (h : ∀ j ∈ s, Deg k (f j)) : Deg k (∑ j ∈ s, f j) := by
  intro x A hA
  rw [Finset.sum_apply, Finset.sum_apply] at hA
  obtain ⟨j, hj, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  exact h j hj x A h1

theorem d_deg {ω : Co n Z} {k : ℤ} (h : Deg k ω) : Deg (k + 1) (d ω) := fun x A hA => by
  obtain ⟨a, ha, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
  have h2 := card_erase_add_one ha
  by_cases h3 : ω x (A.erase a) = 0
  · have := h _ _ (fun h4 => h1 (by rw [h3, h4, sub_zero, smul_zero]) : ω (sh x a) (A.erase a) ≠ 0)
    omega
  · have := h _ _ h3; omega

/-- **Filling below the top degree.** -/
theorem exists_fill {ω : Co n Z} {k : ℤ} (hω : Deg k ω) (hk : k < Fintype.card ι) (hd : d ω = 0) {S : Set (Pt n)} (hS : Sp ω ⊆ S) {ρ : ℕ}
    (ht : Tame 1 ρ S) (hn : ∀ i, 2 * ρ + 2 < n i) : ∃ η : Co n Z, Deg (k - 1) η ∧ d η = ω ∧ Sp η ⊆ Nb (ρ + 1) S := by
  classical
  let s : Setoid (Pt n) := ⟨Ch 1 S, fun _ => .refl, fun h => h.symm, fun h h' => h.trans h'⟩
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  let K : Quotient s → Set (Pt n) := fun q => {x | (⟦x⟧ : Quotient s) = q}
  have sat : ∀ q, Sat (K q) ω := fun q x y hx hy hxy hq => by
    have : (⟦y⟧ : Quotient s) = ⟦x⟧ := Quotient.sound (Ch.symm (.single ⟨hS hx, hS hy, hxy⟩))
    exact this.trans hq
  have piece : ∀ q, ∃ η : Co n Z, Deg (k - 1) η ∧ d η = rs (K q) ω ∧ Sp η ⊆ Nb (ρ + 1) S := fun q => by
    by_cases h0 : ∃ z, z ∈ Sp ω ∧ z ∈ K q
    · obtain ⟨z, hz, hzq⟩ := h0
      obtain ⟨η, h1, h2, h3⟩ := box_exact (z := fun i => z i - ((ρ + 1 : ℕ) : ZMod (n i))) hn hk (rs_deg (K := K q) hω)
        (d_rs_closed (sat q) hd) (fun x A hA => by
          have hx := sp_rs _ _ ⟨A, hA⟩
          exact inside_of_nr (ht x z (Quotient.exact (hx.2.trans hzq.symm))) hn A)
      exact ⟨η, h1, h3, fun x ⟨A, hA⟩ => ⟨z, hS hz, nr_of_inside (h2 x A hA)⟩⟩
    · push Not at h0
      refine ⟨0, deg_zero _, ?_, fun x ⟨A, h⟩ => absurd rfl h⟩
      rw [d_zero]; funext x A
      by_contra h
      have := sp_rs _ _ (⟨A, Ne.symm h⟩ : x ∈ Sp (rs (K q) ω))
      exact h0 x this.1 this.2
  choose η h1 h2 h3 using piece
  refine ⟨∑ q, η q, deg_sum _ fun q _ => h1 q, ?_, fun x ⟨A, hA⟩ => ?_⟩
  · rw [d_sum, sum_congr rfl fun q _ => h2 q]
    funext x A
    rw [Finset.sum_apply, Finset.sum_apply, sum_eq_single (⟦x⟧ : Quotient s)]
    · exact if_pos rfl
    · exact fun q _ hq => if_neg fun h => hq (Eq.symm h)
    · exact fun h => absurd (mem_univ _) h
  · rw [Finset.sum_apply, Finset.sum_apply] at hA
    obtain ⟨q, -, h⟩ := exists_ne_zero_of_sum_ne_zero hA
    exact h3 q ⟨A, h⟩

/-- **Cutting a primitive down** to the neighbourhood of its coboundary. -/
theorem exists_drop {ω η₀ : Co n Z} {k : ℤ} (hη : Deg k η₀) (hd : d η₀ = ω) {S S' : Set (Pt n)} (hS : Sp ω ⊆ S) (hSS : S ⊆ S') (hS' : Sp η₀ ⊆ S')
    {ρ : ℕ} (ht : Tame 1 ρ S') : ∃ η : Co n Z, Deg k η ∧ d η = ω ∧ Sp η ⊆ Nb ρ S := by
  let K : Set (Pt n) := {x | ∃ y ∈ S, Ch 1 S' y x}
  have sat : Sat K η₀ := fun x y hx hy hxy ⟨z, hz, h⟩ => ⟨z, hz, h.tail ⟨hS' hx, hS' hy, hxy⟩⟩
  refine ⟨rs K η₀, rs_deg hη, ?_, fun x h => ?_⟩
  · funext x A
    by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp η₀ ∧ y ∈ K
    · obtain ⟨y, h1, h2, h3⟩ := h
      rw [d_rs sat h1 h2 h3, hd]
    · push Not at h
      rw [d_rs_zero h]
      by_contra hn
      have hx : x ∈ S := hS ⟨A, Ne.symm hn⟩
      refine hn ?_
      rw [← hd]
      exact (d_eq_zero_cp fun y hy h' => h y hy h' ⟨x, hx, .single ⟨hSS hx, hS' h', Cp.near (Or.inl rfl) hy⟩⟩).symm
  · obtain ⟨-, y, hy, h⟩ := sp_rs K η₀ h
    exact ⟨y, hy, (ht _ _ h).symm⟩

/-- A closed cochain with tame support has no periods. -/
theorem period_tame {ω : Co n Z} {k : ℤ} (hω : Deg k ω) (hk : k < Fintype.card ι) (hd : d ω = 0) {S : Set (Pt n)} (hS : Sp ω ⊆ S) {ρ : ℕ}
    (ht : Tame 1 ρ S) (hn : ∀ i, 2 * ρ + 2 < n i) (B : Finset ι) : period ω B = 0 := by
  obtain ⟨η, -, h, -⟩ := exists_fill hω hk hd hS ht hn
  rw [← h, period_d]

/-- **Two scales.** `v` has short pieces, which may be dense. `X` is tame on a larger scale. If the sum is closed it has no periods. -/
theorem period_two {v X : Co n Z} {k : ℤ} (hv : Deg k v) (hX : Deg k X) (hk : k < Fintype.card ι) (hd : d (v + X) = 0) {S T : Set (Pt n)}
    (hS : Sp v ⊆ S) (hT : Sp X ⊆ T) {r ρ : ℕ} (hr : Tame 1 r S) (hρ : Tame 1 ρ (Nb (r + 1) T)) (rn : ∀ i, 2 * r + 2 < n i)
    (hn : ∀ i, 2 * ρ + 2 < n i) (B : Finset ι) : period (v + X) B = 0 := by
  let K : Set (Pt n) := {x | ∃ y ∈ T, ∃ z, Nr 1 z y ∧ Ch 1 S z x}
  have sat : Sat K v := fun x y hx hy hxy ⟨t, ht, z, hz, h⟩ => ⟨t, ht, z, hz, h.tail ⟨hS hx, hS hy, hxy⟩⟩
  have satc : Sat Kᶜ v := fun x y hx hy hxy h h' => h (sat y x hy hx hxy.symm h')
  have split : v = rs K v + rs Kᶜ v := by
    funext x A
    by_cases h : x ∈ K <;> simp [rs, h]
  have dv : ∀ x A, d v x A = - d X x A := fun x A => by
    have h := congrFun (congrFun hd x) A
    rw [d_add] at h
    exact eq_neg_of_add_eq_zero_left h
  have c2 : d (rs Kᶜ v) = 0 := by
    funext x A
    by_cases h : ∃ y, Cp x A y ∧ y ∈ Sp v ∧ y ∈ Kᶜ
    · obtain ⟨y, h1, h2, h3⟩ := h
      rw [d_rs satc h1 h2 h3, dv]
      exact neg_eq_zero.2 (d_eq_zero_cp fun z hz h' => h3 ⟨z, hT h', y, h1.near hz, .refl⟩)
    · push Not at h
      exact d_rs_zero h
  have p2 : period (rs Kᶜ v) B = 0 := period_tame (rs_deg hv) hk c2 ((sp_rs _ _).trans (Set.inter_subset_left.trans hS)) hr rn B
  have e : v + X = (rs K v + X) + rs Kᶜ v := by nth_rewrite 1 [split]; abel
  have c1 : d (rs K v + X) = 0 := by
    have := hd
    rw [e, d_add, c2, add_zero] at this; exact this
  rw [e, period_add, p2, add_zero]
  refine period_tame ((rs_deg hv).add hX) hk c1 ((sp_add _ _).trans (Set.union_subset (fun x hx => ?_) (hT.trans (subset_nb _ _)))) hρ hn B
  obtain ⟨-, t, ht, z, hz, h⟩ := sp_rs _ _ hx
  exact ⟨t, ht, (hr _ _ h).symm.trans hz⟩

end General

/-! ## Slices -/

open YangMills.FluxBridge (Sd ins ins_same ins_succ ins_eta up not_mem_up mem_up dn dn_up dn_insert cell_cases up_erase sh_ins sh_ins_time rem_ins card_up mem_plane nr_ins sh2 Tame.sh2)

variable {n : Fin 4 → ℕ} [∀ i, NeZero (n i)] {Z : Type} [AddCommGroup Z]

theorem sn_sq {ι : Type} [LinearOrder ι] (a : ι) (A : Finset ι) : sn a A * sn a A = 1 := by
  rw [sn, ← pow_add]; exact Even.neg_one_pow ⟨_, rfl⟩

theorem sn_up (a : Fin 4) (A : Finset (Fin 3)) (k : Fin 3) : sn (a.succAbove k) (up a A) = sn k A := by
  have : (up a A).filter (· < a.succAbove k) = up a (A.filter (· < k)) := by
    ext i
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · simp [not_mem_up]
    · simp [mem_up, Fin.succAbove_lt_succAbove_iff]
  rw [sn, this, card_up, sn]

/-- The sign of the time axis in the cell over `A`. -/
def ts (a : Fin 4) (A : Finset (Fin 3)) : ℤ := sn a (insert a (up a A))

theorem ts_sq (a : Fin 4) (A : Finset (Fin 3)) : ts a A * ts a A = 1 := sn_sq _ _

theorem ts_mul (a : Fin 4) (A : Finset (Fin 3)) {k : Fin 3} (hk : k ∈ A) :
    ts a A * sn (a.succAbove k) (insert a (up a A)) = -(sn k A * ts a (A.erase k)) := by
  have h := sn_erase (mem_insert_self a (up a A)) (mem_insert_of_mem ((mem_up a A k).2 hk)) (Fin.succAbove_ne a k).symm
  rw [erase_insert (not_mem_up a A), sn_up, erase_insert_of_ne (Fin.succAbove_ne a k).symm, up_erase] at h
  change ts a A * sn k A + sn (a.succAbove k) (insert a (up a A)) * ts a (A.erase k) = 0 at h
  have h1 := ts_sq a A
  have h2 := ts_sq a (A.erase k)
  generalize sn (a.succAbove k) (insert a (up a A)) = x at h ⊢
  generalize ts a (A.erase k) = y at h h2 ⊢
  generalize ts a A = z at h h1 ⊢
  generalize sn k A = w at h ⊢
  linear_combination z * y * h - z * x * h2 - w * y * h1

/-- The cochain in the slice `t`. -/
def sl (a : Fin 4) (ω : Co n Z) (t : ZMod (n a)) : Co (Sd n a) Z := fun y A => ω (ins a t y) (up a A)
/-- The cochain on the step from `t` to `t + 1`, with the time axis first. -/
def st (a : Fin 4) (ω : Co n Z) (t : ZMod (n a)) : Co (Sd n a) Z := fun y A => ts a A • ω (ins a t y) (insert a (up a A))

theorem ts_smul_inj (a : Fin 4) (A : Finset (Fin 3)) {z w : Z} (h : ts a A • z = ts a A • w) : z = w := by
  have := congrArg (ts a A • ·) h
  simpa only [smul_smul, ts_sq, one_smul] using this

theorem st_ne {a : Fin 4} {ω : Co n Z} {t : ZMod (n a)} {y : Pt (Sd n a)} {A : Finset (Fin 3)} : st a ω t y A ≠ 0 ↔ ω (ins a t y) (insert a (up a A)) ≠ 0 := by
  refine not_congr ⟨fun h => ts_smul_inj a A (h.trans (smul_zero _).symm), fun h => ?_⟩
  rw [st, h, smul_zero]

theorem co_ext (a : Fin 4) {ω η : Co n Z} (h : ∀ t, sl a ω t = sl a η t) (h' : ∀ t, st a ω t = st a η t) : ω = η := by
  funext x A
  rw [← ins_eta a x]
  rcases cell_cases a A with hA | hA <;> rw [hA]
  · exact congrFun (congrFun (h (x a)) _) _
  · exact ts_smul_inj a _ (congrFun (congrFun (h' (x a)) _) _)

theorem sl_add (a : Fin 4) (ω η : Co n Z) (t : ZMod (n a)) : sl a (ω + η) t = sl a ω t + sl a η t := rfl
theorem sl_sub (a : Fin 4) (ω η : Co n Z) (t : ZMod (n a)) : sl a (ω - η) t = sl a ω t - sl a η t := rfl
theorem st_add (a : Fin 4) (ω η : Co n Z) (t : ZMod (n a)) : st a (ω + η) t = st a ω t + st a η t := by funext y A; exact smul_add _ _ _
theorem st_sub (a : Fin 4) (ω η : Co n Z) (t : ZMod (n a)) : st a (ω - η) t = st a ω t - st a η t := by funext y A; exact smul_sub _ _ _

theorem sl_d (a : Fin 4) (ω : Co n Z) (t : ZMod (n a)) : sl a (d ω) t = d (sl a ω t) := by
  funext y A
  show ∑ i ∈ up a A, _ = _
  rw [up, sum_map]
  refine sum_congr rfl fun k _ => ?_
  show sn (a.succAbove k) (up a A) • (ω (sh _ (a.succAbove k)) ((up a A).erase (a.succAbove k)) - ω _ ((up a A).erase (a.succAbove k))) = _
  rw [up_erase, sh_ins, sn_up]; rfl

/-- **The coboundary on a step**, for every time axis. -/
theorem st_d (a : Fin 4) (ω : Co n Z) (t : ZMod (n a)) : st a (d ω) t = sl a ω (t + 1) - sl a ω t - d (st a ω t) := by
  funext y A
  show ts a A • ∑ i ∈ insert a (up a A), _ = _
  rw [sum_insert (not_mem_up a A), erase_insert (not_mem_up a A), sh_ins_time, smul_add, smul_smul]
  have : ts a A • ∑ i ∈ up a A, sn i (insert a (up a A)) • (ω (sh (ins a t y) i) ((insert a (up a A)).erase i) - ω (ins a t y) ((insert a (up a A)).erase i)) =
      - d (st a ω t) y A := by
    rw [up, sum_map, smul_sum, d, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    show ts a A • sn (a.succAbove k) (insert a (up a A)) • (ω (sh _ (a.succAbove k)) ((insert a (up a A)).erase (a.succAbove k)) -
      ω _ ((insert a (up a A)).erase (a.succAbove k))) = _
    rw [erase_insert_of_ne (Fin.succAbove_ne a k).symm, up_erase, sh_ins, smul_smul, ts_mul a A hk, neg_smul, mul_smul, smul_sub (ts a _)]; rfl
  rw [this, show ts a A * sn a (insert a (up a A)) = 1 from ts_sq a A, one_smul]
  show _ = ω _ _ - ω _ _ - d (st a ω t) y A
  abel

/-- The cochain with given slices and steps. -/
def asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a) Z) : Co n Z := fun x A =>
  if a ∈ A then ts a (dn a A) • e (x a) (fun k => x (a.succAbove k)) (dn a A) else w (x a) (fun k => x (a.succAbove k)) (dn a A)

theorem sl_asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a) Z) (t : ZMod (n a)) : sl a (asm a w e) t = w t := by
  funext y A
  simp only [sl, asm, if_neg (not_mem_up a A), ins_same, rem_ins, dn_up]
theorem st_asm (a : Fin 4) (w e : ZMod (n a) → Co (Sd n a) Z) (t : ZMod (n a)) : st a (asm a w e) t = e t := by
  funext y A
  simp only [st, asm, if_pos (mem_insert_self a _), ins_same, rem_ins, dn_insert, smul_smul, ts_sq, one_smul]

theorem deg_asm {a : Fin 4} {w e : ZMod (n a) → Co (Sd n a) Z} {k : ℤ} (hw : ∀ t, Deg k (w t)) (he : ∀ t, Deg (k - 1) (e t)) : Deg k (asm a w e) := by
  intro x A hA
  unfold asm at hA
  split_ifs at hA with h
  · have h1 := he _ _ _ fun h0 => hA (by rw [h0, smul_zero])
    have h2 : #A = #(dn a A) + 1 := by
      rcases cell_cases a A with h3 | h3
      · rw [h3] at h; exact absurd h (not_mem_up a _)
      · conv_lhs => rw [h3]
        rw [card_insert_of_notMem (not_mem_up a _), card_up]
    omega
  · have h1 := hw _ _ _ hA
    have h2 : #A = #(dn a A) := by
      rcases cell_cases a A with h3 | h3
      · conv_lhs => rw [h3]
        rw [card_up]
      · exact absurd (h3 ▸ mem_insert_self a _) h
    omega

theorem sl_deg {a : Fin 4} {ω : Co n Z} {k : ℤ} (h : Deg k ω) (t : ZMod (n a)) : Deg k (sl a ω t) := fun y A hA => by
  rw [← card_up a A]; exact h _ _ hA
theorem st_deg {a : Fin 4} {ω : Co n Z} {k : ℤ} (h : Deg k ω) (t : ZMod (n a)) : Deg (k - 1) (st a ω t) := fun y A hA => by
  have := h _ _ (st_ne.1 hA)
  rw [card_insert_of_notMem (not_mem_up a _), card_up] at this
  push_cast at this; omega

/-! ## Periods -/

theorem period_up (a : Fin 4) (ω : Co n Z) (B : Finset (Fin 3)) : period ω (up a B) = period (sl a ω 0) B := by
  symm
  refine sum_bij (fun y _ => ins a 0 y) (fun y hy => ?_) (fun y _ y' _ h => ?_) (fun x hx => ?_) fun y _ => rfl
  · rw [mem_plane] at hy ⊢
    intro i hi
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · exact ins_same _ _ _
    · rw [ins_succ]; exact hy k fun h => hi ((mem_up a B k).2 h)
  · rw [← rem_ins a 0 y, h, rem_ins]
  · rw [mem_plane] at hx
    refine ⟨fun k => x (a.succAbove k), mem_plane.2 fun k hk => hx _ fun h => hk ((mem_up a B k).1 h), ?_⟩
    rw [← hx a (not_mem_up a B)]; exact ins_eta a x

theorem period_time (a : Fin 4) (ω : Co n Z) (B : Finset (Fin 3)) : ∑ t, period (st a ω t) B = ts a B • period ω (insert a (up a B)) := by
  unfold period
  rw [← sum_product', smul_sum]
  refine sum_bij (fun p _ => ins a p.1 p.2) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun x hx => ?_) fun y _ => rfl
  · have hy := (mem_product.1 hp).2
    rw [mem_plane] at hy ⊢
    intro i hi
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨k, rfl⟩
    · exact absurd (mem_insert_self _ _) hi
    · rw [ins_succ]; exact hy k fun h => hi (mem_insert_of_mem ((mem_up a B k).2 h))
  · refine Prod.ext ?_ ?_
    · rw [← ins_same a p.1 p.2, h, ins_same]
    · rw [← rem_ins a p.1 p.2, h, rem_ins]
  · rw [mem_plane] at hx
    refine ⟨(x a, fun k => x (a.succAbove k)), mem_product.2 ⟨mem_univ _, mem_plane.2 fun k hk => hx _ fun h => ?_⟩, ins_eta a x⟩
    rcases mem_insert.1 h with h | h
    · exact Fin.succAbove_ne a k h
    · exact hk ((mem_up a B k).1 h)

theorem period_zero {ι : Type} [Fintype ι] [LinearOrder ι] {n : ι → ℕ} [∀ i, NeZero (n i)] (B : Finset ι) : period (0 : Co n Z) B = 0 := by simp [period]

/-- The periods of the slices of a closed cochain do not depend on the time. -/
theorem period_const (a : Fin 4) {ω : Co n Z} (hd : d ω = 0) (B : Finset (Fin 3)) (t : ZMod (n a)) : period (sl a ω t) B = period (sl a ω 0) B := by
  have step : ∀ t, period (sl a ω (t + 1)) B = period (sl a ω t) B := fun t => by
    have h := congrArg (fun η => period η B) (st_d a ω t)
    have h0 : st a (d ω) t = 0 := by rw [hd]; funext y A; exact smul_zero _
    simp only [h0, period_sub, period_d, sub_zero, period_zero] at h
    exact (sub_eq_zero.1 h.symm)
  have key : ∀ j : ℕ, period (sl a ω (j : ZMod (n a))) B = period (sl a ω 0) B := fun j => by
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ, step, ih]
  rw [← ZMod.natCast_zmod_val t]; exact key _

/-! ## The flux of a slice and of a step -/

section Flux
variable {m : Fin 3 → ℕ} [∀ i, NeZero (m i)]

open Classical in
/-- A fixed way to join the charges of a slice. -/
def jn (r : ℕ) (θ : Co m Z) : Co m Z := if h : ∃ q, Deg 2 q ∧ d q = θ ∧ Sp q ⊆ Nb r (Sp θ) then h.choose else 0

theorem jn_deg (r : ℕ) (θ : Co m Z) : Deg 2 (jn r θ) := by
  unfold jn; split_ifs with h
  · exact h.choose_spec.1
  · exact deg_zero _

/-- **The magnetic flux of a slice.** -/
def mag (r : ℕ) (w : Co m Z) : Finset (Fin 3) → Z := fun B => period (w - jn r (d w)) B

/-- A change of the lift does not change the magnetic flux. -/
theorem mag_add_d (r : ℕ) (w τ : Co m Z) : mag r (w + d τ) = mag r w := by
  funext B
  unfold mag
  rw [d_add, d_d, add_zero, period_sub, period_add, period_d, add_zero, ← period_sub]

/-- The lines that leave the slab between two slices. -/
def lk (w e w' : Co m Z) : Co m Z := w' - w - d e

/-- The loops of a step. -/
def lp (r : ℕ) (w e w' : Co m Z) : Co m Z := jn r (d w') - jn r (d w) - lk w e w'

/-- Where the lines of a step are. -/
def wh (w e w' : Co m Z) : Set (Pt m) := Sp (d w) ∪ Sp (d w') ∪ Sp (lk w e w')

/-- The fillings of the loops of a step. -/
def Fil (r s : ℕ) (w e w' q : Co m Z) : Prop := Deg 1 q ∧ d q = lp r w e w' ∧ Sp q ⊆ Nb s (wh w e w')

/-- `v` is the flux through the step along `k` for every filling. -/
def IsEle (r s : ℕ) (w e w' : Co m Z) (k : Fin 3) (v : Z) : Prop := (∃ q, Fil r s w e w' q) ∧ ∀ q, Fil r s w e w' q → period (e - q) {k} = v

open Classical in
/-- **The electric flux of a step**: the value that all fillings give, and `0` if there is no such value. -/
def ele (r s : ℕ) (w e w' : Co m Z) : Fin 3 → Z := fun k => if h : ∃ v, IsEle r s w e w' k v then h.choose else 0

theorem IsEle.eq {r s : ℕ} {w e w' : Co m Z} {k : Fin 3} {v : Z} (h : IsEle r s w e w' k v) : ele r s w e w' k = v := by
  have h1 : ∃ v, IsEle r s w e w' k v := ⟨v, h⟩
  obtain ⟨q, hq⟩ := h.1
  unfold ele; rw [dif_pos h1, ← h1.choose_spec.2 q hq, h.2 q hq]

theorem Fil.neg {r s : ℕ} {w e w' q : Co m Z} (h : Fil r s w e w' q) : Fil r s w' (-e) w (-q) := by
  have h1 : lk w' (-e) w = - lk w e w' := by unfold lk; rw [d_neg]; abel
  refine ⟨h.1.neg, ?_, ?_⟩
  · rw [d_neg, h.2.1]; unfold lp; rw [h1]; abel
  · have : wh w' (-e) w = wh w e w' := by unfold wh; rw [h1, sp_neg, Set.union_comm (Sp (d w'))]
    rw [sp_neg, this]; exact h.2.2

theorem IsEle.neg {r s : ℕ} {w e w' : Co m Z} {k : Fin 3} {v : Z} (h : IsEle r s w e w' k v) : IsEle r s w' (-e) w k (-v) := by
  refine ⟨h.1.imp' _ fun q hq => hq.neg, fun q hq => ?_⟩
  have h1 := hq.neg
  rw [neg_neg] at h1
  rw [← h.2 _ h1, period_sub, period_sub, eq_neg_iff_add_eq_zero, ← period_sub, ← period_sub, ← period_add]
  rw [show -e - q + (e - -q) = 0 by abel, period_zero]

/-- **Reflection reverses the electric flux of a step.** -/
theorem ele_neg (r s : ℕ) (w e w' : Co m Z) : ele r s w' (-e) w = - ele r s w e w' := by
  funext k
  by_cases h : ∃ v, IsEle r s w e w' k v
  · obtain ⟨v, h⟩ := h
    rw [Pi.neg_apply, h.eq, h.neg.eq]
  · have h' : ¬ ∃ v, IsEle r s w' (-e) w k v := fun ⟨v, h1⟩ => h ⟨-v, by have := h1.neg; rwa [neg_neg] at this⟩
    rw [Pi.neg_apply, ele, ele, dif_neg h, dif_neg h', neg_zero]

end Flux

/-! ## The closed cochain -/

/-- A closed 1-cochain of a slice near a tame set has no periods. -/
theorem period_step (a : Fin 4) {c : Co (Sd n a) Z} (hc : Deg 1 c) (hd : d c = 0) (t : ZMod (n a)) {S : Set (Pt n)} (hS : ∀ y ∈ Sp c, ins a t y ∈ S) {ρ : ℕ}
    (T : Tame 1 ρ S) (hn : ∀ i, 2 * ρ + 2 < n i) (B : Finset (Fin 3)) : period c B = 0 := by
  classical
  let e : ZMod (n a) → Co (Sd n a) Z := fun s => if s = t then c else 0
  have e0 : ∀ s, d (e s) = 0 ∧ Deg 1 (e s) := fun s => by
    simp only [e]; split_ifs
    exacts [⟨hd, hc⟩, ⟨d_zero, deg_zero _⟩]
  have p := period_tame (ω := asm a 0 e) (k := 2) (S := S) (deg_asm (fun _ => deg_zero _) fun s => (e0 s).2) (by simp) (co_ext a (fun s => by
    rw [sl_d, sl_asm]; exact d_zero) fun s => by
      rw [st_d, sl_asm, sl_asm, st_asm, (e0 s).1]; funext y A
      show (0 : Z) - 0 - 0 = ts a A • (0 : Z)
      simp) (fun x ⟨A, hA⟩ => by
      unfold asm at hA
      split_ifs at hA with h
      · have h1 : e (x a) (fun k => x (a.succAbove k)) (dn a A) ≠ 0 := fun h0 => hA (by rw [h0, smul_zero])
        simp only [e] at h1
        split_ifs at h1 with h2
        · rw [← ins_eta a x, h2]; exact hS _ ⟨_, h1⟩
        · exact absurd rfl h1
      · exact absurd rfl hA) T hn (insert a (up a B))
  have q := period_time a (asm a 0 e) B
  rw [p, smul_zero] at q
  rw [← q, sum_congr rfl fun s _ => by rw [st_asm], sum_eq_single t]
  · simp [e]
  · intro s _ hs; simp only [e, if_neg hs]; exact period_zero _
  · exact fun h => absurd (mem_univ _) h

/-- **The flux of a configuration with short lines.** `ts a {k}` is `1` if the time axis comes before the axis `k`, and `-1` if it comes after it. -/
theorem exists_flux (a : Fin 4) {ω : Co n Z} (hω : Deg 2 ω) {J : Set (Pt n)} (hJ : Sp (d ω) ⊆ J) {ρ₁ ρ₂ ρ₃ ρ₄ : ℕ} (T1 : Tame 1 ρ₁ J)
    (T2 : Tame 2 ρ₂ (Nb (ρ₁ + 1) (Sp (d ω)))) (T3 : Tame 2 ρ₃ (Nb (ρ₂ + 1) J)) (T4 : Tame 1 ρ₄ (Nb (ρ₂ + ρ₃ + 1) J)) (hn : ∀ i, 2 * ρ₁ + 2 < n i)
    (hn3 : ∀ i, 2 * ρ₃ + 2 < n i) (hn4 : ∀ i, 2 * ρ₄ + 2 < n i) :
    ∃ Q : Co n Z, Deg 2 Q ∧ d (ω - Q) = 0 ∧ Sp Q ⊆ Nb (ρ₂ + ρ₃ + 2) J ∧
      (∀ t B, mag ρ₂ (sl a ω t) B = period (ω - Q) (up a B)) ∧
      ∀ k, ∑ t, ele ρ₂ (ρ₃ + 1 + ρ₂) (sl a ω t) (st a ω t) (sl a ω (t + 1)) k = ts a {k} • period (ω - Q) {a, a.succAbove k} := by
  obtain ⟨η, e1, e2, e3⟩ := exists_fill (d_deg hω) (by simp) (d_d ω) (subset_refl (Sp (d ω))) (T1.mono hJ le_rfl le_rfl) hn
  have e1' : Deg 2 η := e1
  -- the slices
  have hq : ∀ t : ZMod (n a), ∃ q, Deg 2 q ∧ d q = d (sl a ω t) ∧ Sp q ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by
    refine exists_drop (S' := {y | ins a t y ∈ Nb (ρ₁ + 1) (Sp (d ω))}) (sl_deg e1' t) (by rw [← sl_d, e2, sl_d]) subset_rfl (fun y ⟨A, hA⟩ => ?_)
      (fun y ⟨A, hA⟩ => e3 ⟨up a A, hA⟩)
      ((T2.sh2 t).mono (fun y hy => Or.inl hy) le_rfl le_rfl)
    rw [← sl_d] at hA; exact subset_nb _ _ ⟨_, hA⟩
  have jq : ∀ t : ZMod (n a), d (jn ρ₂ (d (sl a ω t))) = d (sl a ω t) ∧ Sp (jn ρ₂ (d (sl a ω t))) ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by
    unfold jn; rw [dif_pos (hq t)]; exact (hq t).choose_spec.2
  -- the steps
  have lkd : ∀ t : ZMod (n a), lk (sl a ω t) (st a ω t) (sl a ω (t + 1)) = st a (d ω) t := fun t => (st_d a ω t).symm
  have wJ : ∀ t : ZMod (n a), wh (sl a ω t) (st a ω t) (sl a ω (t + 1)) ⊆ sh2 a J t := fun t => by
    unfold wh
    rw [lkd, ← sl_d, ← sl_d]
    rintro y ((⟨A, h⟩ | ⟨A, h⟩) | ⟨A, h⟩)
    exacts [Or.inl (hJ ⟨_, h⟩), Or.inr (hJ ⟨_, h⟩), Or.inl (hJ ⟨_, st_ne.1 h⟩)]
  have shn : ∀ (t : ZMod (n a)) (r : ℕ), Nb r (sh2 a J t) ⊆ sh2 a (Nb r J) t := fun t r y ⟨z, hz, h⟩ => by
    rcases hz with hz | hz
    · exact Or.inl ⟨_, hz, nr_ins (by rw [cd_self]; exact Nat.zero_le _) h⟩
    · exact Or.inr ⟨_, hz, nr_ins (by rw [cd_self]; exact Nat.zero_le _) h⟩
  have hp : ∀ t : ZMod (n a), ∃ q, Fil ρ₂ (ρ₃ + 1 + ρ₂) (sl a ω t) (st a ω t) (sl a ω (t + 1)) q := fun t => by
    have dk : Deg 2 (lk (sl a ω t) (st a ω t) (sl a ω (t + 1))) := by rw [lkd]; exact st_deg (d_deg hω) t
    obtain ⟨q, q1, q2, q3⟩ := exists_fill (ω := lp ρ₂ (sl a ω t) (st a ω t) (sl a ω (t + 1)))
      (S := Nb ρ₂ (wh (sl a ω t) (st a ω t) (sl a ω (t + 1)))) (ρ := ρ₃) (((jn_deg _ _).sub (jn_deg _ _)).sub dk) (by simp) (by
        unfold lp lk
        rw [d_sub, d_sub, (jq t).1, (jq (t + 1)).1, d_sub, d_sub, d_d, sub_zero, sub_self]) (by
        refine (sp_sub _ _).trans (Set.union_subset ((sp_sub _ _).trans (Set.union_subset ?_ ?_)) ?_)
        · exact (jq (t + 1)).2.trans (nb_mono le_rfl fun y h => Or.inl (Or.inr h))
        · exact (jq t).2.trans (nb_mono le_rfl fun y h => Or.inl (Or.inl h))
        · exact fun y h => subset_nb _ _ (Or.inr h))
      ((T3.sh2 t).mono (((nb_mono (Nat.le_succ _) (wJ t))).trans (shn t _)) le_rfl le_rfl) fun i => hn3 _
    exact ⟨q, q1, q2, q3.trans (nb_nb _ _ _)⟩
  choose p hp using hp
  -- the value of a step
  have val : ∀ t k, ele ρ₂ (ρ₃ + 1 + ρ₂) (sl a ω t) (st a ω t) (sl a ω (t + 1)) k = period (st a ω t - p t) {k} := fun t k => by
    refine IsEle.eq ⟨⟨p t, hp t⟩, fun q hq' => ?_⟩
    have h := period_step a (c := q - p t) (hq'.1.sub (hp t).1) (by rw [d_sub, hq'.2.1, (hp t).2.1, sub_self]) t (S := Nb (ρ₂ + ρ₃ + 1) J) (fun y hy => by
      have h1 : y ∈ Nb (ρ₃ + 1 + ρ₂) (wh (sl a ω t) (st a ω t) (sl a ω (t + 1))) := (sp_sub _ _ hy).elim (fun h => hq'.2.2 h) fun h => (hp t).2.2 h
      obtain ⟨z, hz, h2⟩ := nb_mono le_rfl (wJ t) h1
      rcases hz with hz | hz
      · exact ⟨_, hz, (nr_ins (by rw [cd_self]; exact Nat.zero_le _) h2).mono (by omega)⟩
      · exact ⟨_, hz, (nr_ins (r := ρ₃ + 1 + ρ₂) (by rw [cd_comm]; exact (cd_step t).trans (by omega)) h2).mono (by omega)⟩) T4 hn4 {k}
    rw [period_sub, sub_eq_zero] at h
    rw [period_sub, period_sub, h]
  obtain ⟨j, hj⟩ : ∃ j : ZMod (n a) → Co (Sd n a) Z, j = fun t => jn ρ₂ (d (sl a ω t)) := ⟨_, rfl⟩
  have jj : ∀ t, d (j t) = d (sl a ω t) ∧ Sp (j t) ⊆ Nb ρ₂ (Sp (d (sl a ω t))) := fun t => by rw [hj]; exact jq t
  have pp : ∀ t, d (p t) = j (t + 1) - j t - (sl a ω (t + 1) - sl a ω t - d (st a ω t)) ∧
      Sp (p t) ⊆ Nb (ρ₃ + 1 + ρ₂) (sh2 a J t) := fun t => by
    rw [hj]; exact ⟨(hp t).2.1, (hp t).2.2.trans (nb_mono le_rfl (wJ t))⟩
  have hd : d (ω - asm a j p) = 0 := by
    refine co_ext a (fun t => ?_) fun t => ?_
    · rw [sl_d, sl_sub, sl_asm, d_sub, (jj t).1, sub_self]; rfl
    · rw [st_d, st_sub, sl_sub, sl_sub, st_asm, sl_asm, sl_asm, d_sub, (pp t).1]
      funext y A
      show _ = ts a A • (0 : Z)
      rw [smul_zero]
      simp only [Pi.sub_apply]; abel
  refine ⟨asm a j p, deg_asm (fun t => by rw [hj]; exact jn_deg _ _) (fun t => (hp t).1), hd, ?_, fun t B => ?_, fun k => ?_⟩
  · rintro x ⟨A, hA⟩
    rw [← ins_eta a x] at hA ⊢
    generalize x a = t at hA ⊢
    generalize (fun k => x (a.succAbove k)) = y at hA ⊢
    rcases cell_cases a A with h | h <;> rw [h] at hA
    · have h1 : y ∈ Sp (sl a (asm a j p) t) := ⟨_, hA⟩
      rw [sl_asm] at h1
      obtain ⟨z, ⟨B, hz⟩, h2⟩ := (jj t).2 h1
      rw [← sl_d] at hz
      exact ⟨_, hJ ⟨_, hz⟩, (nr_ins (by rw [cd_self]; exact Nat.zero_le _) h2).mono (by omega)⟩
    · have h1 : y ∈ Sp (st a (asm a j p) t) := ⟨_, st_ne.2 hA⟩
      rw [st_asm] at h1
      obtain ⟨z, hz | hz, h2⟩ := (pp t).2 h1
      · exact ⟨_, hz, (nr_ins (by rw [cd_self]; exact Nat.zero_le _) h2).mono (by omega)⟩
      · exact ⟨_, hz, (nr_ins (r := ρ₃ + 1 + ρ₂) (by rw [cd_comm]; exact (cd_step t).trans (by omega)) h2).mono (by omega)⟩
  · rw [period_up, ← period_const a hd B t, sl_sub, sl_asm, hj]; rfl
  · have : ({a, a.succAbove k} : Finset (Fin 4)) = insert a (up a {k}) := by rw [up, map_singleton]; rfl
    rw [this, ← period_time]
    refine sum_congr rfl fun t _ => ?_
    rw [val, st_sub, st_asm]

end YangMills.FluxRare.Signed

#print axioms YangMills.FluxRare.Signed.period_two
#print axioms YangMills.FluxRare.Signed.ele_neg
#print axioms YangMills.FluxRare.Signed.exists_flux
