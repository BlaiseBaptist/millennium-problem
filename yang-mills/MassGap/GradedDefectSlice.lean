import MassGap.RefereeGraded

/-! # The magnetic flux of a slice

**The mass gap is not proved.** Everything here is about configurations; no measure appears.

`Fl` is the closed cochain of signs of a configuration, corrected in a box around every connected part of its bad cubes. Its
periods in the spatial planes are the magnetic flux. The corrections use cubes that are not in the slice, so it is not obvious that
the slice determines the flux.

* `period_res`: the flux may be read in the slice at any time;
* `flux_eq_of_slice`: **two configurations with a common slice have the same magnetic flux**, if the union of their bad cubes has
  short connected parts. The times of the slice may differ.

Without the last condition the statement is false. A row of monopoles around the torus can be paired in two ways, and the two fillings
differ by a string around the torus. So `lineRule` alone is not enough; the core is. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxReach
open Function Finset Cochain
open YangMills.LocalBox

namespace Cochain
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

/-- The cochain on the slice `x a = t`, constant along `a`. -/
def res (a : ι) (t : ZMod n) (ω : Co ι n) : Co ι n := fun x A => if a ∈ A then 0 else ω (update x a t) A

theorem res_of (a : ι) (t : ZMod n) (ω : Co ι n) (x : Pt ι n) {A : Finset ι} (h : a ∉ A) : res a t ω x A = ω (update x a t) A := if_neg h

theorem res_on (a : ι) (t : ZMod n) {k : ℤ} {ω : Co ι n} (h : Deg k ω) : On {a}ᶜ k (res a t ω) where
  sub x A hA := by
    unfold res at hA; split_ifs at hA with h1
    · exact absurd rfl hA
    · exact ⟨fun b hb => by simp only [mem_compl, mem_singleton]; rintro rfl; exact h1 hb, h _ _ hA⟩
  indep x A b hb s := by
    have : b = a := by simpa using hb
    subst this
    simp [res]

theorem d_res (a : ι) (t : ZMod n) (ω : Co ι n) (x : Pt ι n) {A : Finset ι} (h : a ∉ A) :
    d (res a t ω) x A = d ω (update x a t) A := by
  refine sum_congr rfl fun b hb => ?_
  have hba : b ≠ a := fun e => h (e ▸ hb)
  have h' : a ∉ A.erase b := fun e => h (mem_of_mem_erase e)
  rw [res_of a t ω x h', res_of a t ω _ h', sh_update_ne x hba]

/-- **A closed cochain has the same period in every slice.** -/
theorem period_res {a : ι} {ω : Co ι n} (hc : d ω = 0) {S : Finset ι} (hS : a ∉ S) (t : ZMod n) :
    period (res a t ω) S = period ω S := by
  have step : ∀ t : ZMod n, period (res a (t + 1) ω) S = period (res a t ω) S := fun t => by
    have h : ∑ x ∈ plane S, d ω (update x a t) (insert a S) = 0 := by rw [hc]; simp
    simp_rw [d_insert ω _ hS] at h
    rw [sum_add_distrib, sum_add_distrib, sum_comm] at h
    have z : ∑ b ∈ S, ∑ x ∈ plane S, (ω (update x a t) (insert a (S.erase b)) + ω (sh (update x a t) b) (insert a (S.erase b))) = 0 := by
      refine sum_eq_zero fun b hb => ?_
      have hba : b ≠ a := fun e => hS (e ▸ hb)
      simp_rw [sh_update_ne _ hba]
      rw [sum_add_distrib, sum_sh hb fun x => ω (update x a t) (insert a (S.erase b)), two]
    rw [z, add_zero] at h
    unfold period
    simp_rw [res_of a _ ω _ hS]
    simp_rw [sh_update_same] at h
    exact (CharTwo.add_eq_zero.1 h).symm
  have base : period (res a 0 ω) S = period ω S := sum_congr rfl fun x hx => by
    have : x a = 0 := (mem_filter.1 hx).2 a hS
    rw [res_of a _ ω _ hS, ← this, update_eq_self]
  have all : ∀ m : ℕ, period (res a (m : ZMod n) ω) S = period ω S := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero]; exact base
    | succ m ih => rw [Nat.cast_succ, step, ih]
  have := all t.val
  rwa [ZMod.natCast_zmod_val] at this

/-- `box_period` for cochains on the axes in `T`. -/
theorem box_period_on {T : Finset ι} {z : Pt ι n} {ℓ : ℕ} (hℓ : ℓ < n) {k : ℤ} (hk : k < #T) {ω : Co ι n} (hω : On T k ω)
    (hd : ClosedOn T ω) (hs : ∀ x A, ω x A ≠ 0 → ∀ a ∈ T, (x a - z a).val < ℓ ∧ (a ∉ A → 0 < (x a - z a).val)) {S : Finset ι}
    (hS : S ⊆ T) : period ω S = 0 := by
  have hsh : ∀ (x : Pt ι n) a w, sh (x + w) a = sh x a + w := fun x a w => by
    funext b; by_cases h : b = a
    · subst h; simp [sh]; ring
    · simp [sh, h]
  let ω' : Co ι n := fun x A => ω (x + z) A
  have d' : ∀ x A, d ω' x A = d ω (x + z) A := fun x A => sum_congr rfl fun a _ => by simp only [ω']; rw [hsh]
  have o' : On T k ω' := ⟨fun x A h => hω.sub _ _ h, fun x A b hb s => by
    have : update x b s + z = update (x + z) b (s + z b) := by
      funext c; by_cases h : c = b
      · subst h; simp
      · simp [h]
    simp only [ω']; rw [this]; exact hω.indep _ _ _ hb _⟩
  obtain ⟨η, -, -, h3⟩ := exists_primitive_box hℓ T k ω' o' hk (fun x A hA => by rw [d']; exact hd _ A hA)
    fun x A h a ha => by simpa using hs _ _ h a ha
  let η' : Co ι n := fun x A => η (x - z) A
  have e : ∀ x, d η' x S = ω x S := fun x => by
    have : d η' x S = d η (x - z) S := sum_congr rfl fun a _ => by
      simp only [η']; rw [sub_eq_add_neg, sub_eq_add_neg, ← hsh]
    rw [this, h3 _ S hS]; simp [ω']
  have : period ω S = period (d η') S := sum_congr rfl fun x _ => (e x).symm
  rw [this, period_d]

end Cochain

/-! ## Two configurations with a common slice -/

section Slice
variable {l : ℕ+}

abbrev tm : Axis := timeAxis

/-- A cube moved by `v`. -/
def mv (v : Site l) (c : Cube l) : Cube l := (c.1 + v, c.2)

theorem touch_mv (v : Site l) {c c' : Cube l} (h : Touch c c') : Touch (mv v c) (mv v c') := by
  obtain ⟨z, h1, h2⟩ := h
  refine ⟨z + v, h1.imp ?_ ?_, h2.imp ?_ ?_⟩ <;> intro h <;> simp only [mv, h] <;> abel

theorem conn_mv (v : Site l) {B W : Set (Cube l)} (hW : ∀ c ∈ B, mv v c ∈ W) {c c' : Cube l} (h : Conn B c c') :
    Conn W (mv v c) (mv v c') := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih => exact ih.tail ⟨hW _ h'.1, hW _ h'.2.1, touch_mv v h'.2.2⟩

/-- The part of `W` that contains the moved part `K`. -/
def home (W : Set (Cube l)) (v : Site l) (K : Finset (Cube l)) : Finset (Cube l) := by
  classical exact if h : K.Nonempty then part' W (mv v h.choose) else ∅

variable {B W : Set (Cube l)} {v : Site l} (hW : ∀ c ∈ B, mv v c ∈ W)
include hW

theorem home_eq {K : Finset (Cube l)} (hK : K ∈ parts B) {c : Cube l} (hc : c ∈ K) : home W v K = part' W (mv v c) := by
  have hne : K.Nonempty := ⟨c, hc⟩
  obtain ⟨h1, h2⟩ := part_eq hK hne.choose_spec
  have h3 : Conn B hne.choose c := mem_part'.1 (by rw [h2]; exact hc)
  have h4 := conn_mv v hW h3
  unfold home; rw [dif_pos hne]
  ext e
  rw [mem_part', mem_part']
  exact ⟨fun h => h4.symm.trans h, fun h => h4.trans h⟩

theorem home_mem {K : Finset (Cube l)} (hK : K ∈ parts B) : home W v K ∈ parts W := by
  obtain ⟨c, hc, rfl⟩ := mem_parts.1 hK
  rw [home_eq hW hK (mem_part'.2 .refl)]
  exact mem_parts.2 ⟨_, hW c hc, rfl⟩

omit hW in
/-- The corrections of one configuration near one part of `W`, on the slice at time `t`. -/
def corr (B W : Set (Cube l)) (v : Site l) (ω : Cl l) (t : ZMod l.val) (H : Finset (Cube l)) : Cl l := by
  classical exact ∑ K ∈ (parts B).filter fun K => home W v K = H, res (n := l.val) tm t (Q K (onK K (d ω)))

omit hW in
theorem on_sum {J : Type*} (s : Finset J) {T : Finset Axis} {k : ℤ} {f : J → Cl l} (h : ∀ j ∈ s, On (n := l.val) T k (f j)) :
    On (n := l.val) T k (∑ j ∈ s, f j) where
  sub x A hA := by
    rw [Finset.sum_apply, Finset.sum_apply] at hA
    obtain ⟨j, hj, h1⟩ := exists_ne_zero_of_sum_ne_zero hA
    exact (h j hj).sub x A h1
  indep x A b hb s' := by
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    exact sum_congr rfl fun j hj => (h j hj).indep x A b hb s'

omit hW in
theorem corr_on (ω : Cl l) (t : ZMod l.val) (H : Finset (Cube l)) : On (n := l.val) (co3 tm) 2 (corr B W v ω t H) :=
  on_sum _ fun K _ => res_on _ _ (Q_deg K _)

/-- All corrections near one part of `W` lie in one box. -/
theorem corr_near (hv : ∀ a, a ≠ tm → v a = 0) {n : ℕ} (hd : ∀ K ∈ parts B, diam K < n) (hdW : ∀ K ∈ parts W, diam K < n) {ω : Cl l} {t : ZMod l.val}
    {H : Finset (Cube l)} {x : Site l} {A : Finset Axis} (h : corr B W v ω t H x A ≠ 0) {a : Axis} (ha : a ≠ tm) :
    cdist (x a) (ctr H a) ≤ 2 * n := by
  classical
  unfold corr at h
  rw [Finset.sum_apply, Finset.sum_apply] at h
  obtain ⟨K, hK0, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  have hK : K ∈ parts B := (mem_filter.1 hK0).1
  have hKH := (mem_filter.1 hK0).2
  clear hK0
  subst hKH
  unfold res at h1; split_ifs at h1 with h2
  · exact absurd rfl h1
  have h3 := Q_around K _ _ _ h1 a
  rw [update_of_ne ha] at h3
  have hne : K.Nonempty := by obtain ⟨c, hc, rfl⟩ := mem_parts.1 hK; exact ⟨c, mem_part'.2 .refl⟩
  have hctr : ctr K = hne.choose.1 := dif_pos hne
  have hH := home_mem hW hK
  have hc : mv v hne.choose ∈ home W v K := by rw [home_eq hW hK hne.choose_spec]; exact mem_part'.2 .refl
  have hneH : (home W v K).Nonempty := ⟨_, hc⟩
  have hctrH : ctr (home W v K) = hneH.choose.1 := dif_pos hneH
  have h4 := le_diam hc hneH.choose_spec a
  rw [← hctrH] at h4
  have h5 : (mv v hne.choose).1 a = ctr K a := by rw [hctr]; show _ + v a = _; rw [hv a ha, add_zero]
  rw [h5] at h4
  have := cdist_triangle (x a) (ctr K a) (ctr (home W v K) a)
  have := hd K hK; have := hdW _ hH
  omega

/-- The coboundary of the corrections. -/
theorem d_corr {ω : Cl l} (hω : Deg 2 ω) (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0) (hd : ∀ K ∈ parts B, 2 * diam K + 2 < l.val)
    (t : ZMod l.val) (H : Finset (Cube l)) (x : Site l) [Decidable (mv v (update x tm t, tm) ∈ H)] (hH : H ∈ parts W) :
    d (corr B W v ω t H) x (co3 tm) = if mv v (update x tm t, tm) ∈ H then d ω (update x tm t) (co3 tm) else 0 := by
  classical
  have hn : tm ∉ co3 tm := by simp [co3]
  set y := update x tm t with hy
  have e1 : ∀ K ∈ parts B, d (res (n := l.val) tm t (Q K (onK K (d ω)))) x (co3 tm) = if (y, tm) ∈ K then d ω y (co3 tm) else 0 := fun K hK => by
    rw [d_res tm t _ x hn]
    have h := exists_fill hω hB hK (hd K hK)
    have h2 : d (Q K (onK K (d ω))) = onK K (d ω) := by unfold Q; rw [dif_pos h]; exact h.choose_spec.2.2
    rw [h2, onK_co3]
  unfold corr
  rw [d_sum, Finset.sum_apply, Finset.sum_apply, sum_congr rfl fun K hK => e1 K (mem_filter.1 hK).1]
  by_cases hb : (y, tm) ∈ B
  · have hK0 : part' B (y, tm) ∈ parts B := mem_parts.2 ⟨_, hb, rfl⟩
    have hh := home_eq hW hK0 (mem_part'.2 .refl)
    by_cases hm : mv v (y, tm) ∈ H
    · rw [if_pos hm, sum_eq_single (part' B (y, tm)), if_pos (mem_part'.2 .refl)]
      · intro K hK hne
        exact if_neg fun h => hne (part_eq (mem_filter.1 hK).1 h).2.symm
      · intro h
        refine absurd (mem_filter.2 ⟨hK0, ?_⟩) h
        rw [hh]; exact (part_eq hH hm).2
    · rw [if_neg hm]
      refine sum_eq_zero fun K hK => if_neg fun h => hm ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hK
      rw [← h2, home_eq hW h1 h]; exact mem_part'.2 .refl
  · rw [hB _ _ hb]; simp

omit hW in
/-- **Two configurations with a common slice have the same flux in the spatial planes.** -/
theorem period_eq_of_slice {B B' W : Set (Cube l)} {ω ω' : Cl l} (hω : Deg 2 ω) (hω' : Deg 2 ω')
    (hB : ∀ x k, (x, k) ∉ B → d ω x (co3 k) = 0) (hB' : ∀ x k, (x, k) ∉ B' → d ω' x (co3 k) = 0) {t t' : ZMod l.val}
    (h0 : ∀ c ∈ B, mv 0 c ∈ W) (h1 : ∀ c ∈ B', mv (Pi.single tm (t - t')) c ∈ W) {n : ℕ} (hn : 4 * n + 2 < l.val)
    (hd : ∀ K ∈ parts B, diam K < n) (hd' : ∀ K ∈ parts B', diam K < n) (hdW : ∀ K ∈ parts W, diam K < n)
    (same : ∀ x A, tm ∉ A → ω (update x tm t) A = ω' (update x tm t') A) {S : Finset Axis} (hS : tm ∉ S) :
    period (n := l.val) (Fl B ω) S = period (n := l.val) (Fl B' ω') S := by
  classical
  set v : Site l := Pi.single tm (t - t') with hv
  have hv0 : ∀ a, a ≠ tm → v a = 0 := fun a ha => by rw [hv, Pi.single_eq_of_ne ha]
  have c1 : d (Fl B ω) = 0 := d_Fl hω hB fun K hK => by have := hd K hK; omega
  have c2 : d (Fl B' ω') = 0 := d_Fl hω' hB' fun K hK => by have := hd' K hK; omega
  rw [← period_res c1 hS t, ← period_res c2 hS t']
  have ST : S ⊆ co3 tm := fun a ha => by simp only [co3, mem_compl, mem_singleton]; rintro rfl; exact hS ha
  let E : Finset (Cube l) → Cl l := fun H => corr B W 0 ω t H + corr B' W v ω' t' H
  -- the sum of the two is a sum over the parts of `W`
  have split : ∀ {B0 : Set (Cube l)} {v0 : Site l} (_ : ∀ c ∈ B0, mv v0 c ∈ W) (ω0 : Cl l) (t0 : ZMod l.val),
      res (n := l.val) tm t0 (Fl B0 ω0) = res (n := l.val) tm t0 ω0 + ∑ H ∈ parts W, corr B0 W v0 ω0 t0 H := fun {B0 v0} hh ω0 t0 => by
    have e : ∑ H ∈ parts W, corr B0 W v0 ω0 t0 H = ∑ K ∈ parts B0, res (n := l.val) tm t0 (Q K (onK K (d ω0))) := by
      unfold corr
      exact sum_fiberwise_of_maps_to (fun K hK => home_mem hh hK) _
    rw [e]
    funext x A
    rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    by_cases hA : tm ∈ A
    · simp [res, hA]
    · simp only [res, if_neg hA]
      rw [Fl, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
  have sum0 : res (n := l.val) tm t (Fl B ω) + res (n := l.val) tm t' (Fl B' ω') = ∑ H ∈ parts W, E H := by
    rw [split h0, split h1, show ∑ H ∈ parts W, E H = ∑ H ∈ parts W, corr B W 0 ω t H + ∑ H ∈ parts W, corr B' W v ω' t' H from sum_add_distrib]
    have : res (n := l.val) tm t ω = res (n := l.val) tm t' ω' := funext fun x => funext fun A => by
      by_cases hA : tm ∈ A
      · simp [res, hA]
      · rw [res_of _ _ _ _ hA, res_of _ _ _ _ hA, same x A hA]
    rw [this]
    funext x A
    simp only [Pi.add_apply]
    linear_combination two (res (n := l.val) tm t' ω' x A)
  have zero : ∀ H ∈ parts W, period (n := l.val) (E H) S = 0 := fun H hH => by
    have on1 := corr_on (B := B) (W := W) (v := 0) ω t H
    have on2 := corr_on (B := B') (W := W) (v := v) ω' t' H
    refine box_period_on (z := fun a => ctr H a - ((2 * n + 1 : ℕ) : ZMod l.val)) (ℓ := 4 * n + 2) (T := co3 tm) (k := 2) hn (by decide)
      ⟨fun x A hA => ?_, fun x A b hb s => ?_⟩ (fun x A hA => ?_) (fun x A hA a ha => ?_) ST
    · by_cases h : corr B W 0 ω t H x A = 0
      · exact on2.sub x A fun h' => hA (by simp only [E, Pi.add_apply]; rw [h, h', add_zero])
      · exact on1.sub x A h
    · simp only [E, Pi.add_apply]; rw [on1.indep x A b hb s, on2.indep x A b hb s]
    · by_contra hne
      have hc : #A = 3 := by
        obtain ⟨a, ha, h2⟩ := exists_ne_zero_of_sum_ne_zero hne
        have h3 := card_erase_add_one ha
        have key : ∀ y, E H y (A.erase a) ≠ 0 → #(A.erase a) = 2 := fun y hy => by
          by_cases h : corr B W 0 ω t H y (A.erase a) = 0
          · exact_mod_cast (on2.sub y _ fun h' => hy (by simp only [E, Pi.add_apply]; rw [h, h', add_zero])).2
          · exact_mod_cast (on1.sub y _ h).2
        by_cases h4 : E H x (A.erase a) = 0
        · have := key _ fun h5 => h2 (by rw [h4, h5, add_zero]); omega
        · have := key _ h4; omega
      obtain rfl : A = co3 tm := eq_of_subset_of_card_le hA (by rw [hc]; decide)
      refine hne ?_
      have nt : tm ∉ co3 tm := by simp [co3]
      rw [show E H = corr B W 0 ω t H + corr B' W v ω' t' H from rfl, d_add, Pi.add_apply, Pi.add_apply,
        d_corr h0 hω hB (fun K hK => by have := hd K hK; omega) t H x hH,
        d_corr h1 hω' hB' (fun K hK => by have := hd' K hK; omega) t' H x hH]
      have e1 : mv v (update x tm t', tm) = mv 0 (update x tm t, tm) := by
        refine Prod.ext (funext fun a => ?_) rfl
        by_cases ha : a = tm
        · subst ha; simp [mv, hv]
        · simp [mv, hv, ha]
      have e2 : d ω (update x tm t) (co3 tm) = d ω' (update x tm t') (co3 tm) := by
        rw [← d_res tm t ω x nt, ← d_res tm t' ω' x nt]
        have : res (n := l.val) tm t ω = res (n := l.val) tm t' ω' := funext fun x => funext fun A => by
          by_cases hA : tm ∈ A
          · simp [res, hA]
          · rw [res_of _ _ _ _ hA, res_of _ _ _ _ hA, same x A hA]
        rw [this]
      rw [e1, e2]; exact two _
    · have hat : a ≠ tm := by simpa [co3] using ha
      have h2 : cdist (x a) (ctr H a) ≤ 2 * n := by
        by_cases h : corr B W 0 ω t H x A = 0
        · exact corr_near h1 hv0 hd' hdW (fun h' => hA (by simp only [E, Pi.add_apply]; rw [h, h', add_zero])) hat
        · exact corr_near h0 (fun _ _ => rfl) hd hdW h hat
      have h3 := val_of_cdist h2 (by omega)
      exact ⟨by have := h3.1; omega, fun _ => h3.2⟩
  have fin : period (n := l.val) (res (n := l.val) tm t (Fl B ω)) S + period (n := l.val) (res (n := l.val) tm t' (Fl B' ω')) S = 0 := by
    rw [← period_add, sum0]
    unfold period
    simp_rw [Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero zero
  exact CharTwo.add_eq_zero.1 fin

end Slice

end YangMills.FluxReach

#print axioms YangMills.FluxReach.period_eq_of_slice
