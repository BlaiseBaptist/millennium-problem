import YangMills.TrackIS.Cover

/-! # Track IS: the 2D torus. The excess is small when bonds are weak, and at least one straight line. -/

open Finset

namespace YangMills.TrackIS

abbrev Vt (M N : ℕ) := ZMod M × ZMod N
abbrev Ed (M N : ℕ) := Vt M N × Bool

variable {M N : ℕ}

/-- Edges: `(v, true)` goes up in the first direction, `(v, false)` in the second. -/
def tlT (e : Ed M N) : Vt M N := e.1
def hdT (e : Ed M N) : Vt M N := if e.2 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)
def seamT (e : Ed M N) : Bool := e.2 && decide (e.1.1 = -1)

/-- Partition function of the nearest neighbour Ising model on the periodic `M × N` torus. -/
noncomputable def Zis (K : ℝ) (M N : ℕ) [NeZero M] [NeZero N] : ℝ :=
  ∑ σ : ZMod M × ZMod N → Bool,
    ∏ v, Real.exp (K * (sg (σ v) * sg (σ (v.1 + 1, v.2)) + sg (σ v) * sg (σ (v.1, v.2 + 1))))

section Link
variable [NeZero M] [NeZero N]

lemma Zis_pos (K : ℝ) : 0 < Zis K M N := sum_pos (fun _ _ => prod_pos fun _ _ => Real.exp_pos _) univ_nonempty

lemma Z2_eq (K : ℝ) : Z2 (tlT (M := M) (N := N)) hdT K = Zis K M N ^ 2 := by
  let e : ((Vt M N → Bool) × (Vt M N → Bool)) ≃ (Vt M N → Bool × Bool) :=
    ⟨fun p v => (p.1 v, p.2 v), fun x => (fun v => (x v).1, fun v => (x v).2), fun _ => rfl, fun _ => rfl⟩
  unfold Z2 Zis
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, sq, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← prod_mul_distrib, Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.prod_bool]
  simp only [wt, tlT, hdT, e, Equiv.coe_fn_mk, if_true, Bool.false_eq_true, if_false]
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

instance : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩

/-- Sheet coordinates on the long circle. -/
def psi (p : ZMod M × Bool) : ZMod (2 * M) := ((p.1.val + if p.2 then M else 0 : ℕ) : ZMod (2 * M))

lemma psi_val (p : ZMod M × Bool) : (psi p).val = p.1.val + if p.2 then M else 0 := by
  unfold psi
  apply ZMod.val_natCast_of_lt
  have := ZMod.val_lt p.1
  split_ifs <;> omega

lemma psi_inj : Function.Injective (psi (M := M)) := by
  rintro ⟨r, s⟩ ⟨r', s'⟩ h
  have h1 := congrArg ZMod.val h
  rw [psi_val, psi_val] at h1
  have a := ZMod.val_lt r; have b := ZMod.val_lt r'
  cases s <;> cases s' <;> simp at h1 ⊢ <;> first | exact ZMod.val_injective _ h1 | omega

lemma psi_bij : Function.Bijective (psi (M := M)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨psi_inj, ?_⟩
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_bool, mul_comm]

lemma val_succ {t : ZMod M} (h : t ≠ -1) : (t + 1).val = t.val + 1 := by
  have h1 : t.val + 1 < M := by
    have := ZMod.val_lt t
    by_contra hc
    have h2 : t.val + 1 = M := by omega
    apply h
    have h3 : ((t.val + 1 : ℕ) : ZMod M) = 0 := by rw [h2]; exact ZMod.natCast_self M
    push_cast at h3
    rw [ZMod.natCast_zmod_val] at h3
    exact eq_neg_of_add_eq_zero_left h3
  have h4 : t + 1 = ((t.val + 1 : ℕ) : ZMod M) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [h4, ZMod.val_natCast_of_lt h1]

lemma val_last : (-1 : ZMod M).val + 1 = M := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := NeZero.ne M; omega⟩
  rw [ZMod.val_neg_one]

lemma psi_succ (r : ZMod M) (s : Bool) : psi (r, s) + 1 = psi (r + 1, xor s (decide (r = -1))) := by
  by_cases h : r = -1
  · subst h
    have hl := val_last (M := M)
    have h2 : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self _
    unfold psi
    cases s
    · simp only [Bool.false_eq_true, if_false, neg_add_cancel, ZMod.val_zero, decide_true, Bool.false_xor, if_true]
      rw [← Nat.cast_succ]; congr 1; omega
    · simp only [if_true, neg_add_cancel, ZMod.val_zero, decide_true, Bool.xor_self, Bool.false_eq_true, if_false]
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, show (-1 : ZMod M).val + M + 1 = 2 * M by omega, h2]; simp
  · unfold psi
    simp only [h, decide_false, Bool.xor_false, val_succ h]
    rw [← Nat.cast_succ]; congr 1; omega

lemma Ztw_eq (K : ℝ) : Ztw (tlT (M := M) (N := N)) hdT seamT K = Zis K (2 * M) N := by
  let ep : ZMod M × Bool ≃ ZMod (2 * M) := Equiv.ofBijective _ psi_bij
  have hep : ∀ r s, ep (r, s) = psi (r, s) := fun _ _ => rfl
  let e : (ZMod (2 * M) × ZMod N → Bool) ≃ (Vt M N → Bool × Bool) :=
    ⟨fun σ v => (σ (ep (v.1, false), v.2), σ (ep (v.1, true), v.2)),
     fun x u => if (ep.symm u.1).2 then (x ((ep.symm u.1).1, u.2)).2 else (x ((ep.symm u.1).1, u.2)).1,
     fun σ => by
      funext ⟨t, y⟩
      obtain ⟨⟨r, s⟩, rfl⟩ := ep.surjective t
      cases s <;> simp,
     fun x => by funext ⟨r, y⟩; simp⟩
  let f : Vt M N × Bool ≃ ZMod (2 * M) × ZMod N :=
    ⟨fun p => (ep (p.1.1, p.2), p.1.2), fun u => (((ep.symm u.1).1, u.2), (ep.symm u.1).2),
     fun p => by simp, fun u => by simp⟩
  unfold Ztw Zis
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun σ _ => ?_
  refine Eq.trans ?_ (Equiv.prod_comp f _)
  have hL : ∀ g : Vt M N × Bool → ℝ, ∏ e, g e = ∏ v, ∏ b, g (v, b) := fun g => Fintype.prod_prod_type g
  rw [hL, hL]
  refine prod_congr rfl fun v _ => ?_
  obtain ⟨r, y⟩ := v
  rw [Fintype.prod_bool, Fintype.prod_bool]
  simp only [wt, tlT, hdT, seamT, e, f, Equiv.coe_fn_mk, if_true, Bool.false_eq_true, if_false, hep, psi_succ,
    Bool.true_and, Bool.false_and]
  rw [← Real.exp_add, ← Real.exp_add]
  by_cases h : r = -1
  · simp [h]; ring
  · simp [h]; ring

end Link

/-! ### Paths -/

def mv (d : Fin 4) (v : Vt M N) : Vt M N :=
  match d with
  | 0 => (v.1 + 1, v.2) | 1 => (v.1 - 1, v.2) | 2 => (v.1, v.2 + 1) | 3 => (v.1, v.2 - 1)

def edg (d : Fin 4) (v : Vt M N) : Ed M N :=
  match d with
  | 0 => (v, true) | 1 => ((v.1 - 1, v.2), true) | 2 => (v, false) | 3 => ((v.1, v.2 - 1), false)

lemma ends (d : Fin 4) (v : Vt M N) :
    (tlT (edg d v) = v ∧ hdT (edg d v) = mv d v) ∨ (hdT (edg d v) = v ∧ tlT (edg d v) = mv d v) := by
  fin_cases d <;> simp [tlT, hdT, edg, mv]

/-- Position after `i` steps from `(0, x₀)`. -/
def pos (δ : ℕ → Fin 4) (x₀ : ZMod N) : ℕ → Vt M N
  | 0 => (0, x₀)
  | i + 1 => mv (δ i) (pos δ x₀ i)

lemma pos_congr {δ δ' : ℕ → Fin 4} {x₀ : ZMod N} : ∀ {i : ℕ}, (∀ j < i, δ j = δ' j) →
    (pos δ x₀ i : Vt M N) = pos δ' x₀ i
  | 0, _ => rfl
  | i + 1, h => by
      simp only [pos]
      rw [h i (Nat.lt_succ_self i), pos_congr fun j hj => h j (Nat.lt_succ_of_lt hj)]

/-- The edge used at step `i`. -/
def stp (M : ℕ) (δ : ℕ → Fin 4) (x₀ : ZMod N) (i : ℕ) : Ed M N := edg (δ i) (pos δ x₀ i)

/-- A simple path from the first slice to the last one, closed by a seam edge at step `k`. -/
structure Val (M : ℕ) (k : ℕ) (δ : ℕ → Fin 4) (x₀ : ZMod N) : Prop where
  inj : ∀ i j, i < j → j ≤ k → (pos δ x₀ i : Vt M N) ≠ pos δ x₀ j
  ns : ∀ i < k, seamT (stp M δ x₀ i) = false
  up : δ k = 0
  last : (pos δ x₀ k : Vt M N).1 = -1

def Cp (M : ℕ) [NeZero M] [NeZero N] (k : ℕ) (δ : ℕ → Fin 4) (x₀ : ZMod N) : Finset (Ed M N) :=
  (range (k + 1)).image (stp M δ x₀)
def Pp (M : ℕ) [NeZero M] [NeZero N] (k : ℕ) (δ : ℕ → Fin 4) (x₀ : ZMod N) : Finset (Vt M N) :=
  (range (k + 1)).image (pos δ x₀)

/-- Edges that touch `P`. -/
def Tp (P : Finset (Vt M N)) : Finset (Ed M N) :=
  P.biUnion fun v => {(v, true), (v, false), ((v.1 - 1, v.2), true), ((v.1, v.2 - 1), false)}

lemma Tp_card (P : Finset (Vt M N)) : (Tp P).card ≤ 4 * P.card := by
  rw [mul_comm]; exact card_biUnion_le_card_mul _ _ _ fun v _ => card_le_four

lemma Tp_spec (P : Finset (Vt M N)) (e : Ed M N) (he : e ∉ Tp P) : tlT e ∉ P ∧ hdT e ∉ P := by
  obtain ⟨⟨t, x⟩, b⟩ := e
  constructor <;> intro h <;> apply he <;> refine mem_biUnion.2 ⟨_, h, ?_⟩ <;>
    cases b <;> simp [tlT, hdT]

lemma stp_mem (δ : ℕ → Fin 4) (x₀ : ZMod N) (i : ℕ) {P : Finset (Vt M N)} (h : pos δ x₀ i ∈ P) :
    stp M δ x₀ i ∈ Tp P := by
  refine mem_biUnion.2 ⟨_, h, ?_⟩
  unfold stp
  generalize δ i = d
  fin_cases d <;> simp [edg]

section Paths
variable [NeZero M] [NeZero N]

lemma Val.cardP {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) : (Pp M k δ x₀).card = k + 1 := by
  unfold Pp
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (h.inj i j h1 (by omega))
  · exact h1
  · exact absurd hij.symm (h.inj j i h1 (by omega))

omit [NeZero M] [NeZero N] in
lemma Val.seam_last {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) : seamT (stp M δ x₀ k) = true := by
  simp [stp, h.up, edg, seamT, h.last]

omit [NeZero M] [NeZero N] in
lemma Val.stp_ne {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    stp M δ x₀ i ≠ stp M δ x₀ j := by
  intro he
  rcases Nat.lt_or_ge j k with hjk | hjk
  · have h1 := ends (δ i) (pos δ x₀ i : Vt M N)
    have h2 := ends (δ j) (pos δ x₀ j : Vt M N)
    have h3 : (mv (δ j) (pos δ x₀ j) : Vt M N) = pos δ x₀ (j + 1) := rfl
    unfold stp at he
    rw [he] at h1; rw [h3] at h2
    have a := h.inj i j hij hj
    have b := h.inj i (j + 1) (by omega) (by omega)
    rcases h1 with ⟨p, -⟩ | ⟨p, -⟩ <;> rcases h2 with ⟨q, r⟩ | ⟨q, r⟩ <;> rw [p] at * <;> first | exact a q | exact b r
  · have : j = k := by omega
    subst this
    have := h.ns i hij
    rw [he, h.seam_last] at this; exact absurd this (by simp)

lemma Val.cardC {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) : (Cp M k δ x₀).card = k + 1 := by
  unfold Cp
  rw [card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (h.stp_ne h1 (by omega))
  · exact h1
  · exact absurd hij.symm (h.stp_ne h1 (by omega))

/-- Weight of one path. -/
lemma Val.bound {K : ℝ} (hK : 0 ≤ K) {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) :
    ∑ x, F tlT hdT K (Cp M k δ x₀) x ≤
      2 * (Real.sinh (2 * K) / 2 * Real.exp (16 * K)) ^ (k + 1) * Z2 (tlT (M := M) (N := N)) hdT K := by
  have := upper (tlT (M := M) (N := N)) hdT K hK (C := Cp M k δ x₀) (T := Tp (Pp M k δ x₀)) (P := Pp M k δ x₀)
    (by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      exact stp_mem δ x₀ i (mem_image_of_mem _ hi))
    (Tp_spec _) (Tp_card _) (by rw [h.cardC, h.cardP]) (by
      intro x hx
      have hs : ∀ i ≤ k, x (pos δ x₀ i) = x (pos δ x₀ (i + 1)) ∧ (x (pos δ x₀ i)).1 ≠ (x (pos δ x₀ i)).2 := by
        intro i hi
        have h1 := hx (stp M δ x₀ i) (mem_image_of_mem _ (mem_range.2 (by omega)))
        have h2 := ends (δ i) (pos δ x₀ i : Vt M N)
        have h3 : (mv (δ i) (pos δ x₀ i) : Vt M N) = pos δ x₀ (i + 1) := rfl
        rw [h3] at h2
        unfold stp at h1
        rcases h2 with ⟨p, q⟩ | ⟨p, q⟩
        · rw [p, q] at h1; exact h1
        · rw [p, q] at h1; exact ⟨h1.1.symm, by rw [← h1.1]; exact h1.2⟩
      have h0 : ∀ i ≤ k, x (pos δ x₀ i) = x (pos δ x₀ 0) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ih => intro hi; rw [← (hs i (by omega)).1, ih (by omega)]
      refine ⟨(x (pos δ x₀ 0)).1, fun v hv => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      rw [h0 i (by have := mem_range.1 hi; omega)]
      have := (hs 0 (by omega)).2
      ext
      · rfl
      · revert this; cases (x (pos δ x₀ 0)).1 <;> cases (x (pos δ x₀ 0)).2 <;> simp)
  rwa [h.cardP] at this

/-- Step weights: the factor `(8q)^height` is taken out. -/
noncomputable def cw (q : ℝ) (d : Fin 4) : ℝ := match d with | 0 => 1 / 8 | 1 => 8 * q ^ 2 | 2 => q | 3 => q

lemma cw_nonneg {q : ℝ} (hq : 0 ≤ q) (d : Fin 4) : 0 ≤ cw q d := by
  fin_cases d <;> simp [cw] <;> positivity

omit [NeZero N] in
lemma weight (q : ℝ) (δ : ℕ → Fin 4) (x₀ : ZMod N) (m : ℕ) (h : ∀ i < m, seamT (stp M δ x₀ i) = false) :
    q ^ m = (8 * q) ^ (pos δ x₀ m : Vt M N).1.val * ∏ j ∈ range m, cw q (δ j) ∧ (pos δ x₀ m : Vt M N).1.val ≤ m := by
  induction m with
  | zero => simp [pos]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (by omega)
    have h3 := h m (by omega)
    rw [prod_range_succ, pow_succ, h1]
    simp only [pos]
    unfold stp at h3
    generalize (pos δ x₀ m : Vt M N) = v at *
    generalize δ m = d at *
    fin_cases d
    · simp only [edg, seamT, Bool.true_and, decide_eq_false_iff_not] at h3
      simp only [mv, cw, val_succ h3, pow_succ]
      exact ⟨by ring, by omega⟩
    · simp only [edg, seamT, Bool.true_and, decide_eq_false_iff_not] at h3
      have h4 := val_succ h3
      rw [sub_add_cancel] at h4
      simp only [mv, cw, h4, pow_succ]
      exact ⟨by ring, by omega⟩
    · simp only [mv, cw]; exact ⟨by ring, by omega⟩
    · simp only [mv, cw]; exact ⟨by ring, by omega⟩

omit [NeZero N] in
lemma Val.weight {q : ℝ} {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) :
    q ^ (k + 1) = (8 * q) ^ M * ∏ j ∈ range (k + 1), cw q (δ j) ∧ M ≤ k + 1 := by
  obtain ⟨h1, h2⟩ := TrackIS.weight q δ x₀ k h.ns
  rw [h.last] at h1 h2
  have h3 := val_last (M := M)
  refine ⟨?_, by omega⟩
  rw [prod_range_succ, h.up, pow_succ, h1]
  conv_rhs => rw [← h3, pow_succ]
  simp only [cw]; ring

/-- Reached from the first slice inside the open box. -/
def Rch (ω : Finset (Ed M N)) (k : ℕ) (v : Vt M N) : Prop :=
  ∃ (δ : ℕ → Fin 4) (x₀ : ZMod N), pos δ x₀ k = v ∧ ∀ i < k, seamT (stp M δ x₀ i) = false ∧ stp M δ x₀ i ∈ ω

omit [NeZero M] [NeZero N] in
lemma Rch.step {ω : Finset (Ed M N)} {k : ℕ} {v : Vt M N} (h : Rch ω k v) (d : Fin 4)
    (h1 : seamT (edg d v) = false) (h2 : edg d v ∈ ω) : Rch ω (k + 1) (mv d v) := by
  obtain ⟨δ, x₀, h3, h4⟩ := h
  have hp : ∀ i ≤ k, (pos (Function.update δ k d) x₀ i : Vt M N) = pos δ x₀ i := fun i hi =>
    pos_congr fun j hj => Function.update_of_ne (by omega) _ _
  refine ⟨Function.update δ k d, x₀, ?_, fun i hi => ?_⟩
  · simp only [pos]; rw [hp k le_rfl, h3, Function.update_self]
  · unfold stp
    rw [hp i (by omega)]
    rcases Nat.lt_or_ge i k with hik | hik
    · rw [Function.update_of_ne (by omega)]; exact h4 i hik
    · have : i = k := by omega
      subst this; rw [Function.update_self, h3]; exact ⟨h1, h2⟩

omit [NeZero M] [NeZero N] in
/-- Cutting a loop out of a path. -/
lemma shortcut {ω : Finset (Ed M N)} {k : ℕ} {δ : ℕ → Fin 4} {x₀ : ZMod N}
    (h : ∀ i < k, seamT (stp M δ x₀ i) = false ∧ stp M δ x₀ i ∈ ω) {i j : ℕ} (hij : i < j) (hj : j ≤ k)
    (he : (pos δ x₀ i : Vt M N) = pos δ x₀ j) : Rch ω (k - (j - i)) (pos δ x₀ k) := by
  let δ' : ℕ → Fin 4 := fun m => if m < i then δ m else δ (m + (j - i))
  have h1 : ∀ m ≤ i, (pos δ' x₀ m : Vt M N) = pos δ x₀ m := fun m hm =>
    pos_congr fun r hr => if_pos (by omega)
  have h2 : ∀ r, (pos δ' x₀ (i + r) : Vt M N) = pos δ x₀ (j + r) := by
    intro r
    induction r with
    | zero => rw [add_zero, add_zero, h1 i le_rfl, he]
    | succ r ih =>
      rw [← add_assoc, ← add_assoc]
      simp only [pos]
      rw [ih]; congr 1
      simp only [δ']; rw [if_neg (by omega)]; congr 1; omega
  refine ⟨δ', x₀, ?_, fun m hm => ?_⟩
  · rw [show k - (j - i) = i + (k - j) by omega, h2]; congr 1; omega
  · unfold stp
    rcases Nat.lt_or_ge m i with hmi | hmi
    · rw [h1 m hmi.le, show δ' m = δ m from if_pos hmi]; exact h m (by omega)
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmi
      rw [h2 r, show δ' (i + r) = δ (j + r) by
        simp only [δ']; rw [if_neg (by omega)]; congr 1; omega]
      exact h (j + r) (by omega)

/-- **A bad bond set contains a simple path around the torus.** -/
lemma exists_path {ω : Finset (Ed M N)} (hbad : ¬ Good tlT hdT seamT ω) :
    ∃ k δ, ∃ x₀ : ZMod N, Val M k δ x₀ ∧ Cp M k δ x₀ ⊆ ω := by
  classical
  by_contra hno
  apply hbad
  refine ⟨fun v => decide (∃ k, Rch ω k v), fun e he => ?_⟩
  obtain ⟨⟨t, x⟩, b⟩ := e
  cases hs : seamT ((t, x), b)
  · rw [Bool.xor_false]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨k, hk⟩
      cases b
      · have := hk.step 3 (by simpa [edg, hdT] using hs) (by simpa [edg, hdT] using he)
        exact ⟨k + 1, by simpa [mv, hdT, tlT] using this⟩
      · have := hk.step 1 (by simpa [edg, hdT] using hs) (by simpa [edg, hdT] using he)
        exact ⟨k + 1, by simpa [mv, hdT, tlT] using this⟩
    · rintro ⟨k, hk⟩
      cases b
      · have := hk.step 2 (by simpa [edg, tlT] using hs) (by simpa [edg, tlT] using he)
        exact ⟨k + 1, by simpa [mv, hdT, tlT] using this⟩
      · have := hk.step 0 (by simpa [edg, tlT] using hs) (by simpa [edg, tlT] using he)
        exact ⟨k + 1, by simpa [mv, hdT, tlT] using this⟩
  · have hb : b = true ∧ t = -1 := by simpa [seamT] using hs
    obtain ⟨rfl, rfl⟩ := hb
    have h1 : ∃ k, Rch ω k (hdT ((-1, x), true) : Vt M N) := ⟨0, fun _ => 0, x, by simp [pos, hdT], by simp⟩
    have h2 : ¬ ∃ k, Rch ω k (tlT ((-1, x), true) : Vt M N) := by
      intro hR
      obtain ⟨δ, x₀, h3, h4⟩ := Nat.find_spec hR
      have hmin := fun m => Nat.find_min hR (m := m)
      set k := Nat.find hR
      have hp : ∀ i ≤ k, (pos (Function.update δ k 0) x₀ i : Vt M N) = pos δ x₀ i := fun i hi =>
        pos_congr fun j hj => Function.update_of_ne (by omega) _ _
      have hst : ∀ i < k, stp M (Function.update δ k 0) x₀ i = stp M δ x₀ i := fun i hi => by
        unfold stp; rw [hp i hi.le, Function.update_of_ne (by omega)]
      refine hno ⟨k, Function.update δ k 0, x₀, ⟨?_, ?_, Function.update_self _ _ _, ?_⟩, ?_⟩
      · intro i j hij hj he'
        rw [hp i (by omega), hp j hj] at he'
        have := shortcut h4 hij hj he'
        rw [h3] at this
        exact hmin _ (by omega) this
      · intro i hi; rw [hst i hi]; exact (h4 i hi).1
      · rw [hp k le_rfl, h3]; rfl
      · intro f hf
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hf
        rcases Nat.lt_or_ge i k with hik | hik
        · rw [hst i hik]; exact (h4 i hik).2
        · have : i = k := by have := mem_range.1 hi; omega
          subst this
          unfold stp; rw [hp _ le_rfl, h3, Function.update_self]; exact he
    simp only [h1, h2, decide_true, decide_false, Bool.xor_true, Bool.not_false]

/-- Extension of a finite list of steps. -/
def ext {n : ℕ} (d : Fin n → Fin 4) (i : ℕ) : Fin 4 := if h : i < n then d ⟨i, h⟩ else 0

omit [NeZero M] [NeZero N] in
lemma Val.congr {k : ℕ} {δ δ' : ℕ → Fin 4} {x₀ : ZMod N} (h : Val M k δ x₀) (hd : ∀ i ≤ k, δ i = δ' i) :
    Val M k δ' x₀ := by
  have hp : ∀ i ≤ k, (pos δ' x₀ i : Vt M N) = pos δ x₀ i := fun i hi =>
    pos_congr fun j hj => (hd j (by omega)).symm
  refine ⟨fun i j hij hj => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [hp i (by omega), hp j hj]; exact h.inj i j hij hj
  · unfold stp; rw [hp i hi.le, ← hd i hi.le]; exact h.ns i hi
  · rw [← hd k le_rfl]; exact h.up
  · rw [hp k le_rfl]; exact h.last

lemma Cp_congr {k : ℕ} {δ δ' : ℕ → Fin 4} {x₀ : ZMod N} (hd : ∀ i ≤ k, δ i = δ' i) :
    Cp M k δ' x₀ = Cp M k δ x₀ := by
  unfold Cp
  refine image_congr fun i hi => ?_
  simp only [coe_range, Set.mem_Iio] at hi
  unfold stp
  rw [hd i (by omega), pos_congr (δ := δ) (δ' := δ') fun j hj => hd j (by omega)]

lemma geom (s : ℝ) (hM : 1 ≤ M) (B : ℕ) :
    (1 - s) * ∑ k ∈ range B, (if M ≤ k + 1 then s ^ (k + 1) else 0) + (if M ≤ B then s ^ (B + 1) else s ^ M) = s ^ M := by
  induction B with
  | zero => simp; omega
  | succ B ih =>
    rw [sum_range_succ, mul_add]
    rcases lt_trichotomy M (B + 1) with h | h | h
    · rw [if_pos (by omega)] at ih
      rw [if_pos (by omega), if_pos (by omega)]
      rw [← ih]; ring
    · rw [if_neg (by omega)] at ih
      rw [if_pos (by omega), if_pos (by omega)]
      subst h
      have : (1 - s) * ∑ k ∈ range B, (if B + 1 ≤ k + 1 then s ^ (k + 1) else 0) = 0 := by linarith
      rw [this]; ring
    · rw [if_neg (by omega)] at ih
      rw [if_neg (by omega), if_neg (by omega)]
      linarith

/-- **Upper bound on the excess.** -/
theorem upperT {K q s : ℝ} (hK : 0 ≤ K) (hq : q = Real.sinh (2 * K) / 2 * Real.exp (16 * K))
    (hs : s = 1 / 8 + 8 * q ^ 2 + 2 * q) (hs1 : s < 1) :
    Zis K M N ^ 2 - Zis K (2 * M) N ≤ 2 * N * ((8 * q) ^ M * s ^ M / (1 - s)) * Zis K M N ^ 2 := by
  classical
  have hq0 : 0 ≤ q := by
    have : 0 ≤ Real.sinh (2 * K) := Real.sinh_nonneg_iff.2 (by linarith)
    rw [hq]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hZ : (0 : ℝ) ≤ Zis K M N ^ 2 := sq_nonneg _
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  set B := Fintype.card (Vt M N)
  let ι := Σ k : Fin B, ZMod N × (Fin (k.1 + 1) → Fin 4)
  let ok : ι → Prop := fun i => Val M i.1.1 (ext i.2.2) i.2.1
  let C : ι → Finset (Ed M N) := fun i => Cp M i.1.1 (ext i.2.2) i.2.1
  rw [← Ztw_eq, ← Z2_eq, excess]
  have h1 : ∀ ω ∈ univ.filter (fun ω : Finset (Ed M N) => ¬ Good tlT hdT seamT ω),
      ∑ x, W tlT hdT K ω x ≤ ∑ i : ι, if ok i ∧ C i ⊆ ω then ∑ x, W tlT hdT K ω x else 0 := by
    intro ω hω
    have hW : 0 ≤ ∑ x, W (tlT (M := M) (N := N)) hdT K ω x := sum_nonneg fun x _ => W_nonneg _ _ K hK ω x
    obtain ⟨k, δ, x₀, hv, hC⟩ := exists_path (mem_filter.1 hω).2
    have hkB : k < B := by have := hv.cardP ▸ card_le_univ (Pp M k δ x₀); omega
    have hd : ∀ i ≤ k, δ i = ext (fun j : Fin (k + 1) => δ j) i := fun i hi => by
      unfold ext; rw [dif_pos (by omega)]
    let i₀ : ι := ⟨⟨k, hkB⟩, x₀, fun j => δ j⟩
    have h2 : ok i₀ ∧ C i₀ ⊆ ω := ⟨hv.congr hd, by
      change Cp M k (ext fun j : Fin (k + 1) => δ j) x₀ ⊆ ω
      rw [Cp_congr hd]; exact hC⟩
    calc _ = if ok i₀ ∧ C i₀ ⊆ ω then ∑ x, W tlT hdT K ω x else 0 := (if_pos h2).symm
      _ ≤ _ := single_le_sum (f := fun i : ι => if ok i ∧ C i ⊆ ω then ∑ x, W tlT hdT K ω x else 0)
          (fun i _ => by split_ifs <;> [exact hW; exact le_rfl]) (mem_univ i₀)
  refine (sum_le_sum h1).trans ?_
  have h3 : ∑ ω ∈ univ.filter (fun ω : Finset (Ed M N) => ¬ Good tlT hdT seamT ω),
      ∑ i : ι, (if ok i ∧ C i ⊆ ω then ∑ x, W tlT hdT K ω x else 0) ≤
      ∑ i : ι, if ok i then ∑ x, F tlT hdT K (C i) x else 0 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => sum_nonneg fun i _ => ?_).trans ?_
    · split_ifs
      · exact sum_nonneg fun x _ => W_nonneg _ _ K hK ω x
      · exact le_rfl
    · rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases ho : ok i
      · simp only [ho, true_and, if_true]
        apply le_of_eq
        simp only [← sum_superset]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp
      · simp [ho]
  refine h3.trans ?_
  set Z := Z2 (tlT (M := M) (N := N)) hdT K
  have hZ' : 0 ≤ Z := by rw [show Z = _ from Z2_eq K]; exact hZ
  have h4 : ∀ i : ι, (if ok i then ∑ x, F tlT hdT K (C i) x else 0) ≤
      2 * Z * (8 * q) ^ M * if M ≤ i.1.1 + 1 then ∏ j, cw q (i.2.2 j) else 0 := by
    intro i
    have hpr : 0 ≤ ∏ j, cw q (i.2.2 j) := prod_nonneg fun j _ => cw_nonneg hq0 _
    split_ifs with ho hm hm
    · refine (Val.bound hK ho).trans (le_of_eq ?_)
      rw [← hq, (Val.weight (q := q) ho).1, prod_range]
      have : ∀ j : Fin (i.1.1 + 1), ext i.2.2 j.1 = i.2.2 j := fun j => dif_pos j.2
      simp only [this]; ring
    · exact absurd (Val.weight (q := q) ho).2 hm
    · positivity
    · simp
  refine (sum_le_sum fun i _ => h4 i).trans ?_
  rw [← mul_sum, Fintype.sum_sigma]
  have hc : ∑ d, cw q d = s := by rw [Fin.sum_univ_four, hs]; simp only [cw]; ring
  have h5 : ∀ k : Fin B, ∑ y : ZMod N × (Fin (k.1 + 1) → Fin 4), (if M ≤ k.1 + 1 then ∏ j, cw q (y.2 j) else 0) =
      N * if M ≤ k.1 + 1 then s ^ (k.1 + 1) else 0 := by
    intro k
    rw [Fintype.sum_prod_type]
    simp only
    split_ifs
    · rw [← hc, Fintype.sum_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    · simp
  simp only [h5]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => if M ≤ k + 1 then s ^ (k + 1) else 0) B]
  have h6 : ∑ k ∈ range B, (if M ≤ k + 1 then s ^ (k + 1) else 0) ≤ s ^ M / (1 - s) := by
    rw [le_div_iff₀ (by linarith), mul_comm]
    have := geom s hM B
    have h7 : 0 ≤ if M ≤ B then s ^ (B + 1) else s ^ M := by split_ifs <;> positivity
    linarith
  calc 2 * Z * (8 * q) ^ M * (N * ∑ k ∈ range B, (if M ≤ k + 1 then s ^ (k + 1) else 0))
      ≤ 2 * Z * (8 * q) ^ M * (N * (s ^ M / (1 - s))) := by gcongr
    _ = _ := by ring

/-- **Lower bound on the excess**: one straight line around the torus. -/
theorem lowerT {K : ℝ} (hK : 0 ≤ K) :
    2 * (Real.sinh (2 * K) / 2 * Real.exp (-(16 * K))) ^ M * Zis K M N ^ 2 ≤
      Zis K M N ^ 2 - Zis K (2 * M) N := by
  classical
  let P : Finset (Vt M N) := univ.image fun t : ZMod M => (t, 0)
  let C : Finset (Ed M N) := univ.image fun t : ZMod M => ((t, 0), true)
  have hP : P.card = M := by
    rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_univ, ZMod.card]
  have hC : C.card = M := by
    rw [card_image_of_injective _ fun a b h => (Prod.mk.inj (Prod.mk.inj h).1).1, card_univ, ZMod.card]
  have hbad : ∀ ω, C ⊆ ω → ¬ Good tlT hdT seamT ω := by
    rintro ω hω ⟨g, hg⟩
    have h1 : ∀ t : ZMod M, g (t + 1, 0) = xor (g (t, 0)) (decide (t = -1)) := fun t => by
      have := hg ((t, 0), true) (hω (mem_image_of_mem _ (mem_univ t)))
      simpa [hdT, tlT, seamT] using this
    have h2 : ∀ n : ℕ, n < M → g ((n : ZMod M), 0) = g (0, 0) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        have h3 : (n : ZMod M) ≠ -1 := by
          intro h
          have h4 := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by omega)] at h4
          have := val_last (M := M); omega
        have := h1 n
        rw [ih (by omega)] at this
        push_cast; rw [this]; simp [h3]
    have h3 := val_last (M := M)
    have h4 := h2 (-1 : ZMod M).val (by omega)
    rw [ZMod.natCast_zmod_val] at h4
    have h5 := h1 (-1)
    rw [neg_add_cancel, h4] at h5
    simp at h5
  have h1 := lower (tlT (M := M) (N := N)) hdT K hK (C := C) (T := Tp P) (P := P)
    (by
      intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.1 he
      exact mem_biUnion.2 ⟨(t, 0), mem_image_of_mem _ (mem_univ t), by simp⟩)
    (Tp_spec _) (Tp_card _) (by rw [hP, hC]) (card_pos.1 (by rw [hP]; exact Nat.pos_of_ne_zero (NeZero.ne M)))
    (by
      intro e he
      obtain ⟨t, -, rfl⟩ := mem_image.1 he
      exact ⟨mem_image_of_mem _ (mem_univ t), by simp [hdT, P]⟩)
  rw [hP, Z2_eq] at h1
  refine h1.trans ?_
  rw [← Ztw_eq, ← Z2_eq, excess, sum_filter]
  simp only [← sum_superset]
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  by_cases h : C ⊆ ω
  · simp [h, hbad ω h]
  · simp only [h, if_false, sum_const_zero]
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun x _ => W_nonneg _ _ K hK ω x

end Paths
end YangMills.TrackIS
