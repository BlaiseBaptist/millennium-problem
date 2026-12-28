import YangMillsMassGap.R5_Wilson

/-!
# Track E: flat abelian link configurations on a rectangular torus

For a finite abelian group `A` and `QTorus N` with `X` sites there are exactly
`|A|^(X-1) * |A|^4` flat link configurations (`card_flat`). The two bounds come from two
injections: evaluation on a spanning tree plus four closing links, and
`(gauge function, holonomies) ↦ configuration`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

variable {A : Type*} [CommGroup A] {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- All plaquettes are trivial. -/
def Flat (U : Link (QTorus N) → A) : Prop :=
  ∀ x μ ν, U ⟨x, μ⟩ * U ⟨qshift x μ, ν⟩ = U ⟨x, ν⟩ * U ⟨qshift x ν, μ⟩

/-- Backward shift. -/
def back (x : QTorus N) (μ : Fin 4) : QTorus N := fun ν => x ν - if ν = μ then 1 else 0

omit [∀ μ, NeZero (N μ)] in
theorem qshift_back (x : QTorus N) (μ : Fin 4) : qshift (back x μ) μ = x := by
  funext ν; simp [qshift, back]

omit [∀ μ, NeZero (N μ)] in
theorem qshift_same (x : QTorus N) (μ : Fin 4) : qshift x μ μ = x μ + 1 := by simp [qshift]

omit [∀ μ, NeZero (N μ)] in
theorem qshift_ne (x : QTorus N) {μ ν : Fin 4} (h : ν ≠ μ) : qshift x μ ν = x ν := by
  simp [qshift, h]

omit [∀ μ, NeZero (N μ)] in
theorem back_same (x : QTorus N) (μ : Fin 4) : back x μ μ = x μ - 1 := by simp [back]

omit [∀ μ, NeZero (N μ)] in
theorem back_ne (x : QTorus N) {μ ν : Fin 4} (h : ν ≠ μ) : back x μ ν = x ν := by
  simp [back, h]

theorem val_sub_one_lt {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) : (a - 1).val < a.val := by
  have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).1 h)
  have hn : 1 < n := lt_of_le_of_lt hpos (ZMod.val_lt a)
  haveI : Fact (1 < n) := ⟨hn⟩
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one n
  rw [ZMod.val_sub (by rw [h1]; exact hpos), h1]
  omega

/-- Sum of the coordinates, as natural numbers. -/
def height (x : QTorus N) : ℕ := ∑ μ, (x μ).val

theorem height_back_lt {x : QTorus N} {μ : Fin 4} (h : x μ ≠ 0) : height (back x μ) < height x := by
  refine Finset.sum_lt_sum (fun ν _ => ?_) ⟨μ, Finset.mem_univ _, ?_⟩
  · by_cases hν : ν = μ
    · subst hν; rw [back_same]; exact (val_sub_one_lt h).le
    · rw [back_ne x hν]
  · rw [back_same]; exact val_sub_one_lt h

/-! ## Upper bound: a flat configuration is determined on a tree plus four links -/

theorem flat_trivial {V : Link (QTorus N) → A} (hV : Flat V)
    (htree : ∀ (x : QTorus N) (μ : Fin 4), x μ ≠ 0 → (∀ ν, μ < ν → x ν = 0) → V ⟨back x μ, μ⟩ = 1)
    (hloop : ∀ μ : Fin 4, V ⟨back 0 μ, μ⟩ = 1) : ∀ ℓ, V ℓ = 1 := by
  have key : ∀ k : ℕ, k ≤ 4 → ∀ (x : QTorus N) (μ : Fin 4), (∀ ν : Fin 4, k ≤ ν.val → x ν = 0) →
      μ.val < k → V ⟨x, μ⟩ = 1 := by
    intro k
    induction k with
    | zero => intro _ x μ _ h; omega
    | succ k ih =>
      intro hk
      have ih := ih (by omega)
      obtain ⟨κ, hκ⟩ : ∃ κ : Fin 4, κ.val = k := ⟨⟨k, by omega⟩, rfl⟩
      -- links in direction κ that do not wrap
      have ha : ∀ x : QTorus N, (∀ ν : Fin 4, k + 1 ≤ ν.val → x ν = 0) → x κ ≠ 0 →
          V ⟨back x κ, κ⟩ = 1 := fun x hx h0 =>
        htree x κ h0 fun ν hν => hx ν (by have := Fin.lt_def.1 hν; omega)
      -- links in lower directions
      have hb : ∀ (m : ℕ) (x : QTorus N) (μ : Fin 4), (x κ).val = m →
          (∀ ν : Fin 4, k + 1 ≤ ν.val → x ν = 0) → μ.val < k → V ⟨x, μ⟩ = 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m IH =>
          intro x μ hm hx hμ
          by_cases h0 : x κ = 0
          · refine ih x μ (fun ν hν => ?_) hμ
            by_cases h : ν = κ
            · rw [h, h0]
            · exact hx ν (by have : ν.val ≠ κ.val := fun e => h (Fin.ext e)
                             omega)
          · have hμκ : κ ≠ μ := fun e => by rw [e] at hκ; omega
            have hf := hV (back x κ) κ μ
            have hbx : ∀ ν : Fin 4, k + 1 ≤ ν.val → back x κ ν = 0 := fun ν hν => by
              rw [back_ne x (fun e => by rw [e] at hν; omega)]; exact hx ν hν
            have e1 := IH _ (by rw [← hm]; exact val_sub_one_lt h0) (back x κ) μ
              (by rw [back_same]) hbx hμ
            have e2 : V ⟨qshift (back x κ) μ, κ⟩ = 1 := by
              have hc : qshift (back x κ) μ = back (qshift x μ) κ := by
                funext ν; simp only [qshift, back]; ring
              rw [hc]
              refine ha _ (fun ν hν => ?_) (by rwa [qshift_ne x hμκ])
              rw [qshift_ne x (fun e => by rw [e] at hν; omega)]; exact hx ν hν
            rw [qshift_back, ha x hx h0, e1, e2] at hf
            simpa using hf
      -- wrapping links in direction κ
      have hc : ∀ (m : ℕ) (x : QTorus N), height x = m → (∀ ν : Fin 4, k ≤ ν.val → x ν = 0) →
          V ⟨back x κ, κ⟩ = 1 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m IH =>
          intro x hm hx
          by_cases hex : ∃ ν : Fin 4, x ν ≠ 0
          · obtain ⟨ν, hν⟩ := hex
            have hνk : ν.val < k := by
              by_contra h; exact hν (hx ν (by omega))
            have hνκ : κ ≠ ν := fun e => by rw [e] at hκ; omega
            have hx' : ∀ ρ : Fin 4, k ≤ ρ.val → back x ν ρ = 0 := fun ρ hρ => by
              rw [back_ne x (fun e => by rw [e] at hρ; omega)]; exact hx ρ hρ
            have e0 := IH _ (by rw [← hm]; exact height_back_lt hν) (back x ν) rfl hx'
            have hf := hV (back (back x ν) κ) ν κ
            have hc : qshift (back (back x ν) κ) ν = back x κ := by
              funext ρ; simp only [qshift, back]; ring
            have e1 : V ⟨back (back x ν) κ, ν⟩ = 1 := hb _ _ ν rfl (fun ρ hρ => by
              rw [back_ne _ (fun e => by rw [e] at hρ; omega)]; exact hx' ρ (by omega)) hνk
            have e2 : V ⟨back x ν, ν⟩ = 1 := ih _ ν hx' hνk
            rw [hc, qshift_back, e0, e1, e2] at hf
            simpa using hf
          · have : x = 0 := by
              funext ν; by_contra h; exact hex ⟨ν, h⟩
            rw [this]; exact hloop κ
      intro x μ hx hμ
      by_cases h : μ.val < k
      · exact hb _ x μ rfl hx h
      · have hμκ : μ = κ := Fin.ext (by omega)
        subst hμκ
        have hbs : x = back (qshift x μ) μ := by funext ν; simp [qshift, back]
        have hx' : ∀ ν : Fin 4, k + 1 ≤ ν.val → qshift x μ ν = 0 := fun ν hν => by
          rw [qshift_ne x (fun e => by rw [e] at hν; omega)]; exact hx ν hν
        rw [hbs]
        by_cases h0 : qshift x μ μ = 0
        · refine hc _ _ rfl fun ν hν => ?_
          by_cases e : ν = μ
          · rw [e, h0]
          · exact hx' ν (by have : ν.val ≠ μ.val := fun h => e (Fin.ext h)
                            omega)
        · exact ha _ hx' h0
  rintro ⟨x, μ⟩
  exact key 4 le_rfl x μ (fun ν hν => by omega) μ.isLt

omit [∀ μ, NeZero (N μ)] in
theorem exists_top (x : {x : QTorus N // x ≠ 0}) :
    ∃ μ : Fin 4, x.1 μ ≠ 0 ∧ ∀ ν, μ < ν → x.1 ν = 0 := by
  classical
  obtain ⟨μ0, h0⟩ : ∃ μ, x.1 μ ≠ 0 := by
    by_contra h; push Not at h; exact x.2 (funext h)
  have hne : (Finset.univ.filter fun μ => x.1 μ ≠ 0).Nonempty := ⟨μ0, by simp [h0]⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun ν hν => ?_⟩
  by_contra h
  exact absurd (Finset.le_max' _ ν (by simp [h])) (not_le.2 hν)

/-- Largest direction in which `x ≠ 0` is nonzero. -/
def top (x : {x : QTorus N // x ≠ 0}) : Fin 4 := (exists_top x).choose

/-- Evaluation on the tree and on the four closing links. -/
def treeEval (U : {U : Link (QTorus N) → A // Flat U}) :
    ({x : QTorus N // x ≠ 0} → A) × (Fin 4 → A) :=
  (fun x => U.1 ⟨back x.1 (top x), top x⟩, fun μ => U.1 ⟨back 0 μ, μ⟩)

theorem treeEval_injective : Function.Injective (treeEval (A := A) (N := N)) := by
  rintro ⟨U, hU⟩ ⟨U', hU'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hV : Flat fun ℓ => U ℓ / U' ℓ := fun x μ ν => by
    simp only [div_mul_div_comm, hU x μ ν, hU' x μ ν]
  have := flat_trivial hV (fun x μ hx hν => ?_) (fun μ => div_eq_one.2 (congrFun h2 μ))
  · exact Subtype.ext (funext fun ℓ => div_eq_one.1 (this ℓ))
  · have hx0 : x ≠ 0 := fun e => hx (by rw [e]; rfl)
    have ht := (exists_top ⟨x, hx0⟩).choose_spec
    have hμ : top ⟨x, hx0⟩ = μ := by
      rcases lt_trichotomy (top ⟨x, hx0⟩) μ with h | h | h
      · exact absurd (ht.2 μ h) hx
      · exact h
      · exact absurd (hν _ h) ht.1
    have := congrFun h1 ⟨x, hx0⟩
    simp only [treeEval, hμ] at this
    exact div_eq_one.2 this

/-! ## Lower bound: gauge functions and holonomies -/

open scoped Classical in
/-- Extension by `1` at the origin. -/
def ext1 (g : {x : QTorus N // x ≠ 0} → A) (x : QTorus N) : A := if h : x ≠ 0 then g ⟨x, h⟩ else 1

/-- The flat configuration with gauge function `g` and holonomies `h`. -/
def mkFlat (p : ({x : QTorus N // x ≠ 0} → A) × (Fin 4 → A)) : {U : Link (QTorus N) → A // Flat U} :=
  ⟨fun ℓ => ext1 p.1 ℓ.site / ext1 p.1 (qshift ℓ.site ℓ.dir) *
      if ℓ.site ℓ.dir = -1 then p.2 ℓ.dir else 1, by
    intro x μ ν
    by_cases h : μ = ν
    · subst h; rfl
    · have hc : qshift (qshift x μ) ν = qshift (qshift x ν) μ := by
        funext ρ; simp only [qshift]; ring
      simp only [qshift_ne x h, qshift_ne x (Ne.symm h), hc]
      generalize (if x μ = -1 then p.2 μ else 1) = a
      generalize (if x ν = -1 then p.2 ν else 1) = b
      simp only [div_eq_mul_inv]
      rw [show ∀ u v w z : A, u * v⁻¹ * a * (v * z⁻¹ * b) = u * z⁻¹ * (a * b) from
        fun u v w z => by
          rw [show u * v⁻¹ * a * (v * z⁻¹ * b) = (v⁻¹ * v) * (u * z⁻¹ * (a * b)) by ac_rfl]; simp]
      · rw [show ∀ u v z : A, u * v⁻¹ * b * (v * z⁻¹ * a) = u * z⁻¹ * (a * b) from
          fun u v z => by
            rw [show u * v⁻¹ * b * (v * z⁻¹ * a) = (v⁻¹ * v) * (u * z⁻¹ * (a * b)) by ac_rfl]
            simp]
      · exact 1⟩

theorem mkFlat_injective : Function.Injective (mkFlat (A := A) (N := N)) := by
  rintro ⟨g, h⟩ ⟨g', h'⟩ e
  have e : ∀ x μ, ext1 g x / ext1 g (qshift x μ) * (if x μ = -1 then h μ else 1) =
      ext1 g' x / ext1 g' (qshift x μ) * (if x μ = -1 then h' μ else 1) := fun x μ =>
    congrFun (congrArg Subtype.val e) ⟨x, μ⟩
  have hg : ∀ (m : ℕ) (x : QTorus N), height x = m → ext1 g x = ext1 g' x := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m IH =>
      intro x hm
      by_cases h0 : x = 0
      · simp [ext1, h0]
      · obtain ⟨μ, hμ⟩ : ∃ μ, x μ ≠ 0 := by
          by_contra hc; push Not at hc; exact h0 (funext hc)
        have e1 := e (back x μ) μ
        have hw : back x μ μ ≠ -1 := by
          rw [back_same]; intro hh; exact hμ (by linear_combination hh)
        rw [qshift_back, if_neg hw, if_neg hw, mul_one, mul_one,
          IH _ (by rw [← hm]; exact height_back_lt hμ) _ rfl] at e1
        exact div_right_injective e1
  have hg' : ∀ x, ext1 g x = ext1 g' x := fun x => hg _ x rfl
  refine Prod.ext (funext fun x => ?_) (funext fun μ => ?_)
  · have := hg' x.1
    simpa only [ext1, dif_pos x.2] using this
  · have := e (back 0 μ) μ
    rw [hg', hg', if_pos (by simp [back]), if_pos (by simp [back])] at this
    exact mul_left_cancel this

/-- **Number of flat configurations**: `|A|^(X-1) * |A|^4`. -/
theorem card_flat [Finite A] :
    Nat.card {U : Link (QTorus N) → A // Flat U} =
      Nat.card A ^ (Fintype.card (QTorus N) - 1) * Nat.card A ^ 4 := by
  classical
  haveI := Fintype.ofFinite A
  have hc : Nat.card (({x : QTorus N // x ≠ 0} → A) × (Fin 4 → A)) =
      Nat.card A ^ (Fintype.card (QTorus N) - 1) * Nat.card A ^ 4 := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin 4),
      Fintype.card_fin, Nat.card_eq_fintype_card (α := {x : QTorus N // x ≠ 0}),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [← hc]
  exact le_antisymm (Nat.card_le_card_of_injective _ treeEval_injective)
    (Nat.card_le_card_of_injective _ mkFlat_injective)

end YangMills.TrackE
