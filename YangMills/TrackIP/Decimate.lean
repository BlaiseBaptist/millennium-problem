import YangMills.TrackIP.Glue
import YangMills.TrackF.Comparison

/-!
# Track IP, part 2: after the plaquettes are moved, the decimation is exact in four dimensions

Fine torus `Π ℤ/2N_μ`, coarse torus `Π ℤ/N_μ`. A plaquette is *receiving* (`Recv`) if both coordinates transverse to it are
even. `endpoint`: if the receiving plaquettes carry a class weight `g` and the others weight `1`, then
the partition function is the one of the coarse torus with weight `convPow g 3 = g^{*4}`. No constant, no error.
This is the half of Tomboulis's Proposition III.1 left open in Track F.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5 YangMills.TrackF

noncomputable section

namespace YangMills.TrackIP

/-! ## Coordinates -/

/-- `x ↦ 2x`. -/
def dbl {n : ℕ} (x : ZMod n) : ZMod (2 * n) := ((2 * x.val : ℕ) : ZMod (2 * n))

/-- `0` or `1`. -/
def bit {n : ℕ} (b : Bool) : ZMod n := ((b.toNat : ℕ) : ZMod n)

section coord
variable {n : ℕ} [NeZero n]

theorem dbl_add_one (x : ZMod n) : dbl (x + 1) = dbl x + 1 + 1 := by
  have h : (x + 1).val ≡ x.val + 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff]; simp
  have h2 := h.mul_left' 2
  rw [← ZMod.natCast_eq_natCast_iff] at h2
  unfold dbl
  rw [h2]; push_cast; ring

theorem val_fine (x : ZMod n) (b : Bool) : (dbl x + bit b : ZMod (2 * n)).val = 2 * x.val + b.toNat := by
  have hx := x.val_lt
  have : b.toNat ≤ 1 := Bool.toNat_le b
  unfold dbl bit
  rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem fine_inj1 {x y : ZMod n} {b c : Bool} (h : (dbl x + bit b : ZMod (2 * n)) = dbl y + bit c) :
    x = y ∧ b = c := by
  have h' := congrArg ZMod.val h
  rw [val_fine, val_fine] at h'
  have hb : b.toNat ≤ 1 := Bool.toNat_le b
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  refine ⟨ZMod.val_injective n (by omega), ?_⟩
  have : b.toNat = c.toNat := by omega
  cases b <;> cases c <;> simp_all

theorem exists_fine1 (z : ZMod (2 * n)) : ∃ (x : ZMod n) (b : Bool), z = dbl x + bit b := by
  have hz := z.val_lt
  have hv : ((z.val / 2 : ℕ) : ZMod n).val = z.val / 2 := ZMod.val_natCast_of_lt (by omega)
  refine ⟨((z.val / 2 : ℕ) : ZMod n), decide (z.val % 2 = 1), ZMod.val_injective _ ?_⟩
  rw [val_fine, hv]
  rcases Nat.mod_two_eq_zero_or_one z.val with h | h <;> simp [h] <;> omega
end coord

variable {N : Fin 4 → ℕ}

/-- The doubled side vector. -/
abbrev dN (N : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ => 2 * N μ

/-- The fine site `2X + b`. -/
def fine (X : QTorus N) (b : Fin 4 → Bool) : QTorus (dN N) := fun μ => dbl (X μ) + bit (b μ)

def b0 : Fin 4 → Bool := fun _ => false
def b1 (μ : Fin 4) : Fin 4 → Bool := fun ρ => decide (ρ = μ)
def b2 (μ ν : Fin 4) : Fin 4 → Bool := fun ρ => decide (ρ = μ ∨ ρ = ν)

/-- Both coordinates transverse to the plaquette are even. -/
def Recv (p : Plaquette (QTorus (dN N))) : Prop :=
  ∀ ρ, ρ ≠ p.dir1 → ρ ≠ p.dir2 → (p.site ρ).val % 2 = 0

variable [∀ μ, NeZero (N μ)]

instance : ∀ μ, NeZero (dN N μ) := fun μ => ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne (N μ))⟩

theorem fine_inj {X Y : QTorus N} {b c : Fin 4 → Bool} (h : fine X b = fine Y c) : X = Y ∧ b = c :=
  ⟨funext fun μ => (fine_inj1 (congrFun h μ)).1, funext fun μ => (fine_inj1 (congrFun h μ)).2⟩

theorem exists_fine (z : QTorus (dN N)) : ∃ X b, z = fine X b := by
  choose X b h using fun μ => exists_fine1 (n := N μ) (z μ)
  exact ⟨X, b, funext h⟩

/-- A step from an even to an odd coordinate. -/
theorem shift_even (X : QTorus N) {b c : Fin 4 → Bool} {μ : Fin 4} (h : b μ = false) (h' : c μ = true)
    (ho : ∀ ρ, ρ ≠ μ → c ρ = b ρ) : Lattice4D.shift (fine X b) μ = fine X c := by
  funext ρ
  rw [shift_qtorus]
  unfold qshift fine
  by_cases hρ : ρ = μ
  · subst hρ; simp [h, h', bit]
  · simp [hρ, ho ρ hρ]

/-- A step from an odd coordinate to the next block. -/
theorem shift_odd (X : QTorus N) {b c : Fin 4 → Bool} {μ : Fin 4} (h : b μ = true) (h' : c μ = false)
    (ho : ∀ ρ, ρ ≠ μ → c ρ = b ρ) :
    Lattice4D.shift (fine X b) μ = fine (Lattice4D.shift X μ) c := by
  funext ρ
  rw [shift_qtorus, shift_qtorus]
  unfold qshift fine
  by_cases hρ : ρ = μ
  · subst hρ; simp [h, h', bit, dbl_add_one]
  · simp [hρ, ho ρ hρ]

/-! ## The links that carry weight -/

abbrev CL (N : Fin 4 → ℕ) := Link (QTorus N)
abbrev CP (N : Fin 4 → ℕ) := Plaquette (QTorus N)

def la (l : CL N) : Link (QTorus (dN N)) := ⟨fine l.site b0, l.dir⟩
def lb (l : CL N) : Link (QTorus (dN N)) := ⟨fine l.site (b1 l.dir), l.dir⟩
def lh (p : CP N) : Link (QTorus (dN N)) := ⟨fine p.site (b1 p.dir2), p.dir1⟩
def lv (p : CP N) : Link (QTorus (dN N)) := ⟨fine p.site (b1 p.dir1), p.dir2⟩
def lh' (p : CP N) : Link (QTorus (dN N)) := ⟨fine p.site (b2 p.dir1 p.dir2), p.dir1⟩
def lv' (p : CP N) : Link (QTorus (dN N)) := ⟨fine p.site (b2 p.dir1 p.dir2), p.dir2⟩

/-- Positions of all links that lie in a receiving plaquette. -/
abbrev J (N : Fin 4 → ℕ) := ((((CL N ⊕ CL N) ⊕ CP N) ⊕ CP N) ⊕ CP N) ⊕ CP N

def pos : J N → Link (QTorus (dN N)) :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim la lb) lh) lv) lh') lv'

theorem link_inj {X Y : QTorus N} {b c : Fin 4 → Bool} {μ ν : Fin 4}
    (h : (⟨fine X b, μ⟩ : Link (QTorus (dN N))) = ⟨fine Y c, ν⟩) : X = Y ∧ b = c ∧ μ = ν := by
  obtain ⟨h1, h2⟩ := Link.mk.inj h
  exact ⟨(fine_inj h1).1, (fine_inj h1).2, h2⟩

theorem pos_injective : Function.Injective (pos (N := N)) := by
  refine Function.Injective.sumElim (Function.Injective.sumElim (Function.Injective.sumElim
    (Function.Injective.sumElim (Function.Injective.sumElim ?_ ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
  · rintro ⟨X, μ⟩ ⟨Y, ν⟩ h
    obtain ⟨rfl, -, rfl⟩ := link_inj h; rfl
  · rintro ⟨X, μ⟩ ⟨Y, ν⟩ h
    obtain ⟨rfl, -, rfl⟩ := link_inj h; rfl
  · rintro ⟨X, μ⟩ ⟨Y, ν⟩ h
    obtain ⟨-, h, h'⟩ := link_inj h
    rename_i hx; clear hx; dsimp only at h h'
    revert h h'; revert μ ν; decide
  · rintro ⟨X, μ, ν, hl⟩ ⟨Y, μ', ν', hl'⟩ h
    obtain ⟨rfl, h, h'⟩ := link_inj h
    have : μ = μ' ∧ ν = ν' := by
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rintro (⟨X, μ⟩ | ⟨X, μ⟩) ⟨Y, μ', ν', hl'⟩ h <;>
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
  · rintro ⟨X, μ, ν, hl⟩ ⟨Y, μ', ν', hl'⟩ h
    obtain ⟨rfl, h, h'⟩ := link_inj h
    have : μ = μ' ∧ ν = ν' := by
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rintro ((⟨X, μ⟩ | ⟨X, μ⟩) | ⟨X, μ, ν, hl⟩) ⟨Y, μ', ν', hl'⟩ h
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
  · rintro ⟨X, μ, ν, hl⟩ ⟨Y, μ', ν', hl'⟩ h
    obtain ⟨rfl, h, h'⟩ := link_inj h
    have : μ = μ' ∧ ν = ν' := by
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rintro (((⟨X, μ⟩ | ⟨X, μ⟩) | ⟨X, μ, ν, hl⟩) | ⟨X, μ, ν, hl⟩) ⟨Y, μ', ν', hl'⟩ h
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
  · rintro ⟨X, μ, ν, hl⟩ ⟨Y, μ', ν', hl'⟩ h
    obtain ⟨rfl, h, h'⟩ := link_inj h
    have : μ = μ' ∧ ν = ν' := by
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    obtain ⟨rfl, rfl⟩ := this; rfl
  · rintro ((((⟨X, μ⟩ | ⟨X, μ⟩) | ⟨X, μ, ν, hl⟩) | ⟨X, μ, ν, hl⟩) | ⟨X, μ, ν, hl⟩) ⟨Y, μ', ν', hl'⟩ h
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl'; revert μ μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide
    · obtain ⟨-, h, h'⟩ := link_inj h
      rename_i hx; clear hx; dsimp only at h h'
      revert h h' hl hl'; revert μ ν μ' ν'; decide

/-! ## The receiving plaquettes, block by block -/

/-- The four fine plaquettes of a coarse one. -/
def sub (q : CP N × Bool × Bool) : Plaquette (QTorus (dN N)) :=
  ⟨fine q.1.site fun ρ => if ρ = q.1.dir1 then q.2.1 else if ρ = q.1.dir2 then q.2.2 else false,
    q.1.dir1, q.1.dir2, q.1.h_lt⟩

theorem sub_injective : Function.Injective (sub (N := N)) := by
  rintro ⟨⟨X, μ, ν, h⟩, i, j⟩ ⟨⟨Y, μ', ν', h'⟩, i', j'⟩ e
  obtain ⟨e1, e2, e3⟩ := Plaquette.mk.inj e
  dsimp only at e2 e3
  subst e2 e3
  obtain ⟨rfl, e4⟩ := fine_inj e1
  have a1 := congrFun e4 μ
  have a2 := congrFun e4 ν
  simp only [if_true, h.ne', if_false] at a1 a2
  subst a1 a2; rfl

theorem recv_iff (p : Plaquette (QTorus (dN N))) : Recv p ↔ p ∈ Set.range (sub (N := N)) := by
  constructor
  · obtain ⟨z, μ, ν, h⟩ := p
    intro hr
    obtain ⟨X, b, rfl⟩ := exists_fine z
    refine ⟨⟨⟨X, μ, ν, h⟩, b μ, b ν⟩, ?_⟩
    unfold sub
    congr 2
    funext ρ
    dsimp only
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · have := hr ρ h1 h2
      simp only [fine, val_fine] at this
      cases hb : b ρ
      · rfl
      · rw [hb] at this; simp at this
  · rintro ⟨⟨⟨X, μ, ν, h⟩, i, j⟩, rfl⟩ ρ h1 h2
    simp only [sub] at h1 h2 ⊢
    simp only [fine, val_fine, if_neg h1, if_neg h2]
    simp

theorem prod_recv {F : Plaquette (QTorus (dN N)) → ℝ} (hF : ∀ p, ¬ Recv p → F p = 1) :
    ∏ p, F p = ∏ P : CP N, F (sub (P, false, false)) * F (sub (P, true, false)) *
      (F (sub (P, false, true)) * F (sub (P, true, true))) := by
  rw [← Fintype.prod_of_injective (sub (N := N)) sub_injective (fun q => F (sub q)) F
    (fun p hp => hF p fun h => hp ((recv_iff p).1 h)) fun _ => rfl]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  ring

variable {d : ℕ} {G : UGroup d}

theorem hol_cell (g : G.carrier → ℝ) (U : GaugeConfig G (QTorus (dN N))) (P : CP N) :
    g (plaquetteHolonomy U (sub (P, false, false))) * g (plaquetteHolonomy U (sub (P, true, false))) *
      (g (plaquetteHolonomy U (sub (P, false, true))) * g (plaquetteHolonomy U (sub (P, true, true)))) =
    cell g (U (la ⟨P.site, P.dir1⟩)) (U (lb ⟨P.site, P.dir1⟩))
      (U (la ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩)) (U (lb ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩))
      (U (la ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩)) (U (lb ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩))
      (U (la ⟨P.site, P.dir2⟩)) (U (lb ⟨P.site, P.dir2⟩)) (U (lh P)) (U (lv P)) (U (lh' P)) (U (lv' P)) := by
  obtain ⟨X, μ, ν, h⟩ := P
  have hne := h.ne
  have hne' := h.ne'
  have B : ∀ i j : Bool, (fun ρ : Fin 4 => if ρ = μ then i else if ρ = ν then j else false) =
      if i then (if j then b2 μ ν else b1 μ) else (if j then b1 ν else b0) := by
    intro i j; funext ρ
    cases i <;> cases j <;> by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν <;>
      simp_all [b0, b1, b2]
  have s1 : Lattice4D.shift (fine X b0) μ = fine X (b1 μ) :=
    shift_even X rfl (by simp [b1]) fun ρ hρ => by simp [b0, b1, hρ]
  have s2 : Lattice4D.shift (fine X b0) ν = fine X (b1 ν) :=
    shift_even X rfl (by simp [b1]) fun ρ hρ => by simp [b0, b1, hρ]
  have s3 : Lattice4D.shift (fine X (b1 μ)) μ = fine (Lattice4D.shift X μ) b0 :=
    shift_odd X (by simp [b1]) rfl fun ρ hρ => by simp [b0, b1, hρ]
  have s4 : Lattice4D.shift (fine X (b1 μ)) ν = fine X (b2 μ ν) :=
    shift_even X (by simp [b1, hne']) (by simp [b2]) fun ρ hρ => by simp [b2, b1, hρ]
  have s5 : Lattice4D.shift (fine X (b1 ν)) μ = fine X (b2 μ ν) :=
    shift_even X (by simp [b1, hne]) (by simp [b2]) fun ρ hρ => by simp [b2, b1, hρ]
  have s6 : Lattice4D.shift (fine X (b1 ν)) ν = fine (Lattice4D.shift X ν) b0 :=
    shift_odd X (by simp [b1]) rfl fun ρ hρ => by simp [b0, b1, hρ]
  have s7 : Lattice4D.shift (fine X (b2 μ ν)) μ = fine (Lattice4D.shift X μ) (b1 ν) :=
    shift_odd X (by simp [b2]) (by simp [b1, hne]) fun ρ hρ => by simp [b2, b1, hρ]
  have s8 : Lattice4D.shift (fine X (b2 μ ν)) ν = fine (Lattice4D.shift X ν) (b1 μ) :=
    shift_odd X (by simp [b2]) (by simp [b1, hne']) fun ρ hρ => by simp [b2, b1, hρ]
  simp only [plaquetteHolonomy, sub, B, if_true, if_false, Bool.false_eq_true, s1, s2, s3, s4, s5, s6, s7, s8,
    cell, la, lb, lh, lv, lh', lv']

/-! ## Integration -/

section six
variable {A B H : Type*} [Fintype A] [Fintype B] [Fintype H] {K : Type*} [Group K] [TopologicalSpace K]
  [CompactSpace K] [IsTopologicalGroup K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ]

theorem cont_inner {F : (A ⊕ B → K) → ℝ} (hF : Continuous F) :
    Continuous fun a => ∫ b, F (Sum.elim a b) ∂(Measure.pi fun _ : B => μ) := by
  have hc : Continuous fun p : (A → K) × (B → K) => F (Sum.elim p.1 p.2) := by
    refine hF.comp (continuous_pi fun x => ?_)
    cases x with
    | inl a => exact (continuous_apply a).comp continuous_fst
    | inr b => exact (continuous_apply b).comp continuous_snd
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine continuous_of_dominated (bound := fun _ => C) (fun z => ?_) (fun z => ?_) (integrable_const _) ?_
  · exact (hc.comp (Continuous.prodMk_right z)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => hC (z, x) trivial
  · exact Filter.Eventually.of_forall fun x => hc.comp (Continuous.prodMk_left x)

theorem integral_six {F : (((((A ⊕ B) ⊕ H) ⊕ H) ⊕ H) ⊕ H → K) → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂(Measure.pi fun _ => μ) =
      ∫ a, ∫ b, ∫ h, ∫ v, ∫ h', ∫ v', F (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim a b) h) v) h') v')
        ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ)
        ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := by
  rw [integral_sum_pi μ hF, integral_sum_pi μ (cont_inner μ hF),
    integral_sum_pi μ (cont_inner μ (cont_inner μ hF)),
    integral_sum_pi μ (cont_inner μ (cont_inner μ (cont_inner μ hF))),
    integral_sum_pi μ (cont_inner μ (cont_inner μ (cont_inner μ (cont_inner μ hF))))]
end six

/-- The integrand in terms of the links that carry weight. -/
def body (g : G.carrier → ℝ) (W : J N → G.carrier) : ℝ :=
  ∏ P : CP N, cell g
    (W (.inl (.inl (.inl (.inl (.inl ⟨P.site, P.dir1⟩)))))) (W (.inl (.inl (.inl (.inl (.inr ⟨P.site, P.dir1⟩))))))
    (W (.inl (.inl (.inl (.inl (.inl ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩))))))
    (W (.inl (.inl (.inl (.inl (.inr ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩))))))
    (W (.inl (.inl (.inl (.inl (.inl ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩))))))
    (W (.inl (.inl (.inl (.inl (.inr ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩))))))
    (W (.inl (.inl (.inl (.inl (.inl ⟨P.site, P.dir2⟩)))))) (W (.inl (.inl (.inl (.inl (.inr ⟨P.site, P.dir2⟩))))))
    (W (.inl (.inl (.inl (.inr P))))) (W (.inl (.inl (.inr P)))) (W (.inl (.inr P))) (W (.inr P))

theorem continuous_body {g : G.carrier → ℝ} (hg : Continuous g) : Continuous (body (N := N) g) := by
  unfold body cell; fun_prop

/-- **The endpoint is exact.** Class weight `g` on the receiving plaquettes, `1` on the others. -/
theorem endpoint {g : G.carrier → ℝ} (hg : Continuous g) (cg : Cls g)
    {F : Plaquette (QTorus (dN N)) → G.carrier → ℝ} (h1 : ∀ p, Recv p → F p = g)
    (h2 : ∀ p, ¬ Recv p → F p = fun _ => 1) :
    ∫ U, ∏ p, F p (plaquetteHolonomy U p) ∂(haarConfigG G (Site := QTorus (dN N))) =
      ∫ V, ∏ P, convPow (haarG G) g 3 (plaquetteHolonomy V P) ∂(haarConfigG G (Site := QTorus N)) := by
  set μ := haarG G
  have e1 : ∀ U : GaugeConfig G (QTorus (dN N)), ∏ p, F p (plaquetteHolonomy U p) =
      body g fun j => U (pos j) := fun U => by
    rw [prod_recv fun p hp => by rw [h2 p hp]]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hr : ∀ i j, F (sub (P, i, j)) = g := fun i j => h1 _ ((recv_iff _).2 ⟨_, rfl⟩)
    simp only [hr]
    exact hol_cell g U P
  simp only [e1]
  unfold haarConfigG
  rw [integral_reindex μ pos_injective (continuous_body hg), integral_six μ (continuous_body hg)]
  have e2 : ∀ a b : CL N → G.carrier, ∫ h, ∫ v, ∫ h', ∫ v',
      body g (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim a b) h) v) h') v')
        ∂(Measure.pi fun _ : CP N => μ) ∂(Measure.pi fun _ : CP N => μ) ∂(Measure.pi fun _ : CP N => μ)
        ∂(Measure.pi fun _ : CP N => μ) =
      ∏ P, convPow μ g 3 (plaquetteHolonomy (a * b : GaugeConfig G (QTorus N)) P) := fun a b => by
    have hb : ∀ h v h' v' : CP N → G.carrier,
        body g (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim a b) h) v) h') v') =
        ∏ P : CP N, cell g (a ⟨P.site, P.dir1⟩) (b ⟨P.site, P.dir1⟩)
          (a ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩) (b ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩)
          (a ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩) (b ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩)
          (a ⟨P.site, P.dir2⟩) (b ⟨P.site, P.dir2⟩) (h P) (v P) (h' P) (v' P) := fun h v h' v' => by
      simp only [body, Sum.elim_inl, Sum.elim_inr]
    have hh : ∀ P : CP N, plaquetteHolonomy (a * b : GaugeConfig G (QTorus N)) P =
        a ⟨P.site, P.dir1⟩ * b ⟨P.site, P.dir1⟩ *
          (a ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩ * b ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩) *
          (a ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩ * b ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩)⁻¹ *
          (a ⟨P.site, P.dir2⟩ * b ⟨P.site, P.dir2⟩)⁻¹ := fun P => rfl
    simp only [hb, hh]
    have this := fun h : CP N → G.carrier => glue_four μ cg (fun P : CP N => a ⟨P.site, P.dir1⟩)
      (fun P => b ⟨P.site, P.dir1⟩)
      (fun P => a ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩) (fun P => b ⟨Lattice4D.shift P.site P.dir1, P.dir2⟩)
      (fun P => a ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩) (fun P => b ⟨Lattice4D.shift P.site P.dir2, P.dir1⟩)
      (fun P => a ⟨P.site, P.dir2⟩) (fun P => b ⟨P.site, P.dir2⟩) h
    simp only [this, integral_const, probReal_univ, one_smul]
  simp only [e2]
  have e3 : ∀ a : CL N → G.carrier, ∫ b : CL N → G.carrier,
      ∏ P, convPow μ g 3 (plaquetteHolonomy (a * b : GaugeConfig G (QTorus N)) P) ∂(Measure.pi fun _ => μ) =
      ∫ V : CL N → G.carrier, ∏ P, convPow μ g 3 (plaquetteHolonomy (V : GaugeConfig G (QTorus N)) P)
        ∂(Measure.pi fun _ => μ) := fun a =>
    integral_mul_left_eq_self (μ := Measure.pi fun _ : CL N => μ)
      (fun V => ∏ P, convPow μ g 3 (plaquetteHolonomy (V : GaugeConfig G (QTorus N)) P)) a
  simp only [e3, integral_const, probReal_univ, one_smul]
  rfl

end YangMills.TrackIP

#print axioms YangMills.TrackIP.endpoint
