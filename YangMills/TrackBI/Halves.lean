import YangMills.TrackBI.CS
import YangMillsMassGap.R5_Wilson

/-!
# Track BI, part 2: reflections of a rectangular torus through its sites

Direction `μ` has even side `2h`. The planes are `x_μ = m` and `x_μ = m + h`. `rs`, `rl`, `rp` reflect
sites, links and plaquettes; `Th` reflects configurations. `sL`, `sP` give the side of a link or
plaquette: `0` on a plane, `1` or `2` in the two open halves.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
  YangMillsMassGap.G5C YangMillsMassGap.LSymm

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

/-- Reflection of sites; `e` says that the object extends in direction `μ`. -/
def rs (μ : Fin 4) (m : ZMod (N μ)) (e : Prop) [Decidable e] (x : QTorus N) : QTorus N :=
  Function.update x μ (2 * m - (if e then 1 else 0) - x μ)

def rl (μ : Fin 4) (m : ZMod (N μ)) (ℓ : Link (QTorus N)) : Link (QTorus N) :=
  ⟨rs μ m (ℓ.dir = μ) ℓ.site, ℓ.dir⟩

def rp (μ : Fin 4) (m : ZMod (N μ)) (p : Plaquette (QTorus N)) : Plaquette (QTorus N) :=
  ⟨rs μ m (p.dir1 = μ ∨ p.dir2 = μ) p.site, p.dir1, p.dir2, p.h_lt⟩

/-- Reflected configuration. -/
def Th (μ : Fin 4) (m : ZMod (N μ)) (U : GaugeConfig G (QTorus N)) : GaugeConfig G (QTorus N) :=
  fun ℓ => if ℓ.dir = μ then (U (rl μ m ℓ))⁻¹ else U (rl μ m ℓ)

variable (μ : Fin 4) (m : ZMod (N μ))

theorem rs_rs (e : Prop) [Decidable e] (x : QTorus N) : rs μ m e (rs μ m e x) = x := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [rs]
  · simp [rs, h]

/-- Reflection of objects that extend in direction `μ`. -/
def rT (x : QTorus N) : QTorus N := Function.update x μ (2 * m - 1 - x μ)

/-- Reflection of objects that do not extend in direction `μ`. -/
def rF (x : QTorus N) : QTorus N := Function.update x μ (2 * m - 0 - x μ)

theorem rs_pos {e : Prop} [Decidable e] (h : e) (x : QTorus N) : rs μ m e x = rT μ m x := by
  unfold rs rT; simp only [h, if_true]

theorem rs_neg {e : Prop} [Decidable e] (h : ¬e) (x : QTorus N) : rs μ m e x = rF μ m x := by
  unfold rs rF; simp only [h, if_false]

theorem rl_rl (ℓ : Link (QTorus N)) : rl μ m (rl μ m ℓ) = ℓ := by
  exact congrArg (fun y => (⟨y, ℓ.dir⟩ : Link (QTorus N))) (rs_rs μ m _ ℓ.site)

theorem rp_rp (p : Plaquette (QTorus N)) : rp μ m (rp μ m p) = p := by
  exact congrArg (fun y => (⟨y, p.dir1, p.dir2, p.h_lt⟩ : Plaquette (QTorus N)))
    (rs_rs μ m _ p.site)

theorem rT_shift (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    rT μ m (Lattice4D.shift x ν) = Lattice4D.shift (rT μ m x) ν := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rT, shift_qtorus, qshift, h.symm]
  · simp [rT, shift_qtorus, qshift, hk]

theorem rF_shift (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    rF μ m (Lattice4D.shift x ν) = Lattice4D.shift (rF μ m x) ν := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, shift_qtorus, qshift, h.symm]
  · simp [rF, shift_qtorus, qshift, hk]

theorem rF_shift_self (x : QTorus N) : rF μ m (Lattice4D.shift x μ) = rT μ m x := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, rT, shift_qtorus, qshift]; ring
  · simp [rF, rT, shift_qtorus, qshift, hk]

theorem shift_rT_self (x : QTorus N) : Lattice4D.shift (rT μ m x) μ = rF μ m x := by
  funext κ
  by_cases hk : κ = μ
  · subst hk; simp [rF, rT, shift_qtorus, qshift]; ring
  · simp [rF, rT, shift_qtorus, qshift, hk]

theorem Th_self (U : GaugeConfig G (QTorus N)) (x : QTorus N) :
    Th μ m U ⟨x, μ⟩ = (U ⟨rT μ m x, μ⟩)⁻¹ := by
  simp only [Th, rl, rs_pos μ m rfl, if_true]

theorem Th_ne (U : GaugeConfig G (QTorus N)) (x : QTorus N) {ν : Fin 4} (h : ν ≠ μ) :
    Th μ m U ⟨x, ν⟩ = U ⟨rF μ m x, ν⟩ := by
  simp only [Th, rl, rs_neg μ m h, if_neg h]

theorem pterm_Th_self (U : GaugeConfig G (QTorus N)) (x : QTorus N) {b : Fin 4} (hb : b ≠ μ) :
    pterm (Th μ m U) x μ b = pterm U (rT μ m x) μ b := by
  have e : Th μ m U ⟨x, μ⟩ * Th μ m U ⟨Lattice4D.shift x μ, b⟩ *
      (Th μ m U ⟨Lattice4D.shift x b, μ⟩)⁻¹ * (Th μ m U ⟨x, b⟩)⁻¹ =
      (U ⟨rT μ m x, μ⟩)⁻¹ * (U ⟨rT μ m x, μ⟩ * U ⟨Lattice4D.shift (rT μ m x) μ, b⟩ *
      (U ⟨Lattice4D.shift (rT μ m x) b, μ⟩)⁻¹ * (U ⟨rT μ m x, b⟩)⁻¹)⁻¹ *
      U ⟨rT μ m x, μ⟩ := by
    rw [Th_self, Th_self, Th_ne μ m U _ hb, Th_ne μ m U _ hb, rF_shift_self, shift_rT_self,
      rT_shift μ m x hb]
    group
  unfold pterm
  rw [e, trace_conj, re_trace_inv]

theorem plaqTerm_Th (U : GaugeConfig G (QTorus N)) (p : Plaquette (QTorus N)) :
    plaqTerm (Th μ m U) p = plaqTerm U (rp μ m p) := by
  obtain ⟨x, a, b, hab⟩ := p
  rw [plaqTerm_eq_pterm, plaqTerm_eq_pterm]
  simp only [rp]
  by_cases ha : a = μ
  · subst ha
    rw [pterm_Th_self a m U x hab.ne', rs_pos a m (Or.inl rfl)]
  by_cases hb : b = μ
  · subst hb
    rw [pterm_symm, pterm_Th_self b m U x hab.ne, pterm_symm, rs_pos b m (Or.inr rfl)]
  · rw [rs_neg μ m (not_or.2 ⟨ha, hb⟩)]
    unfold pterm
    rw [Th_ne μ m U _ ha, Th_ne μ m U _ ha, Th_ne μ m U _ hb, Th_ne μ m U _ hb,
      rF_shift μ m x ha, rF_shift μ m x hb]

theorem continuous_Th : Continuous (Th μ m : GaugeConfig G (QTorus N) → _) := by
  refine continuous_pi fun ℓ => ?_
  unfold Th
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

def rlE : Link (QTorus N) ≃ Link (QTorus N) := ⟨rl μ m, rl μ m, rl_rl μ m, rl_rl μ m⟩

theorem measurePreserving_Th :
    MeasurePreserving (Th μ m) (haarConfigG G (Site := QTorus N)) (haarConfigG G) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Link (QTorus N) => haarG G) (rlE μ m)
  have h2 : MeasurePreserving (fun (U : GaugeConfig G (QTorus N)) ℓ =>
      if ℓ.dir = μ then (U ℓ)⁻¹ else U ℓ) (Measure.pi fun _ => haarG G)
      (Measure.pi fun _ => haarG G) := by
    refine measurePreserving_pi (fun _ => haarG G) (fun _ => haarG G)
      (f := fun (ℓ : Link (QTorus N)) (u : G.carrier) => if ℓ.dir = μ then u⁻¹ else u) fun ℓ => ?_
    split_ifs
    · exact Measure.measurePreserving_inv _
    · exact MeasurePreserving.id _
  have h := h2.comp h1
  suffices hh : Th μ m = (fun (U : GaugeConfig G (QTorus N)) ℓ =>
      if ℓ.dir = μ then (U ℓ)⁻¹ else U ℓ) ∘
        MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (rlE μ m) by rw [hh]; exact h
  funext U ℓ
  have e : MeasurableEquiv.piCongrLeft (fun _ => G.carrier) (rlE μ m) U ℓ = U (rl μ m ℓ) := by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier) (rlE μ m) U (rl μ m ℓ)
    have e2 : rlE μ m (rl μ m ℓ) = ℓ := rl_rl μ m ℓ
    rwa [e2] at this
  simp only [Function.comp_apply, e, Th]

/-! ## Sides -/

/-- The side of an object at distance `v` from the first plane. -/
def side (h : ℕ) (e : Prop) [Decidable e] (v : ℕ) : Fin 3 :=
  if e then (if v < h then 1 else 2) else if v = 0 ∨ v = h then 0 else if v < h then 1 else 2

def dist (x : QTorus N) : ℕ := (x μ - m).val

def sL (h : ℕ) (ℓ : Link (QTorus N)) : Fin 3 := side h (ℓ.dir = μ) (dist μ m ℓ.site)
def sP (h : ℕ) (p : Plaquette (QTorus N)) : Fin 3 :=
  side h (p.dir1 = μ ∨ p.dir2 = μ) (dist μ m p.site)

/-- Exchange of the two sides. -/
def sw (k : Fin 3) : Fin 3 := if k = 0 then 0 else if k = 1 then 2 else 1

variable {h : ℕ}

theorem dist_lt (hN : N μ = 2 * h) (x : QTorus N) : dist μ m x < 2 * h := by
  rw [← hN]; exact ZMod.val_lt _

theorem dist_rs (hN : N μ = 2 * h) (e : Prop) [Decidable e] (x : QTorus N) :
    dist μ m (rs μ m e x) = if e then 2 * h - 1 - dist μ m x else
      if dist μ m x = 0 then 0 else 2 * h - dist μ m x := by
  have hlt := dist_lt μ m hN x
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have hv : (rs μ m e x) μ - m = -(x μ - m) - if e then 1 else 0 := by
    simp only [rs, Function.update_self]; ring
  by_cases he : e
  · simp only [if_pos he] at hv ⊢
    have : (rs μ m e x) μ - m = ((2 * h - 1 - dist μ m x : ℕ) : ZMod (N μ)) := by
      rw [hv, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hz, hc]; push_cast; ring
    rw [dist, this, ZMod.val_natCast_of_lt (by omega)]
  · simp only [if_neg he] at hv ⊢
    split_ifs with h0
    · have : (rs μ m e x) μ - m = 0 := by rw [hv, ← hc, h0]; simp
      rw [dist, this, ZMod.val_zero]
    · have : (rs μ m e x) μ - m = ((2 * h - dist μ m x : ℕ) : ZMod (N μ)) := by
        rw [hv, Nat.cast_sub (by omega), hz, hc]; ring
      rw [dist, this, ZMod.val_natCast_of_lt (by omega)]

theorem side_rs (hN : N μ = 2 * h) (e : Prop) [Decidable e] (x : QTorus N) :
    side h e (dist μ m (rs μ m e x)) = sw (side h e (dist μ m x)) := by
  have hlt := dist_lt μ m hN x
  rw [dist_rs μ m hN]
  unfold side sw
  by_cases he : e
  · simp only [he, if_true]
    split_ifs <;> first | rfl | omega
  · simp only [he, if_false]
    split_ifs <;> first | rfl | omega

theorem sL_rl (hN : N μ = 2 * h) (ℓ : Link (QTorus N)) :
    sL μ m h (rl μ m ℓ) = sw (sL μ m h ℓ) := side_rs μ m hN _ _

theorem sP_rp (hN : N μ = 2 * h) (p : Plaquette (QTorus N)) :
    sP μ m h (rp μ m p) = sw (sP μ m h p) := side_rs μ m hN _ _

/-- Links on a plane are fixed. -/
theorem rl_plane (hN : N μ = 2 * h) {ℓ : Link (QTorus N)} (h0 : sL μ m h ℓ = 0) :
    ℓ.dir ≠ μ ∧ rl μ m ℓ = ℓ := by
  obtain ⟨x, ν⟩ := ℓ
  have hd : ν ≠ μ := fun e => by
    simp only [sL, side, e, if_true] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
  refine ⟨hd, ?_⟩
  simp only [sL, side, hd, if_false] at h0
  have hv : dist μ m x = 0 ∨ dist μ m x = h := by
    by_contra hc; simp only [hc, if_false] at h0; split_ifs at h0 <;> exact absurd h0 (by decide)
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have h2 : 2 * (x μ - m) = 0 := by
    rw [← hc]; rcases hv with h | h <;> rw [h]
    · simp
    · rw [← hz]; push_cast; ring
  have : rF μ m x = x := by
    funext κ
    by_cases hk : κ = μ
    · subst hk
      simp only [rF, Function.update_self]
      linear_combination -h2
    · simp [rF, hk]
  simp only [rl]
  rw [rs_neg μ m hd, this]

theorem dist_shift_self (hN : N μ = 2 * h) (x : QTorus N) :
    dist μ m (Lattice4D.shift x μ) = if dist μ m x + 1 < 2 * h then dist μ m x + 1 else 0 := by
  have hlt := dist_lt μ m hN x
  have hc : ((dist μ m x : ℕ) : ZMod (N μ)) = x μ - m := ZMod.natCast_zmod_val _
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have e : (Lattice4D.shift x μ) μ - m = ((dist μ m x + 1 : ℕ) : ZMod (N μ)) := by
    push_cast; rw [hc, shift_qtorus]; simp [qshift]; ring
  split_ifs with h1
  · rw [dist, e, ZMod.val_natCast_of_lt (by omega)]
  · have : dist μ m x + 1 = 2 * h := by omega
    rw [dist, e, this, hz, ZMod.val_zero]

theorem dist_shift_ne (x : QTorus N) {ν : Fin 4} (hν : ν ≠ μ) :
    dist μ m (Lattice4D.shift x ν) = dist μ m x := by
  simp [dist, shift_qtorus, qshift, hν.symm]

/-- The links of `p` lie on the closed side of `p`. -/
theorem link_side (hN : N μ = 2 * h) (p : Plaquette (QTorus N)) {ℓ : Link (QTorus N)}
    (hℓ : ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
      ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩) :
    sL μ m h ℓ = 0 ∨ sL μ m h ℓ = sP μ m h p := by
  obtain ⟨x, a, b, hab⟩ := p
  have hlt := dist_lt μ m hN x
  have hab' : a ≠ b := hab.ne
  by_cases ha : a = μ
  · subst ha
    have hb : b ≠ a := hab'.symm
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, side, true_or, if_true, hb, if_false,
        dist_shift_self a m hN, dist_shift_ne a m x hb] <;>
      split_ifs <;> first | omega | simp
  by_cases hb : b = μ
  · subst hb
    rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, side, or_true, if_true, ha, if_false,
        dist_shift_self b m hN, dist_shift_ne b m x ha] <;>
      split_ifs <;> omega
  · rcases hℓ with rfl | rfl | rfl | rfl <;>
      simp only [sL, sP, ha, hb, or_self, dist_shift_ne μ m x ha, dist_shift_ne μ m x hb] <;> simp

theorem plaqTerm_congr {U U' : GaugeConfig G (QTorus N)} (p : Plaquette (QTorus N))
    (hU : ∀ ℓ : Link (QTorus N), (ℓ = ⟨p.site, p.dir1⟩ ∨ ℓ = ⟨Lattice4D.shift p.site p.dir1, p.dir2⟩ ∨
      ℓ = ⟨Lattice4D.shift p.site p.dir2, p.dir1⟩ ∨ ℓ = ⟨p.site, p.dir2⟩) → U ℓ = U' ℓ) :
    plaqTerm U p = plaqTerm U' p := by
  unfold plaqTerm plaquetteHolonomy
  simp only [hU _ (Or.inl rfl), hU _ (Or.inr (Or.inl rfl)), hU _ (Or.inr (Or.inr (Or.inl rfl))),
    hU _ (Or.inr (Or.inr (Or.inr rfl)))]

end YangMills.TrackBI
