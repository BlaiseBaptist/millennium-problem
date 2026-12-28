import YangMills.TrackH.Main

/-!
# Track BF, vortex part 1: axis symmetry of the twisted partition function, any gauge group

`twPartition_perm`: relabelling the axes. `Ztw_swap01`: a twist through the `(0,1)` planes is
symmetric in the two sides of that plane. `Ztw_swapS`: spatial axes may be exchanged together with
the components of the twist. No positivity is used.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMillsMassGap.LSymm YangMills.TrackH

namespace YangMills.TrackBF.Vortex

variable {d : ℕ} {G : UGroup d}

section Perm

variable {N : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4))

/-- Relabelling of plaquettes, with the two directions sorted again. -/
def plq (p : Plaquette (QTorus N)) : Plaquette (QTorus (N ∘ π)) :=
  if h : π.symm p.dir1 < π.symm p.dir2 then ⟨qperm N π p.site, π.symm p.dir1, π.symm p.dir2, h⟩
  else ⟨qperm N π p.site, π.symm p.dir2, π.symm p.dir1,
    lt_of_le_of_ne (not_lt.1 h) fun e => p.h_lt.ne (π.symm.injective e).symm⟩

theorem plq_inj : Function.Injective (plq (N := N) π) := by
  rintro ⟨x, a, b, h⟩ ⟨y, c, d, h'⟩ e
  unfold plq at e
  split_ifs at e with h1 h2 h2 <;> simp only [Plaquette.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
  · obtain ⟨rfl, rfl, rfl⟩ := e; rfl
  · obtain ⟨-, rfl, rfl⟩ := e; exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨-, rfl, rfl⟩ := e; exact absurd (h.trans h') (lt_irrefl _)
  · obtain ⟨rfl, rfl, rfl⟩ := e; rfl

theorem twTerm_eq {X : Type} [Lattice4D X] (s : Plaquette X → ZMod 2) (U : GaugeConfig G X)
    (p : Plaquette X) : twTerm s U p = 1 - sgn (s p) * (1 - pterm U p.site p.dir1 p.dir2) := by
  unfold twTerm pterm plaquetteHolonomy
  ring

theorem pterm_plq (V : GaugeConfig G (QTorus (N ∘ π))) (p : Plaquette (QTorus N)) :
    pterm (fun ℓ => V (linkMap (qperm N π) π.symm ℓ)) p.site p.dir1 p.dir2 =
      pterm V (plq π p).site (plq π p).dir1 (plq π p).dir2 := by
  have h : pterm (fun ℓ => V (linkMap (qperm N π) π.symm ℓ)) p.site p.dir1 p.dir2 =
      pterm V (qperm N π p.site) (π.symm p.dir1) (π.symm p.dir2) := by
    simp only [pterm, linkMap, Equiv.coe_fn_mk, qperm_shift]
  rw [h]
  unfold plq
  split_ifs
  · rfl
  · exact pterm_symm _ _ _ _

variable [∀ μ, NeZero (N μ)] [∀ μ, NeZero ((N ∘ π) μ)]

theorem plq_bij : Function.Bijective (plq (N := N) π) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨plq_inj π, by
    rw [card_plaquette, card_plaquette, Fintype.card_congr (qperm N π)]⟩

theorem twPartition_perm (β : ℝ) (s : Plaquette (QTorus (N ∘ π)) → ZMod 2) :
    twPartition G β (fun p => s (plq π p)) = twPartition G β s := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Link (QTorus (N ∘ π)) => haarG G)
    (linkMap (qperm N π) π.symm)
  have hi := hmp.integral_comp' (g := fun V : GaugeConfig G (QTorus (N ∘ π)) => twBoltz β s V)
  unfold twPartition haarConfigG
  refine Eq.trans ?_ hi
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  obtain ⟨V, hV⟩ : ∃ V, V = MeasurableEquiv.piCongrLeft
    (fun _ : Link (QTorus (N ∘ π)) => G.carrier) (linkMap (qperm N π) π.symm) U := ⟨_, rfl⟩
  have hU : U = fun ℓ => V (linkMap (qperm N π) π.symm ℓ) := funext fun ℓ => by
    rw [hV]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier)
      (linkMap (qperm N π) π.symm) U ℓ).symm
  show twBoltz β _ U = twBoltz β s (MeasurableEquiv.piCongrLeft
    (fun _ : Link (QTorus (N ∘ π)) => G.carrier) (linkMap (qperm N π) π.symm) U)
  rw [← hV]
  unfold twBoltz
  have h : ∑ p, twTerm (fun p => s (plq π p)) U p = ∑ p, twTerm s V p := by
    rw [← (plq_bij π).sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [twTerm_eq, twTerm_eq, ← pterm_plq, ← hU]
  rw [h]

end Perm

theorem coord_congr {N : Fin 4 → ℕ} (x : QTorus N) {μ ν : Fin 4} (h : μ = ν) :
    x μ = (0 : QTorus N) μ ↔ x ν = (0 : QTorus N) ν := by subst h; rfl

/-- A twist through the planes `(0, i+1)` is carried to one through `(0, i'+1)`. -/
theorem stack1_plq {N : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (hπ : ∀ c, π.symm c = π c) (i i' : Fin 3)
    (h : (π 0 = 0 ∧ π i.succ = i'.succ) ∨ (π 0 = i.succ ∧ i' = i))
    (p : Plaquette (QTorus N)) : stack1 i' 0 (plq π p) = stack1 i (0 : QTorus N) p := by
  obtain ⟨x, a, b, hab⟩ := p
  have inv : ∀ c, π (π c) = c := fun c => by rw [← hπ (π c), Equiv.symm_apply_apply]
  have q : ∀ μ ν, π μ = ν → (qperm N π x μ = (0 : QTorus (N ∘ π)) μ ↔
      x ν = (0 : QTorus N) ν) := fun μ ν e => coord_congr x e
  have hb : b ≠ 0 := ((Fin.zero_le a).trans_lt hab).ne'
  unfold stack1
  refine if_congr ?_ rfl rfl
  unfold plq
  rcases h with ⟨h0, hi⟩ | ⟨h0, rfl⟩
  · have hi' : π i'.succ = i.succ := by rw [← hi, inv]
    have hz : ∀ c, π c = 0 ↔ c = 0 := fun c =>
      ⟨fun e => by rw [← inv c, e, h0], fun e => by rw [e, h0]⟩
    have hc : ∀ c, π c = i'.succ ↔ c = i.succ := fun c =>
      ⟨fun e => by rw [← inv c, e, hi'], fun e => by rw [e, hi]⟩
    split_ifs with h1
    · simp only [hπ, hz, hc]
      exact and_congr_right fun _ => and_congr_right fun _ => and_congr (q 0 0 h0) (q _ _ hi')
    · simp only [hπ] at h1
      simp only [hπ, hz, hb, false_and, false_iff]
      rintro ⟨rfl, -⟩
      rw [h0] at h1
      exact h1 (Fin.pos_of_ne_zero fun e => hb ((hz b).1 e))
  · have hi : π i'.succ = 0 := by rw [← h0, inv]
    have hz : ∀ c, π c = 0 ↔ c = i'.succ := fun c =>
      ⟨fun e => by rw [← inv c, e, h0], fun e => by rw [e, hi]⟩
    have hc : ∀ c, π c = i'.succ ↔ c = 0 := fun c =>
      ⟨fun e => by rw [← inv c, e, hi], fun e => by rw [e, h0]⟩
    split_ifs with h1
    · simp only [hπ] at h1
      simp only [hπ, hz, hc, hb, false_and, and_false, false_iff]
      rintro ⟨rfl, rfl, -⟩
      rw [hi] at h1
      exact absurd h1 (Fin.not_lt_zero _)
    · simp only [hπ, hz, hc]
      constructor
      · rintro ⟨h2, h3, h4, h5⟩; exact ⟨h3, h2, (q _ 0 hi).1 h5, (q 0 _ h0).1 h4⟩
      · rintro ⟨h2, h3, h4, h5⟩; exact ⟨h3, h2, (q 0 _ h0).2 h5, (q _ 0 hi).2 h4⟩

/-- The unit twist through the `(0, i+1)` planes. -/
def e1 (i : Fin 3) : K3 := Pi.single i 1

theorem stack_e1 {N : Fin 4 → ℕ} (i : Fin 3) :
    stack (e1 i) (fun _ => (0 : QTorus N)) = stack1 i 0 := by
  unfold stack e1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem Ztw_perm (β : ℝ) (N : Fin 4 → ℕ) (hN : ∀ μ, 0 < N μ) (π : Equiv.Perm (Fin 4))
    (hπ : ∀ c, π.symm c = π c) (i i' : Fin 3)
    (h : (π 0 = 0 ∧ π i.succ = i'.succ) ∨ (π 0 = i.succ ∧ i' = i)) :
    Ztw G β (N ∘ π) (e1 i') = Ztw G β N (e1 i) := by
  haveI : ∀ μ, NeZero (N μ) := fun μ => ⟨(hN μ).ne'⟩
  haveI : ∀ μ, NeZero ((N ∘ π) μ) := fun μ => ⟨(hN _).ne'⟩
  rw [Ztw, Ztw, dif_pos hN, dif_pos (show ∀ μ, 0 < (N ∘ π) μ from fun μ => hN (π μ)), stack_e1, stack_e1]
  exact (twPartition_perm π β _).symm.trans
    (congrArg (twPartition G β) (funext fun p => stack1_plq π hπ i i' h p))

/-- **The two sides of the twisted plane may be exchanged.** -/
theorem Ztw_swap01 (β : ℝ) {a b c f : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) :
    Ztw G β ![b, a, c, f] (e1 0) = Ztw G β ![a, b, c, f] (e1 0) := by
  rw [← Ztw_perm (G := G) β ![a, b, c, f] (fun μ => by fin_cases μ <;> assumption)
    (Equiv.swap 0 1) (fun _ => rfl) 0 0 (Or.inr ⟨by decide, rfl⟩)]
  congr 1
  funext μ; fin_cases μ <;> rfl

/-- **On a box with equal spatial sides the three unit twists agree.** -/
theorem Ztw_unit (β : ℝ) {t s : ℕ} (ht : 0 < t) (hs : 0 < s) (i : Fin 3) :
    Ztw G β ![t, s, s, s] (e1 i) = Ztw G β ![t, s, s, s] (e1 0) := by
  rw [← Ztw_perm (G := G) β ![t, s, s, s] (fun μ => by fin_cases μ <;> assumption)
    (Equiv.swap 1 i.succ) (fun _ => rfl) 0 i (Or.inl ⟨by revert i; decide, by revert i; decide⟩)]
  congr 1
  funext μ; fin_cases i <;> fin_cases μ <;> rfl

end YangMills.TrackBF.Vortex
