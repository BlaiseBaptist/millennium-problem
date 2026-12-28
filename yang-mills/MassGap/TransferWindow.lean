import MassGap.TransferWord

/-! # Smeared words read a time window

`word_window`: if the times of the support of `f` lie in `[ε, R)` and the mesh is fine, the word
depends only on links in the lattice times `0, …, m`, `m + 1 = (R + 1) * denominator`. So it is a
bounded measurable function of the slab variables `read m 0`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Transfer
open MeasureTheory Filter Function BoxBridge Slab

variable {g : GaugeGroup}

section Fill
variable {l : ℕ+} (m : ℕ)

/-- The configuration with prescribed slab variables, and `1` elsewhere. -/
def fill (x : SlabObs (toUGroup g) (Sl l) m) : Configuration g l := fun e =>
  if h : e.2 = Fin.last 3 then
    if k : (e.1 timeAxis).val < m + 1 then
      (imageEquiv g).symm (x.2 ⟨_, k⟩ fun i => e.1 i.castSucc) else 1
  else if k : (e.1 timeAxis).val < m + 2 then
    (imageEquiv g).symm (x.1 ⟨_, k⟩ (fun i => e.1 i.castSucc, e.2.castPred h)) else 1

theorem measurable_fill : Measurable (fill (g := g) (l := l) m) := by
  have h := (continuous_imageEquiv_symm g).measurable
  refine measurable_pi_lambda _ fun e => ?_
  unfold fill
  by_cases h1 : e.2 = Fin.last 3
  · by_cases k : (e.1 timeAxis).val < m + 1
    · simp only [dif_pos h1, dif_pos k]
      exact h.comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_snd))
    · simp only [dif_pos h1, dif_neg k]; exact measurable_const
  · by_cases k : (e.1 timeAxis).val < m + 2
    · simp only [dif_neg h1, dif_pos k]
      exact h.comp ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp measurable_fst))
    · simp only [dif_neg h1, dif_neg k]; exact measurable_const

theorem at'_val (x : Site l) :
    at' l (0 + ((x timeAxis).val : ZMod l.val)) (fun i => x i.castSucc) = x := by
  rw [zero_add, ZMod.natCast_zmod_val]
  funext i; fin_cases i <;> rfl

theorem fill_read (V : Configuration g l) (e : Site l × Axis) (he : (e.1 timeAxis).val < m + 1) :
    fill m (read m 0 V) e = V e := by
  obtain ⟨x, j⟩ := e
  unfold fill
  by_cases h1 : j = Fin.last 3
  · subst h1
    rw [dif_pos rfl, dif_pos he]
    show (imageEquiv g).symm (imageEquiv g (V (at' l (0 + ((x timeAxis).val : ZMod l.val))
      (fun i => x i.castSucc), timeAxis))) = _
    rw [at'_val, MulEquiv.symm_apply_apply]
  · rw [dif_neg h1, dif_pos (show (x timeAxis).val < m + 2 from Nat.lt_succ_of_lt he)]
    show (imageEquiv g).symm (imageEquiv g (V (at' l (0 + ((x timeAxis).val : ZMod l.val))
      (fun i => x i.castSucc), (j.castPred h1).castSucc))) = _
    rw [at'_val, MulEquiv.symm_apply_apply, Fin.castSucc_castPred]

/-- A continuous local observable is a bounded function of the slab variables. -/
theorem window_of_local {W : Configuration g l → ℂ} (hc : Continuous W)
    (hloc : ∀ U V : Configuration g l, (∀ e : Site l × Axis, (e.1 timeAxis).val < m + 1 →
      U e = V e) → W U = W V) :
    ∃ (F : SlabObs (toUGroup g) (Sl l) m → ℂ) (K : ℝ), Measurable F ∧ (∀ x, ‖F x‖ ≤ K) ∧
      ∀ V, W V = F (read m 0 V) := by
  haveI := compactSpace_configuration (g := g) l
  haveI := secondCountable_image g
  haveI : BorelSpace (Configuration g l) := Pi.borelSpace
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨W ∘ fill m, K, hc.measurable.comp (measurable_fill m), fun x => hK _ (Set.mem_univ _),
    fun V => hloc _ _ fun e he => (fill_read m V e he).symm⟩

end Fill

variable {C : WilsonFamily g} {N p : ℕ}

/-- One stencil bound for finitely many tokens. -/
theorem exists_stencil (reg : WilsonRegularity C) {n : ℕ} (v : Fin n → C.Token) :
    ∃ k : ℕ, ∀ i, ∀ N p (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V := by
  choose st hst using fun i => reg.localSupport (v i)
  refine ⟨Finset.univ.sup fun i => (st i).sup fun z => (z timeAxis).natAbs, fun i N p x U V h => ?_⟩
  refine hst i N p x U V fun e he _ => h e ?_
  obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 he
  refine ⟨z timeAxis, ?_, by rw [← hze]; rfl⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun z : Axis → ℤ => (z timeAxis).natAbs) hz).trans
    (Finset.le_sup (f := fun i => (st i).sup fun z => (z timeAxis).natAbs) (Finset.mem_univ i))

theorem word_local {n : ℕ} {v : Fin n → C.Token} {k R : ℕ}
    (hk : ∀ i, ∀ (x : Site (side C N p)) (U V : Configuration g (side C N p)),
      (∀ e : Site (side C N p) × Axis, (∃ z : ℤ, |z| ≤ k ∧ e.1 timeAxis = (z : ZMod _) +
        x timeAxis) → U e = V e) → C.insertion N p (v i) x U = C.insertion N p (v i) x V)
    {f : Points n → ℂ} {ε : ℝ} (hf : ∀ z, f z ≠ 0 → ∀ i, ε ≤ time (z i) ∧ time (z i) < R)
    (h1 : k ≤ ε * (C.denominator N : ℕ)) (h2 : k ≤ (C.denominator N : ℕ))
    (h3 : (R + 1) * (C.denominator N : ℕ) ≤ (side C N p : ℕ)) {m : ℕ}
    (hm : m + 1 = (R + 1) * (C.denominator N : ℕ)) (U V : Configuration g (side C N p))
    (h : ∀ e : Site (side C N p) × Axis, (e.1 timeAxis).val < m + 1 → U e = V e) :
    word C N p v f U = word C N p v f V := by
  unfold word
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f (pts C N p x) = 0
  · rw [hx, zero_mul, zero_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => hk i (x i) U V fun e ⟨z, hz, he⟩ => h e ?_
  obtain ⟨t1, t2⟩ := hf _ hx i
  have ht : time (pts C N p x i) = C.mesh N * ((x i timeAxis).valMinAbs : ℝ) := rfl
  have hD : (0 : ℝ) < (C.denominator N : ℕ) := by exact_mod_cast (C.denominator N).pos
  rw [ht, WilsonFamily.mesh, inv_mul_eq_div] at t1 t2
  rw [le_div_iff₀ hD] at t1
  rw [div_lt_iff₀ hD] at t2
  set τ := (x i timeAxis).valMinAbs with hτ
  have a1 : (k : ℤ) ≤ τ := by exact_mod_cast h1.trans t1
  have a2 : τ < R * (C.denominator N : ℕ) := by exact_mod_cast t2
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z + τ by linarith)
  have b1 : T < (R + 1) * (C.denominator N : ℕ) := by
    zify
    push_cast at hT
    have : (k : ℤ) ≤ (C.denominator N : ℕ) := by exact_mod_cast h2
    rw [← hT]; linarith
  have e1 : e.1 timeAxis = ((T : ℕ) : ZMod (side C N p).val) := by
    rw [he, ← ZMod.coe_valMinAbs (x i timeAxis), ← Int.cast_add, ← hτ, hT, Int.cast_natCast]
  rw [e1, ZMod.val_natCast, Nat.mod_eq_of_lt (b1.trans_le h3), hm]
  exact b1

end YangMills.Transfer
