import Mathlib

/-! # Translations act unipotently on a countable-dimensional representation with boosts

Let `R a` be a one-parameter group of linear maps and `B s` injective maps with
`R a B s = B s R (e^s a)`, as for light-like translations and boosts. If the orbits stay in a
countable union of finite-dimensional subspaces and are continuous, then every `R a - 1` is
nilpotent on every orbit (`unipotent_orbit`).

Baire's theorem makes each orbit span a finite-dimensional space. A joint eigenvector of
all `R a` with a nontrivial character would be moved by the boosts to eigenvectors of one `R a`
with uncountably many eigenvalues. -/

noncomputable section
namespace YangMills.Spectrum
open Filter Set Module
open scoped Topology Cardinal

/-- One-parameter groups preserved by a rescaling family. -/
structure BoostedGroup {F : Type*} [AddCommGroup F] [Module ℂ F] (R B : ℝ → F →ₗ[ℂ] F) :
    Prop where
  zero (x : F) : R 0 x = x
  add (a b : ℝ) (x : F) : R (a + b) x = R a (R b x)
  injective (s : ℝ) : Function.Injective (B s)
  comm (a s : ℝ) (x : F) : R a (B s x) = B s (R (Real.exp s * a) x)

section Algebra
variable {F : Type*} [AddCommGroup F] [Module ℂ F] {R B : ℝ → F →ₗ[ℂ] F}

theorem BoostedGroup.swap (h : BoostedGroup R B) (a b : ℝ) (x : F) :
    R a (R b x) = R b (R a x) := by rw [← h.add, ← h.add, add_comm]

theorem BoostedGroup.nsmul (h : BoostedGroup R B) (k : ℕ) (a : ℝ) {N : Submodule ℂ F}
    (hN : ∀ x ∈ N, R a x ∈ N) : ∀ x ∈ N, R (k * a) x ∈ N := by
  induction k with
  | zero => intro x hx; simpa [h.zero] using hx
  | succ k ih =>
    intro x hx
    rw [show ((k + 1 : ℕ) : ℝ) * a = k * a + a by push_cast; ring, h.add]
    exact ih _ (hN x hx)

/-- A commuting family on a nonzero finite-dimensional space has a joint eigenvector. -/
theorem BoostedGroup.exists_joint (h : BoostedGroup R B) : ∀ (d : ℕ) (N : Submodule ℂ F),
    FiniteDimensional ℂ N → finrank ℂ N = d → N ≠ ⊥ → (∀ a, ∀ x ∈ N, R a x ∈ N) →
    ∃ x ∈ N, x ≠ 0 ∧ ∀ a, ∃ c : ℂ, R a x = c • x := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro N fin hd hN inv
    by_cases hs : ∀ a, ∃ c : ℂ, ∀ x ∈ N, R a x = c • x
    · obtain ⟨x, hx, h0⟩ := N.ne_bot_iff.mp hN
      exact ⟨x, hx, h0, fun a => (hs a).imp fun c hc => hc x hx⟩
    · push Not at hs
      obtain ⟨a, ha⟩ := hs
      have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hN
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((R a).restrict (inv a))
      obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
      obtain ⟨y, hy, hyc⟩ := ha c
      let N' : Submodule ℂ F := N ⊓ LinearMap.ker (R a - c • LinearMap.id)
      have hmem : ∀ x, x ∈ N' ↔ x ∈ N ∧ R a x = c • x := fun x => by
        simp [N', sub_eq_zero]
      have hle : N' ≤ N := inf_le_left
      have hlt : N' < N := lt_of_le_of_ne hle fun e => hyc ((hmem y).mp (e ▸ hy)).2
      have fin' : FiniteDimensional ℂ N' := Submodule.finiteDimensional_of_le hle
      obtain ⟨x, hx, h1⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) N' fin' rfl
        (N'.ne_bot_iff.mpr ⟨v.1, (hmem _).mpr ⟨v.2, congrArg Subtype.val hv.apply_eq_smul⟩,
          fun e => hv.2 (Subtype.ext e)⟩)
        fun b x hx => (hmem _).mpr ⟨inv b x (hle hx), by
          rw [h.swap, ((hmem x).mp hx).2, map_smul]⟩
      exact ⟨x, hle hx, h1⟩

end Algebra

section Topological
variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℂ F] [T2Space F] {R B : ℝ → F →ₗ[ℂ] F}
  {ι : Type*} [Countable ι] {E : ι → Submodule ℂ F} [∀ i, FiniteDimensional ℂ (E i)]

/-- By Baire, a continuous orbit in a countable union of finite-dimensional subspaces spans a
finite-dimensional space. -/
theorem BoostedGroup.finite_orbit (h : BoostedGroup R B) {x : F}
    (hc : Continuous fun a => R a x) (hE : ∀ a, ∃ i, R a x ∈ E i) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun a => R a x)) := by
  obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => {a | R a x ∈ E i})
    (fun i => (E i).closed_of_finiteDimensional.preimage hc)
    (iUnion_eq_univ_iff.mpr hE)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let N : ℝ → Submodule ℂ F := fun δ => Submodule.span ℂ ((fun a => R (p + a) x) '' {a | |a| < δ})
  have mono : ∀ {δ δ'}, δ ≤ δ' → N δ ≤ N δ' := fun hle =>
    Submodule.span_mono (image_mono fun a (ha : _ < _) => ha.trans_le hle)
  have hNE : N ε ≤ E i := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    refine interior_subset (s := {a | R a x ∈ E i}) (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq]; simpa using ha
  have fin : ∀ δ ≤ ε, FiniteDimensional ℂ (N δ) := fun δ hδ =>
    Submodule.finiteDimensional_of_le ((mono hδ).trans hNE)
  classical
  have hex : ∃ k, ∃ δ, 0 < δ ∧ δ ≤ ε ∧ finrank ℂ (N δ) = k := ⟨_, ε, hε, le_rfl, rfl⟩
  obtain ⟨δ, hδ0, hδ, hk⟩ := Nat.find_spec hex
  have fδ := fin δ hδ
  have heq : N (δ / 2) = N δ := by
    refine Submodule.eq_of_le_of_finrank_le (mono (by linarith)) ?_
    rw [hk]
    exact Nat.find_min' hex ⟨δ / 2, by positivity, by linarith, rfl⟩
  have small : ∀ b, |b| < δ / 2 → ∀ y ∈ N δ, R b y ∈ N δ := by
    intro b hb y hy
    rw [← heq] at hy
    have : (N (δ / 2)).map (R b) ≤ N δ := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨b + a, ?_, ?_⟩
      · have ha' : |a| < δ / 2 := ha
        exact (abs_add_le b a).trans_lt (by linarith)
      · simp only; rw [← h.add]; congr 2; ring
    exact this (Submodule.mem_map_of_mem hy)
  have all : ∀ b, ∀ y ∈ N δ, R b y ∈ N δ := by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt (|b| / (δ / 2))
    have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
    have := h.nsmul k (b / k) (N := N δ) (small _ (by
      rw [abs_div, abs_of_pos hk0, div_lt_iff₀ hk0]
      rw [div_lt_iff₀ (by positivity)] at hk
      linarith))
    rwa [mul_div_cancel₀ _ hk0.ne'] at this
  refine Submodule.finiteDimensional_of_le (S₂ := N δ) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, rfl⟩
  have h0 : R (p + 0) x ∈ N δ := Submodule.subset_span ⟨0, by simpa using hδ0, rfl⟩
  have := all (a - p) _ h0
  rw [← h.add] at this
  simpa using this

omit [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℂ F] [T2Space F] in
/-- Linearly independent families in a countable union of finite-dimensional spaces are
countable. -/
theorem not_uncountable_independent {c : ℝ} (hc : 0 < c) {v : Ioo 0 c → F}
    (hv : LinearIndependent ℂ v) : ¬ ∀ y, v y ∈ ⨆ i, E i := by
  intro hm
  choose t ht using fun i => (Submodule.fg_def.mp (Module.Finite.iff_fg.mp
    (inferInstance : FiniteDimensional ℂ (E i))))
  have hct : (⋃ i, t i).Countable := countable_iUnion fun i => (ht i).1.countable
  have hle : ⨆ i, E i ≤ Submodule.span ℂ (⋃ i, t i) := iSup_le fun i => by
    rw [← (ht i).2]; exact Submodule.span_mono (subset_iUnion _ _)
  let w : Ioo 0 c → Submodule.span ℂ (⋃ i, t i) := fun y => ⟨v y, hle (hm y)⟩
  have hw : LinearIndependent ℂ w :=
    LinearIndependent.of_comp (Submodule.subtype _) (by simpa [w, Function.comp_def] using hv)
  have h1 := hw.cardinal_lift_le_rank
  have h2 := rank_span_le (R := ℂ) (⋃ i, t i)
  rw [Cardinal.mk_Ioo_real hc] at h1
  have h3 : #(⋃ i, t i) ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hct
  have h4 := h1.trans (Cardinal.lift_le.mpr (h2.trans h3))
  simp only [Cardinal.lift_continuum, Cardinal.lift_aleph0] at h4
  exact absurd h4 (not_le.mpr Cardinal.aleph0_lt_continuum)

/-- Joint eigenvectors have the trivial character. -/
theorem BoostedGroup.character_trivial (h : BoostedGroup R B) {x : F} (hx : x ≠ 0)
    (hc : Continuous fun a => R a x) (hB : ∀ s, B s x ∈ ⨆ i, E i) {χ : ℝ → ℂ}
    (hχ : ∀ a, R a x = χ a • x) (a : ℝ) : R a x = x := by
  have hcχ : Continuous χ := by
    rw [(isClosedEmbedding_smul_left (𝕜 := ℂ) hx).isEmbedding.continuous_iff]
    exact hc.congr hχ
  have h0 : χ 0 = 1 := by
    have := hχ 0
    rw [h.zero] at this
    exact (smul_left_injective ℂ hx (by simpa using this)).symm
  by_contra hne
  let u : ℝ → ℝ := fun s => ‖χ (Real.exp s * a) - 1‖
  have hu : Continuous u := by unfold u; fun_prop
  have hu0 : 0 < u 0 := by
    simp only [u, Real.exp_zero, one_mul, norm_pos_iff, sub_ne_zero]
    intro e
    exact hne (by rw [hχ, e, one_smul])
  have hlim : Tendsto u atBot (𝓝 0) := by
    have h1 : Tendsto (fun s => Real.exp s * a) atBot (𝓝 0) := by
      simpa using Real.tendsto_exp_atBot.mul_const a
    have h2 := ((hcχ.tendsto 0).comp h1).sub_const 1
    rw [h0, sub_self] at h2
    simpa using h2.norm
  have hsurj : ∀ y : Ioo 0 (u 0), ∃ s, u s = y := fun y => by
    obtain ⟨s, hs⟩ := (hlim.eventually_lt_const y.2.1).exists
    exact mem_range_of_exists_le_of_exists_ge hu ⟨s, hs.le⟩ ⟨0, y.2.2.le⟩
  choose s hs using hsurj
  have ind : LinearIndependent ℂ fun y => B (s y) x := by
    refine Module.End.eigenvectors_linearIndependent' (R a)
      (fun y => χ (Real.exp (s y) * a)) (fun y y' e => ?_) _ fun y => ?_
    · refine Subtype.ext ?_
      rw [← hs y, ← hs y']
      simp only [u]
      simp only at e
      rw [e]
    · refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
      · rw [h.comm, hχ, map_smul]
      · intro e; exact hx (h.injective _ (by rw [e, map_zero]))
  exact not_uncountable_independent hu0 ind fun y => hB _

/-- **Light-like translations are unipotent on orbits.** -/
theorem BoostedGroup.unipotent_orbit (h : BoostedGroup R B) {S : Set F}
    (hE : ∀ x ∈ S, ∃ i, x ∈ E i) (hR : ∀ a, ∀ x ∈ S, R a x ∈ S) (hB : ∀ s, ∀ x ∈ S, B s x ∈ S)
    (hc : ∀ x ∈ S, Continuous fun a => R a x) {x : F} (hx : x ∈ S) (a : ℝ) :
    ∃ d : ℕ, ((R a - LinearMap.id : F →ₗ[ℂ] F) ^ d) x = 0 := by
  let M := Submodule.span ℂ (range fun a => R a x)
  have fin : FiniteDimensional ℂ M := h.finite_orbit (hc x hx) fun a => hE _ (hR a x hx)
  have inv : ∀ b, ∀ y ∈ M, R b y ∈ M := fun b y hy => by
    have : M.map (R b) ≤ M := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨b + c, h.add _ _ _⟩
    exact this (Submodule.mem_map_of_mem hy)
  have contM : ∀ y ∈ M, Continuous fun b => R b y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨c, rfl⟩ := hy; exact hc _ (hR c x hx)
    | zero => simp only [map_zero]; exact continuous_const
    | add y z _ _ h1 h2 => simp only [map_add]; exact h1.add h2
    | smul c y _ h1 => simp only [map_smul]; exact h1.const_smul c
  have boostM : ∀ s, ∀ y ∈ M, B s y ∈ ⨆ i, E i := fun s y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, rfl⟩ := hy
      obtain ⟨i, hi⟩ := hE _ (hB s _ (hR c x hx))
      exact Submodule.mem_iSup_of_mem i hi
    | zero => rw [map_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c y _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1
  have invY : ∀ y ∈ M, (R a - LinearMap.id : F →ₗ[ℂ] F) y ∈ M := fun y hy =>
    sub_mem (inv a y hy) hy
  let Y : Module.End ℂ M := (R a - LinearMap.id : F →ₗ[ℂ] F).restrict invY
  set d := finrank ℂ M
  have hYp : ∀ (k : ℕ) (y : M), ((Y ^ k) y : F) = ((R a - LinearMap.id : F →ₗ[ℂ] F) ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [pow_succ', pow_succ']; exact congrArg (R a - LinearMap.id : F →ₗ[ℂ] F) (ih y)
  have swapY : ∀ b (k : ℕ) (y : F), R b (((R a - LinearMap.id : F →ₗ[ℂ] F) ^ k) y) =
      ((R a - LinearMap.id : F →ₗ[ℂ] F) ^ k) (R b y) := by
    intro b k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      simp only [LinearMap.sub_apply, map_sub, LinearMap.id_apply]
      rw [h.swap]
  let N : Submodule ℂ F := (LinearMap.range (Y ^ d)).map M.subtype
  have hNM : N ≤ M := Submodule.map_subtype_le _ _
  refine ⟨d, ?_⟩
  by_cases hN : N = ⊥
  · have : (((Y ^ d) ⟨x, Submodule.subset_span ⟨0, h.zero x⟩⟩ : M) : F) ∈ N :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    rw [hN, Submodule.mem_bot, hYp] at this
    exact this
  · exfalso
    obtain ⟨y, hy, hy0, he⟩ := h.exists_joint _ N (Submodule.finiteDimensional_of_le hNM) rfl hN
      fun b y hy => by
        obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
        refine ⟨(Y ^ d) ⟨R b z, inv b _ z.2⟩, LinearMap.mem_range_self _ _, ?_⟩
        simp only [Submodule.subtype_apply]
        rw [hYp, hYp, swapY]
    choose χ hχ using he
    have h1 := h.character_trivial (E := E) hy0 (contM y (hNM hy)) (fun s => boostM s y (hNM hy)) hχ a
    obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hy
    have h2 : (Y ^ (d + 1)) z = 0 := by
      refine Subtype.ext ?_
      rw [pow_succ', Module.End.mul_apply]
      change R a _ - _ = 0
      exact sub_eq_zero.mpr h1
    have h3 : z ∈ LinearMap.ker (Y ^ d) := by
      rw [← Module.End.ker_pow_eq_ker_pow_finrank_of_le (f := Y) (Nat.le_succ d)]
      exact h2
    exact hy0 (by rw [LinearMap.mem_ker.mp h3]; rfl)

end Topological
end YangMills.Spectrum

#print axioms YangMills.Spectrum.BoostedGroup.unipotent_orbit
