import MassGap.FluxSectorsLarge
import MassGap.FluxSectorsSO3

/-! # A cube that is not clean has a large plaquette

`clean_of_small`: for any covering group with a conjugation invariant neighbourhood of `1` as `near`, there is
`t > 0` such that a 3-cube is clean as soon as its six plaquettes have action below `t`, at side at least 2.

Proof: lift the seven links of a tree in the cube in any way. The lifts of the other five links are then fixed by
small lifts of five plaquettes (`lift_cube`). The sixth lifted plaquette is a product of conjugates of these five,
so it is small too. This is the lattice Bianchi identity. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Function
open scoped Topology

variable {g : GaugeGroup}

/-- The algebra of one cube. `i₀ … i₃`, `j₀ … j₃`, `k₀ … k₃` are the links along the three axes. -/
theorem lift_cube {G : Type} [Group G] (i₀ j₀ j₁ k₀ k₁ k₂ k₃ a₁ a₂ a₃ a₄ a₅ : G) :
    let i₁ := j₀⁻¹ * a₁⁻¹ * i₀ * j₁
    let i₂ := k₀⁻¹ * a₂⁻¹ * i₀ * k₁
    let i₃ := k₂⁻¹ * a₃⁻¹ * i₁ * k₃
    let j₂ := k₀⁻¹ * a₄⁻¹ * j₀ * k₂
    let j₃ := k₁⁻¹ * a₅⁻¹ * j₁ * k₃
    i₀ * (j₁ * (i₁⁻¹ * j₀⁻¹)) = a₁ ∧ i₀ * (k₁ * (i₂⁻¹ * k₀⁻¹)) = a₂ ∧ i₁ * (k₃ * (i₃⁻¹ * k₂⁻¹)) = a₃ ∧
    j₀ * (k₂ * (j₂⁻¹ * k₀⁻¹)) = a₄ ∧ j₁ * (k₃ * (j₃⁻¹ * k₁⁻¹)) = a₅ ∧
    i₂ * (j₃ * (i₃⁻¹ * j₂⁻¹)) =
      k₀⁻¹ * (a₂⁻¹ * (i₀ * a₅⁻¹ * i₀⁻¹) * a₁ * (j₀ * a₃ * j₀⁻¹) * a₄) * k₀⁻¹⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> group

/-- Small elements: `A` is preserved by conjugation and inversion, and products of five are near `1`. -/
theorem exists_small (κ : Cover g) [CompactSpace κ.G] (h1 : (1 : κ.G) ∈ κ.near) :
    ∃ A : Set κ.G, IsOpen A ∧ (1 : κ.G) ∈ A ∧ (∀ a ∈ A, a⁻¹ ∈ A) ∧ (∀ c, ∀ a ∈ A, c * a * c⁻¹ ∈ A) ∧
      ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, ∀ a₅ ∈ A, a₁ * a₂ * a₃ * a₄ * a₅ ∈ κ.near := by
  obtain ⟨V, hVo, hV1, hV⟩ := exists_open_nhds_one_mul_subset (κ.near_open.mem_nhds h1)
  obtain ⟨W, hWo, hW1, hW⟩ := exists_open_nhds_one_mul_subset (hVo.mem_nhds hV1)
  obtain ⟨X, hXo, hX1, hX⟩ := exists_open_nhds_one_mul_subset (hWo.mem_nhds hW1)
  let B : Set κ.G := X ∩ X⁻¹
  have hBo : IsOpen B := hXo.inter hXo.inv
  let A : Set κ.G := {a | ∀ c, c * a * c⁻¹ ∈ B}
  have hA : A = (Prod.snd '' {q : κ.G × κ.G | q.1 * q.2 * q.1⁻¹ ∉ B})ᶜ := by
    ext a; simp [A]
  have hAB : ∀ a ∈ A, a ∈ B := fun a ha => by simpa using ha 1
  refine ⟨A, ?_, fun c => ?_, fun a ha c => ?_, fun c a ha d => ?_, ?_⟩
  · rw [hA]
    refine (isClosedMap_snd_of_compactSpace _ ?_).isOpen_compl
    exact (hBo.preimage (by fun_prop : Continuous fun q : κ.G × κ.G => q.1 * q.2 * q.1⁻¹)).isClosed_compl
  · simpa [B] using hX1
  · have := ha c
    have e : c * a⁻¹ * c⁻¹ = (c * a * c⁻¹)⁻¹ := by group
    rw [e]
    exact ⟨by simpa using this.2, by simpa using this.1⟩
  · have := ha (d * c)
    have e : d * (c * a * c⁻¹) * d⁻¹ = d * c * a * (d * c)⁻¹ := by group
    rw [e]; exact this
  · intro a₁ h₁ a₂ h₂ a₃ h₃ a₄ h₄ a₅ h₅
    have m : ∀ a ∈ A, a ∈ X := fun a ha => (hAB a ha).1
    have t1 : a₁ * a₂ ∈ W := hX (Set.mul_mem_mul (m _ h₁) (m _ h₂))
    have t2 : a₃ * a₄ ∈ W := hX (Set.mul_mem_mul (m _ h₃) (m _ h₄))
    have t3 : a₁ * a₂ * (a₃ * a₄) ∈ V := hW (Set.mul_mem_mul t1 t2)
    have t4 : a₅ ∈ W := by simpa using hX (Set.mul_mem_mul (m _ h₅) hX1)
    have t5 : a₅ ∈ V := by simpa using hW (Set.mul_mem_mul t4 hW1)
    have := hV (Set.mul_mem_mul t3 t5)
    simpa [mul_assoc] using this

/-! ## Small action means close to `1` -/

/-- The action of one group element. -/
def act (u : g.image) : ℝ := 1 - (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

theorem continuous_act : Continuous (act : g.image → ℝ) :=
  continuous_const.sub ((Complex.continuous_re.comp
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace)).div_const _)

theorem act_pos {u : g.image} (hu : u ≠ 1) : 0 < act u := by
  have h : act u = FluxChess.dG (BoxBridge.imageEquiv g u) 1 ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ)) :=
    FluxChess.one_sub_reTr (G := BoxBridge.toUGroup g) (BoxBridge.imageEquiv g u)
  rw [h]
  have h0 : FluxChess.dG (BoxBridge.imageEquiv g u) 1 ≠ 0 := by
    intro h0
    refine hu ((BoxBridge.imageEquiv g).injective ?_)
    rw [map_one]
    have h1 : FluxChess.toE (((BoxBridge.imageEquiv g u) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) -
        ((1 : (BoxBridge.toUGroup g).carrier) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) = 0 :=
      norm_eq_zero.1 h0
    apply Subtype.ext
    ext i j
    have := congrFun (congrArg WithLp.ofLp h1) (i, j)
    exact sub_eq_zero.1 this
  positivity

theorem exists_act {O : Set g.image} (hO : IsOpen O) (h1 : (1 : g.image) ∈ O) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : g.image, act u < t → u ∈ O := by
  haveI := compactSpace_image g
  rcases (Oᶜ).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun u _ => by rw [Set.compl_empty_iff] at h; rw [h]; trivial⟩
  · obtain ⟨u, hu, hm⟩ := hO.isClosed_compl.isCompact.exists_isMinOn h continuous_act.continuousOn
    refine ⟨act u, act_pos fun e => hu (e ▸ h1), fun w hw => ?_⟩
    by_contra hc
    exact absurd (hm hc) (not_le.2 hw)

/-! ## One cube -/

section Cube
variable {l : ℕ+}

theorem others (a : Axis) : ∃ i j k : Axis, i < j ∧ j < k ∧ i ≠ a ∧ j ≠ a ∧ k ≠ a ∧
    ∀ b, b ≠ a → b = i ∨ b = j ∨ b = k := by
  revert a; decide

theorem site_ne (hl : 2 ≤ l.val) (x : Site l) {a b : Axis} (hab : a ≠ b) :
    x + Pi.single a 1 ≠ x ∧ x + Pi.single a 1 ≠ x + Pi.single b 1 ∧
    x + Pi.single a 1 + Pi.single b 1 ≠ x ∧ x + Pi.single a 1 + Pi.single b 1 ≠ x + Pi.single a 1 ∧
    x + Pi.single a 1 + Pi.single b 1 ≠ x + Pi.single b 1 := by
  haveI : Fact (1 < l.val) := ⟨hl⟩
  have h1 : (1 : ZMod l.val) ≠ 0 := one_ne_zero
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrFun h a; simp at this
  · have := congrFun h a; simp [hab] at this
  · have := congrFun h a; simp [hab] at this
  · have := congrFun h b; simp [hab.symm] at this
  · have := congrFun h a; simp [hab] at this

theorem solve {H : Type} [Group H] {I₀ J₁ I₁ J₀ P : H} (h : P = I₀ * (J₁ * (I₁⁻¹ * J₀⁻¹))) :
    J₀⁻¹ * P⁻¹ * I₀ * J₁ = I₁ := by rw [h]; group

set_option maxHeartbeats 1000000 in
/-- **A cube with six small plaquettes is clean.** -/
theorem clean_of_small (κ : Cover g) [CompactSpace κ.G] (h1 : (1 : κ.G) ∈ κ.near)
    (hc : ∀ a x, x ∈ κ.near → a * x * a⁻¹ ∈ κ.near) :
    ∃ t : ℝ, 0 < t ∧ ∀ l : ℕ+, 2 ≤ l.val → ∀ (U : Configuration g l) (c : Site l × Axis),
      (∀ p ∈ faces c, pterm U p < t) → U ∈ clean κ c := by
  classical
  obtain ⟨A, hAo, hA1, hAi, hAc, hA5⟩ := exists_small κ h1
  have hAn : ∀ a ∈ A, a ∈ κ.near := fun a ha => by simpa using hA5 a ha 1 hA1 1 hA1 1 hA1 1 hA1
  obtain ⟨t, ht, hO⟩ := exists_act (κ.isOpenMap A hAo) ⟨1, hA1, map_one _⟩
  refine ⟨t, ht, fun l hl U c hU => ?_⟩
  obtain ⟨x, d⟩ := c
  obtain ⟨i, j, k, hij, hjk, hi, hj, hk, hall⟩ := others d
  have hik := hij.trans hjk
  have nij := hij.ne; have njk := hjk.ne; have nik := hik.ne
  obtain ⟨sj, sjk, tjk, tjk1, tjk2⟩ := site_ne hl x njk
  obtain ⟨si, sik, tik, tik1, tik2⟩ := site_ne hl x nik
  obtain ⟨sk, -, -, -, -⟩ := site_ne hl x nik.symm
  -- small lifts of five plaquettes
  have face : ∀ (y : Site l) (a b : Axis) (hab : a < b), (y, (⟨(a, b), hab⟩ : Directions)) ∈ faces (x, d) →
      ∃ z ∈ A, κ.π z = plaquette U y a b := fun y a b hab hf => by
    have h2 : act (plaquette U y a b) < t := hU (y, ⟨(a, b), hab⟩) hf
    have h3 := hO (plaquette U y a b) h2
    exact h3
  obtain ⟨a₁, hA₁, e₁⟩ := face x i j hij ⟨hi, hj, Or.inl rfl⟩
  obtain ⟨a₂, hA₂, e₂⟩ := face x i k hik ⟨hi, hk, Or.inl rfl⟩
  obtain ⟨a₃, hA₃, e₃⟩ := face (x + Pi.single j 1) i k hik ⟨hi, hk, Or.inr ⟨j, hj, nij.symm, njk, rfl⟩⟩
  obtain ⟨a₄, hA₄, e₄⟩ := face x j k hjk ⟨hj, hk, Or.inl rfl⟩
  obtain ⟨a₅, hA₅, e₅⟩ := face (x + Pi.single i 1) j k hjk ⟨hj, hk, Or.inr ⟨i, hi, nij, nik, rfl⟩⟩
  choose v hv using fun e => κ.surj (U e)
  obtain ⟨i₀, hi₀⟩ : ∃ z, z = v (x, i) := ⟨_, rfl⟩
  obtain ⟨j₀, hj₀⟩ : ∃ z, z = v (x, j) := ⟨_, rfl⟩
  obtain ⟨j₁, hj₁⟩ : ∃ z, z = v (x + Pi.single i 1, j) := ⟨_, rfl⟩
  obtain ⟨k₀, hk₀⟩ : ∃ z, z = v (x, k) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ z, z = v (x + Pi.single i 1, k) := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ z, z = v (x + Pi.single j 1, k) := ⟨_, rfl⟩
  obtain ⟨k₃, hk₃⟩ : ∃ z, z = v (x + Pi.single i 1 + Pi.single j 1, k) := ⟨_, rfl⟩
  obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆⟩ := lift_cube i₀ j₀ j₁ k₀ k₁ k₂ k₃ a₁ a₂ a₃ a₄ a₅
  obtain ⟨i₁, hi₁⟩ : ∃ z, z = j₀⁻¹ * a₁⁻¹ * i₀ * j₁ := ⟨_, rfl⟩
  obtain ⟨i₂, hi₂⟩ : ∃ z, z = k₀⁻¹ * a₂⁻¹ * i₀ * k₁ := ⟨_, rfl⟩
  rw [← hi₁] at q₁ q₃ q₆
  rw [← hi₂] at q₂ q₆
  obtain ⟨i₃, hi₃⟩ : ∃ z, z = k₂⁻¹ * a₃⁻¹ * i₁ * k₃ := ⟨_, rfl⟩
  obtain ⟨j₂, hj₂⟩ : ∃ z, z = k₀⁻¹ * a₄⁻¹ * j₀ * k₂ := ⟨_, rfl⟩
  obtain ⟨j₃, hj₃⟩ : ∃ z, z = k₁⁻¹ * a₅⁻¹ * j₁ * k₃ := ⟨_, rfl⟩
  rw [← hi₃] at q₃ q₆
  rw [← hj₂] at q₄ q₆
  rw [← hj₃] at q₅ q₆
  obtain ⟨u, hu⟩ : ∃ u : Site l × Axis → κ.G, u = update (update (update (update (update v
    (x + Pi.single j 1, i) i₁) (x + Pi.single k 1, i) i₂) (x + Pi.single j 1 + Pi.single k 1, i) i₃)
    (x + Pi.single k 1, j) j₂) (x + Pi.single i 1 + Pi.single k 1, j) j₃ := ⟨_, rfl⟩
  have ui₀ : u (x, i) = i₀ := by
    simp [hu, hi₀, nij, sj.symm, sk.symm, tjk.symm]
  have ui₁ : u (x + Pi.single j 1, i) = i₁ := by
    simp [hu, nij, sjk, tjk1.symm]
  have ui₂ : u (x + Pi.single k 1, i) = i₂ := by
    simp [hu, nij, tjk2.symm]
  have ui₃ : u (x + Pi.single j 1 + Pi.single k 1, i) = i₃ := by
    simp [hu, nij]
  have uj₀ : u (x, j) = j₀ := by
    simp [hu, hj₀, nij.symm, sk.symm, tik.symm]
  have uj₁ : u (x + Pi.single i 1, j) = j₁ := by
    simp [hu, hj₁, nij.symm, sik, tik1.symm]
  have uj₂ : u (x + Pi.single k 1, j) = j₂ := by
    simp [hu, tik2.symm]
  have uj₃ : u (x + Pi.single i 1 + Pi.single k 1, j) = j₃ := by
    simp [hu]
  have uk : ∀ y, u (y, k) = v (y, k) := fun y => by
    simp [hu, nik.symm, njk.symm]
  have cji : x + Pi.single j 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single j 1 := add_right_comm _ _ _
  have cki : x + Pi.single k 1 + Pi.single i 1 = x + Pi.single i 1 + Pi.single k 1 := add_right_comm _ _ _
  have ckj : x + Pi.single k 1 + Pi.single j 1 = x + Pi.single j 1 + Pi.single k 1 := add_right_comm _ _ _
  -- the new links still lie over `U`
  have p₁ : κ.π i₁ = U (x + Pi.single j 1, i) := by
    simp only [hi₁, map_mul, map_inv, e₁, hi₀, hj₀, hj₁, hv]; exact solve rfl
  have p₂ : κ.π i₂ = U (x + Pi.single k 1, i) := by
    simp only [hi₂, map_mul, map_inv, e₂, hi₀, hk₀, hk₁, hv]; exact solve rfl
  have p₃ : κ.π i₃ = U (x + Pi.single j 1 + Pi.single k 1, i) := by
    simp only [hi₃, map_mul, map_inv, e₃, p₁, hk₂, hk₃, hv]
    refine solve ?_
    rw [plaquette, cji]
  have p₄ : κ.π j₂ = U (x + Pi.single k 1, j) := by
    simp only [hj₂, map_mul, map_inv, e₄, hj₀, hk₀, hk₂, hv]; exact solve rfl
  have p₅ : κ.π j₃ = U (x + Pi.single i 1 + Pi.single k 1, j) := by
    simp only [hj₃, map_mul, map_inv, e₅, hj₁, hk₁, hk₃, hv]; exact solve rfl
  have r₁ : coverPlaq u (x, ⟨(i, j), hij⟩) ∈ κ.near := by
    simp only [coverPlaq, ui₀, uj₁, ui₁, uj₀]; rw [q₁]; exact hAn _ hA₁
  have r₂ : coverPlaq u (x, ⟨(i, k), hik⟩) ∈ κ.near := by
    simp only [coverPlaq, ui₀, uk, ui₂]
    simp only [← hk₀, ← hk₁, ← hk₂, ← hk₃]; rw [q₂]; exact hAn _ hA₂
  have r₃ : coverPlaq u (x + Pi.single j 1, ⟨(i, k), hik⟩) ∈ κ.near := by
    simp only [coverPlaq, ui₁, uk, ui₃, cji]
    simp only [← hk₀, ← hk₁, ← hk₂, ← hk₃]; rw [q₃]; exact hAn _ hA₃
  have r₄ : coverPlaq u (x, ⟨(j, k), hjk⟩) ∈ κ.near := by
    simp only [coverPlaq, uj₀, uk, uj₂]
    simp only [← hk₀, ← hk₁, ← hk₂, ← hk₃]; rw [q₄]; exact hAn _ hA₄
  have r₅ : coverPlaq u (x + Pi.single i 1, ⟨(j, k), hjk⟩) ∈ κ.near := by
    simp only [coverPlaq, uj₁, uk, uj₃]
    simp only [← hk₀, ← hk₁, ← hk₂, ← hk₃]; rw [q₅]; exact hAn _ hA₅
  have r₆ : coverPlaq u (x + Pi.single k 1, ⟨(i, j), hij⟩) ∈ κ.near := by
    simp only [coverPlaq, ui₂, cki, ckj, uj₃, ui₃, uj₂]
    rw [q₆]; refine hc _ _ ?_
    exact hA5 _ (hAi _ hA₂) _ (hAc _ _ (hAi _ hA₅)) _ hA₁ _ (hAc _ _ hA₃) _ hA₄
  refine ⟨u, fun e => ?_, ?_⟩
  · by_cases h5 : e = (x + Pi.single i 1 + Pi.single k 1, j)
    · rw [h5, uj₃, p₅]
    by_cases h4 : e = (x + Pi.single k 1, j)
    · rw [h4, uj₂, p₄]
    by_cases h3 : e = (x + Pi.single j 1 + Pi.single k 1, i)
    · rw [h3, ui₃, p₃]
    by_cases h2 : e = (x + Pi.single k 1, i)
    · rw [h2, ui₂, p₂]
    by_cases h1 : e = (x + Pi.single j 1, i)
    · rw [h1, ui₁, p₁]
    · rw [hu, update_of_ne h5, update_of_ne h4, update_of_ne h3, update_of_ne h2, update_of_ne h1, hv]
  · rintro ⟨y, ⟨⟨a, b⟩, hab⟩⟩ ⟨ha, hb, hy⟩
    simp only at ha hb hy hab
    rcases hall a ha with rfl | rfl | rfl <;> rcases hall b hb with rfl | rfl | rfl <;>
      first
      | exact absurd hab (lt_irrefl _)
      | exact absurd hab (not_lt.2 (le_of_lt (by assumption)))
      | skip
    all_goals
      rcases hy with rfl | ⟨m, hm1, hm2, hm3, rfl⟩
      · assumption
      · rcases hall m hm1 with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hm2
          | exact absurd rfl hm3
          | assumption

end Cube

end YangMills.LocalBox

#print axioms YangMills.LocalBox.clean_of_small
