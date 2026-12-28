import YangMills.TrackEN.HiggsGauge

/-!
# Track CL, part 2: SU(2) with a Higgs field inside pure SU(2) on the hypercubic lattice itself

Track EN put a self-loop at each site. Here there are no extra loops: the lattice is a periodic hypercubic lattice, the variables are its links, with Haar measure, and the weight is a function of
traces of closed loops of bounded length. A block of side 3 gives one coarse site.

* `word_integral`: words that each contain a link of their own, once, and used by no other word, are independent and Haar distributed;
* `fine_eq`: the partition function `ZFine` on the torus with the sides `3 N` is the partition function of the graph with one loop per site on the torus with the sides `N`;
* `freeze`: a weight `exp(-m (tr h / 2)²)` on the loops tends, as `m → ∞`, to loops of trace zero;
* `closed_class`: a closed set of functions of the box that contains all these pure SU(2) theories contains U(1) Wilson theory at every coupling;
* `fine_fails`: on a box where U(1) fails the test, such a pure SU(2) theory fails it.

The mass gap is not proved.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B
open YangMills.TrackG YangMills.TrackEN

noncomputable section

namespace YangMills.TrackCL

local notation "G2" => UGroup.su2.carrier

/-! ## Words with a private link -/

section Word

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {F J : Type*} [Fintype F] [Fintype J]

/-- **Words with private links are independent and Haar distributed.** -/
theorem word_integral (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (p : J → F) (hp : Function.Injective p)
    (a b : J → (F → G) → G) (ca : ∀ j, Continuous (a j)) (cb : ∀ j, Continuous (b j)) (ia : ∀ j U U', (∀ f, f ∉ Set.range p → U f = U' f) → a j U = a j U')
    (ib : ∀ j U U', (∀ f, f ∉ Set.range p → U f = U' f) → b j U = b j U') (φ : (J → G) → ℝ) (hφ : Continuous φ) :
    ∫ U : F → G, φ (fun j => a j U * U (p j) * b j U) ∂(Measure.pi fun _ => μ) = ∫ u : J → G, φ u ∂(Measure.pi fun _ => μ) := by
  classical
  let q : F → Prop := fun f => ∃ j, p j = f
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : F => G) q
  have me := (measurePreserving_piEquivPiSubtypeProd (fun _ : F => μ) q).symm
  let Φ : (F → G) → ℝ := fun U => φ (fun j => a j U * U (p j) * b j U)
  have cΦ : Continuous Φ := hφ.comp (continuous_pi fun j => ((ca j).mul (continuous_apply (p j))).mul (cb j))
  have ce : Continuous e.symm := by
    refine continuous_pi fun f => ?_
    by_cases h : q f
    · have : (fun z => e.symm z f) = fun z => z.1 ⟨f, h⟩ := by
        funext z; simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
      rw [this]; fun_prop
    · have : (fun z => e.symm z f) = fun z => z.2 ⟨f, h⟩ := by
        funext z; simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
      rw [this]; fun_prop
  have e1 : ∀ x y (f : F) (h : q f), e.symm (x, y) f = x ⟨f, h⟩ := fun x y f h => by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
  have e2 : ∀ x x' y (f : F), ¬ q f → e.symm (x, y) f = e.symm (x', y) f := fun x x' y f h => by
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, h]
  let g : J ≃ Subtype q := Equiv.ofInjective p hp
  have mg := measurePreserving_piCongrLeft (α := fun _ : Subtype q => G) (fun _ => μ) g
  have key : ∀ y, ∫ x, Φ (e.symm (x, y)) ∂(Measure.pi fun _ : Subtype q => μ) = ∫ u : J → G, φ u ∂(Measure.pi fun _ => μ) := fun y => by
    let A : J → G := fun j => a j (e.symm (1, y))
    let B : J → G := fun j => b j (e.symm (1, y))
    have h1 : ∀ x, Φ (e.symm (x, y)) = φ (fun j => A j * x (g j) * B j) := fun x => by
      show φ _ = φ _
      congr 1; funext j
      rw [ia j _ (e.symm (1, y)) fun f h => e2 _ _ _ f h, ib j _ (e.symm (1, y)) fun f h => e2 _ _ _ f h, e1 x y (p j) ⟨j, rfl⟩]
      rfl
    simp only [h1]
    rw [← mg.integral_comp']
    have h2 : ∀ (u : J → G) j, MeasurableEquiv.piCongrLeft (fun _ : Subtype q => G) g u (g j) = u j := fun u j => by
      rw [MeasurableEquiv.coe_piCongrLeft]; exact Equiv.piCongrLeft_apply_apply (fun _ : Subtype q => G) g u j
    simp only [h2]
    have mp : MeasurePreserving (fun (u : J → G) j => A j * u j * B j) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
      measurePreserving_pi _ _ fun j => (measurePreserving_mul_right μ (B j)).comp (measurePreserving_mul_left μ (A j))
    conv_rhs => rw [← mp.map_eq]
    exact (integral_map mp.measurable.aemeasurable hφ.aestronglyMeasurable).symm
  calc ∫ U, Φ U ∂(Measure.pi fun _ : F => μ) = ∫ z, Φ (e.symm z) ∂((Measure.pi fun _ : Subtype q => μ).prod (Measure.pi fun _ => μ)) := (me.integral_comp' Φ).symm
    _ = ∫ y, ∫ x, Φ (e.symm (x, y)) ∂(Measure.pi fun _ : Subtype q => μ) ∂(Measure.pi fun _ => μ) := integral_prod_symm _ (integrable_cont (cΦ.comp ce))
    _ = _ := by simp only [key]; simp

end Word

/-! ## The torus and its refinement -/

/-- Sites of the periodic lattice with the sides `N`. -/
abbrev Site (N : Fin 4 → ℕ) := ∀ i, ZMod (N i)

/-- One step in the direction `μ`. -/
def st {N : Fin 4 → ℕ} (μ : Fin 4) : Site N := Pi.single μ 1

/-- The hypercubic torus: the link `(x, μ)` runs from `x` to `x + μ`. -/
def torus (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] : Graph where
  V := Site N
  E := Site N × Fin 4
  P := Site N × {p : Fin 4 × Fin 4 // p.1 < p.2}
  s e := e.1
  t e := e.1 + st e.2
  a p := (p.1, p.2.1.1)
  b p := (p.1 + st p.2.1.1, p.2.1.2)
  c p := (p.1 + st p.2.1.2, p.2.1.1)
  d p := (p.1, p.2.1.2)
  ab _ := rfl
  bc _ := add_right_comm _ _ _
  cd _ := rfl
  da _ := rfl

section Fine

variable (N : Fin 4 → ℕ) [∀ i, NeZero (N i)]

/-- The sides of the fine torus. -/
abbrev tri : Fin 4 → ℕ := fun i => 3 * N i

instance : ∀ i, NeZero (tri N i) := fun i => ⟨mul_ne_zero three_ne_zero (NeZero.ne (N i))⟩

variable {N}

/-- The coarse site `x` as the fine site `3 x`. -/
def base (x : Site N) : Site (tri N) := fun i => ((3 * (x i).val : ℕ) : ZMod (3 * N i))

/-- Three fine steps are one coarse step: the words below are paths. -/
theorem base_step (x : Site N) (μ : Fin 4) : base (x + st μ) = base x + st μ + st μ + st μ := by
  funext i
  have h : ∀ y : ZMod (N i), ((3 * (x i + y).val : ℕ) : ZMod (3 * N i)) = ((3 * (x i).val + 3 * y.val : ℕ) : ZMod (3 * N i)) := fun y => by
    rw [ZMod.val_add, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, mul_add]
  by_cases hi : i = μ
  · subst hi
    simp only [base, st, Pi.add_apply, Pi.single_eq_same]
    rw [h]
    have : ((3 * (1 : ZMod (N i)).val : ℕ) : ZMod (3 * N i)) = 3 := by
      rw [ZMod.val_one_eq_one_mod, ← Nat.mul_mod_mul_left, ZMod.natCast_mod]; norm_num
    push_cast at this ⊢
    rw [this]; ring
  · simp [base, st, Pi.single_eq_of_ne hi]

theorem base_inj : Function.Injective (base (N := N)) := fun x y h => funext fun i => by
  have h1 := congrArg ZMod.val (congrFun h i)
  have l : ∀ z : ZMod (N i), 3 * z.val < 3 * N i := fun z => by have := ZMod.val_lt z; omega
  simp only [base] at h1
  rw [ZMod.val_natCast_of_lt (l _), ZMod.val_natCast_of_lt (l _)] at h1
  exact ZMod.val_injective _ (by omega)

/-- The position inside the block. -/
def res : Site (tri N) →+ (Fin 4 → ZMod 3) where
  toFun x i := ZMod.castHom (dvd_mul_right 3 (N i)) (ZMod 3) (x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

omit [∀ i, NeZero (N i)] in
theorem res_base (x : Site N) : res (base x) = 0 := by
  funext i
  show ZMod.castHom (dvd_mul_right 3 (N i)) (ZMod 3) _ = 0
  rw [base, map_natCast, Nat.cast_mul]
  have : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [this, zero_mul]

omit [∀ i, NeZero (N i)] in
theorem res_st (μ : Fin 4) : res (N := N) (st μ) = Pi.single μ 1 := by
  funext i
  show ZMod.castHom (dvd_mul_right 3 (N i)) (ZMod 3) _ = _
  by_cases h : i = μ
  · subst h; simp [st]
  · simp [st, Pi.single_eq_of_ne h]

/-- The coarse link: three fine links in a row. -/
def lk (U : Site (tri N) × Fin 4 → G2) (e : Site N × Fin 4) : G2 :=
  U (base e.1, e.2) * U (base e.1 + st e.2, e.2) * U (base e.1 + st e.2 + st e.2, e.2)

/-- The coarse loop at `x`: one step in direction 0, around the plaquette in the directions 1 and 2, and back. -/
def lp (U : Site (tri N) × Fin 4 → G2) (x : Site N) : G2 :=
  U (base x, 0) * (U (base x + st 0, 1) * U (base x + st 0 + st 1, 2) * (U (base x + st 0 + st 2, 1))⁻¹ * (U (base x + st 0, 2))⁻¹) * (U (base x, 0))⁻¹

/-- The private links. -/
def pr : (Site N × Fin 4) ⊕ Site N → Site (tri N) × Fin 4
  | .inl e => (base e.1 + st e.2, e.2)
  | .inr x => (base x + st 0 + st 1, 2)

theorem pr_inj : Function.Injective (pr (N := N)) := by
  have d : ∀ μ : Fin 4, (0 + Pi.single μ 1 : Fin 4 → ZMod 3) ≠ 0 + Pi.single 0 1 + Pi.single 1 1 := by decide
  rintro (⟨x, μ⟩ | x) (⟨y, ν⟩ | y) h
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    dsimp only [pr] at h1 h2
    subst h2
    rw [base_inj (add_right_cancel h1)]
  · obtain ⟨h1, -⟩ := Prod.ext_iff.1 h
    have := congrArg res h1
    simp only [pr, map_add, res_base, res_st] at this
    exact absurd this (d μ)
  · obtain ⟨h1, -⟩ := Prod.ext_iff.1 h
    have := congrArg res h1
    simp only [pr, map_add, res_base, res_st] at this
    exact absurd this.symm (d ν)
  · obtain ⟨h1, -⟩ := Prod.ext_iff.1 h
    rw [base_inj (add_right_cancel (add_right_cancel h1))]

omit [∀ i, NeZero (N i)] in
/-- A link is not private if its position in the block does not fit. -/
theorem not_pr {z : Site (tri N)} {μ : Fin 4} (h1 : res z ≠ Pi.single μ 1) (h2 : μ = 2 → res z ≠ Pi.single 0 1 + Pi.single 1 1) : (z, μ) ∉ Set.range (pr (N := N)) := by
  rintro ⟨⟨x, ν⟩ | x, h⟩
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    dsimp only [pr] at a b
    subst b
    exact h1 (by rw [← a, map_add, res_base, res_st, zero_add])
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 h
    dsimp only [pr] at a b
    exact h2 b.symm (by rw [← a, map_add, map_add, res_base, res_st, res_st, zero_add])

/-- **The pure SU(2) theory on the fine torus.** The weight is a product over closed loops: Wilson's weight for coarse plaquettes (12 fine links), a weight for each `h x` that depends on the trace of one
fine plaquette, and Wilson's weight at coupling `n` for the loops `h x · U · (h y)⁻¹ · U⁻¹`. -/
def ZFine (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β : ℝ) (n m : ℕ) : ℝ := ∫ U : Site (tri N) × Fin 4 → G2,
  (wil (torus N) β (lk U) * ∏ e : Site N × Fin 4, plaq ht (lp U e.1) (lk U e) (lp U (e.1 + st e.2)) ^ n) *
    (∏ x : Site N, Real.exp (-(ht (lp U x)) ^ 2)) ^ m ∂(Measure.pi fun _ => haarG UGroup.su2)

/-- The weight on the coarse torus, for links and one free loop at each site. -/
def body (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β : ℝ) (n : ℕ) (z : (Site N × Fin 4 → G2) × (Site N → G2)) : ℝ :=
  wil (torus N) β z.1 * ∏ e : Site N × Fin 4, plaq ht (z.2 e.1) (z.1 e) (z.2 (e.1 + st e.2)) ^ n

/-- The integral over the links. -/
def inner (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (β : ℝ) (n : ℕ) (k : Site N → G2) : ℝ := ∫ U : Site N × Fin 4 → G2, body N β n (U, k) ∂(Measure.pi fun _ => haarG UGroup.su2)

/-- The weight of the loops. -/
def wt (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (k : Site N → G2) : ℝ := ∏ x : Site N, Real.exp (-(ht (k x)) ^ 2)

theorem continuous_wil (Γ : Graph) (β : ℝ) : Continuous (wil Γ β) := by
  unfold wil
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
  have ca := continuous_apply (A := fun _ : Γ.E => G2) (Γ.a p)
  have cb := continuous_apply (A := fun _ : Γ.E => G2) (Γ.b p)
  have cc := continuous_apply (A := fun _ : Γ.E => G2) (Γ.c p)
  have cd := continuous_apply (A := fun _ : Γ.E => G2) (Γ.d p)
  exact continuous_ht.comp (((ca.mul cb).mul cc.inv).mul cd.inv)

theorem continuous_body (β : ℝ) (n : ℕ) : Continuous (body N β n) := by
  refine ((continuous_wil (torus N) β).comp continuous_fst).mul (continuous_finsetProd _ fun e _ => ?_)
  have := continuous_ht
  unfold plaq
  fun_prop

theorem continuous_wt : Continuous (wt N) := by
  have := continuous_ht
  refine continuous_finsetProd _ fun x _ => ?_
  fun_prop

/-- **The fine theory is the coarse theory with loops.** -/
theorem fine_eq (β : ℝ) (n m : ℕ) : ZFine N β n m =
    ∫ k : Site N → G2, inner N β n k * wt N k ^ m ∂(Measure.pi fun _ => haarG UGroup.su2) := by
  let ψ : (Site N × Fin 4 → G2) × (Site N → G2) → ℝ := fun z => body N β n z * wt N z.2 ^ m
  have cψ : Continuous ψ := (continuous_body β n).mul ((continuous_wt.comp continuous_snd).pow m)
  let φ : ((Site N × Fin 4) ⊕ Site N → G2) → ℝ := fun u => ψ (fun e => u (.inl e), fun x => u (.inr x))
  have cφ : Continuous φ := cψ.comp (by fun_prop)
  let a : (Site N × Fin 4) ⊕ Site N → (Site (tri N) × Fin 4 → G2) → G2 := fun j U => match j with
    | .inl e => U (base e.1, e.2)
    | .inr x => U (base x, 0) * U (base x + st 0, 1)
  let b : (Site N × Fin 4) ⊕ Site N → (Site (tri N) × Fin 4 → G2) → G2 := fun j U => match j with
    | .inl e => U (base e.1 + st e.2 + st e.2, e.2)
    | .inr x => (U (base x + st 0 + st 2, 1))⁻¹ * (U (base x + st 0, 2))⁻¹ * (U (base x, 0))⁻¹
  have h := word_integral (haarG UGroup.su2) pr pr_inj a b
    (by rintro (e | x) <;> dsimp only [a] <;> fun_prop) (by rintro (e | x) <;> dsimp only [b] <;> fun_prop)
    (by
      rintro (⟨x, μ⟩ | x) U U' h <;> dsimp only [a]
      · refine h _ (not_pr ?_ ?_) <;> rw [res_base] <;> revert μ <;> decide
      · rw [h _ (not_pr ?_ ?_), h _ (not_pr ?_ ?_)] <;> simp only [map_add, res_base, res_st] <;> decide)
    (by
      rintro (⟨x, μ⟩ | x) U U' h <;> dsimp only [b]
      · refine h _ (not_pr ?_ ?_) <;> simp only [map_add, res_base, res_st] <;> revert μ <;> decide
      · rw [h _ (not_pr ?_ ?_), h (base x + st 0, 2) (not_pr ?_ ?_), h (base x, 0) (not_pr ?_ ?_)] <;> simp only [map_add, res_base, res_st] <;> decide)
    φ cφ
  have e1 : ZFine N β n m = ∫ U : Site (tri N) × Fin 4 → G2, φ (fun j => a j U * U (pr j) * b j U) ∂(Measure.pi fun _ => haarG UGroup.su2) := by
    unfold ZFine
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have l1 : (fun e => a (.inl e) U * U (pr (.inl e)) * b (.inl e) U) = lk U := rfl
    have l2 : (fun x => a (.inr x) U * U (pr (.inr x)) * b (.inr x) U) = lp U := by
      funext x; dsimp only [a, b, pr, lp]; group
    show _ = ψ (fun e => a (.inl e) U * U (pr (.inl e)) * b (.inl e) U, fun x => a (.inr x) U * U (pr (.inr x)) * b (.inr x) U)
    rw [l1, l2]
    rfl
  rw [e1, h]
  have ms := measurePreserving_sumPiEquivProdPi (X := fun _ : (Site N × Fin 4) ⊕ Site N => G2) (fun _ => haarG UGroup.su2)
  have e2 : ∫ u, φ u ∂(Measure.pi fun _ : (Site N × Fin 4) ⊕ Site N => haarG UGroup.su2) =
      ∫ z, ψ z ∂((Measure.pi fun _ : Site N × Fin 4 => haarG UGroup.su2).prod (Measure.pi fun _ : Site N => haarG UGroup.su2)) := ms.integral_comp' ψ
  rw [e2, integral_prod_symm _ (integrable_cont cψ)]
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  exact integral_mul_const (wt N k ^ m) fun U => body N β n (U, k)

/-! ## Freezing the trace of the loops -/

/-- Every element of SU(2) of trace zero is conjugate to `diag(i, -i)`. -/
theorem conj_qi (k : G2) (h : ht k = 0) : ∃ g : G2, k = g * qi * g⁻¹ := by
  have hs : k.1 * star k.1 = 1 := UGroup.su2.mul_star_self k
  have hd : k.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 k.2).2
  have adj : star k.1 = k.1.adjugate := by
    have h1 : k.1.adjugate * k.1 = 1 := by rw [Matrix.adjugate_mul, hd, one_smul]
    calc star k.1 = k.1.adjugate * k.1 * star k.1 := by rw [h1, one_mul]
      _ = k.1.adjugate := by rw [mul_assoc, hs, mul_one]
  have h11 : star (k.1 0 0) = k.1 1 1 := by
    have := congrFun (congrFun adj 0) 0
    rwa [Matrix.star_apply, Matrix.adjugate_fin_two] at this
  have h10 : star (k.1 0 1) = -k.1 1 0 := by
    have := congrFun (congrFun adj 1) 0
    rwa [Matrix.star_apply, Matrix.adjugate_fin_two] at this
  obtain ⟨y, hy⟩ : ∃ y : ℝ, k.1 0 0 = Complex.I * y := by
    refine ⟨(k.1 0 0).im, Complex.ext ?_ (by simp)⟩
    rw [ht, Matrix.trace_fin_two, ← h11] at h
    simp at h ⊢; linarith
  have r : Complex.normSq (k.1 0 1) = 1 - y ^ 2 := by
    have := row_norm k 0
    rw [hy] at this
    simp [Complex.normSq_apply] at this ⊢
    nlinarith
  have e11 : k.1 1 1 = -(Complex.I * y) := by rw [← h11, hy]; simp
  have e10 : k.1 1 0 = -(starRingEnd ℂ) (k.1 0 1) := by rw [starRingEnd_apply, h10, neg_neg]
  obtain ⟨b, hb⟩ : ∃ b, b = k.1 0 1 := ⟨_, rfl⟩
  rw [← hb] at r e10
  have bb : b * (starRingEnd ℂ) b = 1 - (y : ℂ) ^ 2 := by rw [Complex.mul_conj, r]; push_cast; ring
  have km : k.1 = !![Complex.I * y, b; -(starRingEnd ℂ) b, -(Complex.I * y)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hy, e11, e10, hb]
  by_cases y1 : y = 1
  · have b0 : b = 0 := by rw [y1] at r; simpa using r
    refine ⟨1, ?_⟩
    rw [one_mul, inv_one, mul_one]
    apply Subtype.ext
    rw [km, b0, y1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [qi]
  · have yl : y < 1 := lt_of_le_of_ne (by nlinarith [Complex.normSq_nonneg b]) y1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (√(2 * (1 - y)))⁻¹ := ⟨_, rfl⟩
    have c2 : c ^ 2 * (2 * (1 - y)) = 1 := by
      rw [hc, inv_pow, Real.sq_sqrt (by linarith)]; exact inv_mul_cancel₀ (by linarith)
    have c2' : (c : ℂ) ^ 2 * (2 * (1 - y)) = 1 := by exact_mod_cast c2
    let g : G2 := ⟨!![c * b, Complex.I * (c * (1 - y)); Complex.I * (c * (1 - y)), c * (starRingEnd ℂ) b], by
      show _ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ
      rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
        · linear_combination (c : ℂ) ^ 2 * bb - (c : ℂ) ^ 2 * (1 - y) ^ 2 * Complex.I_sq + c2'
        · ring
        · ring
        · linear_combination (c : ℂ) ^ 2 * bb - (c : ℂ) ^ 2 * (1 - y) ^ 2 * Complex.I_sq + c2'
      · rw [Matrix.det_fin_two]
        simp
        linear_combination (c : ℂ) ^ 2 * bb - (c : ℂ) ^ 2 * (1 - y) ^ 2 * Complex.I_sq + c2'⟩
    refine ⟨g, ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, km]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, qi, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (c : ℂ) * bb - (c : ℂ) * (y - 1) * y * Complex.I_sq + (c : ℂ) * (1 - y) * Complex.I_sq
    · linear_combination -(c : ℂ) * bb + (c : ℂ) * (y - 1) * y * Complex.I_sq - (c : ℂ) * (1 - y) * Complex.I_sq
    · ring

theorem ht_qi : ht qi = 0 := by simp [ht, qi, Matrix.trace_fin_two]

/-- A gauge transformation of the links of the torus. -/
def gtr (g : Site N → G2) (U : Site N × Fin 4 → G2) : Site N × Fin 4 → G2 := gauge (fun e => e.1) (fun e => e.1 + st e.2) g U

theorem wil_gtr (β : ℝ) (g : Site N → G2) (U : Site N × Fin 4 → G2) : wil (torus N) β (gtr g U) = wil (torus N) β U := by
  have h : ∀ p, _ := fun p => (congrArg ht (gauge_plaq (torus N) g U p)).trans (ht_conj _ _)
  exact congrArg (fun r => Real.exp (β * r)) (Finset.sum_congr rfl fun p _ => h p)

theorem body_gtr (β : ℝ) (n : ℕ) (k g : Site N → G2) (U : Site N × Fin 4 → G2) : body N β n (gtr g U, fun x => g x * k x * (g x)⁻¹) = body N β n (U, k) := by
  refine congrArg₂ (· * ·) (wil_gtr β g U) (Finset.prod_congr rfl fun e _ => congrArg (· ^ n) ?_)
  show plaq ht (g e.1 * k e.1 * (g e.1)⁻¹) (g e.1 * U e * (g (e.1 + st e.2))⁻¹) (g (e.1 + st e.2) * k (e.1 + st e.2) * (g (e.1 + st e.2))⁻¹) = plaq ht (k e.1) (U e) (k (e.1 + st e.2))
  unfold plaq
  rw [← ht_conj (g e.1) (k e.1 * U e * (k (e.1 + st e.2))⁻¹ * (U e)⁻¹)]
  congr 3
  group

/-- Gauge invariance: the inner integral depends on the loops only up to conjugation. -/
theorem inner_conj (β : ℝ) (n : ℕ) (k g : Site N → G2) : inner N β n (fun x => g x * k x * (g x)⁻¹) = inner N β n k := by
  have cf : Continuous fun U : Site N × Fin 4 → G2 => body N β n (U, fun x => g x * k x * (g x)⁻¹) := (continuous_body β n).comp (continuous_id.prodMk continuous_const)
  have mp : MeasurePreserving (gtr g) (Measure.pi fun _ : Site N × Fin 4 => haarG UGroup.su2) (Measure.pi fun _ => haarG UGroup.su2) :=
    measurePreserving_gauge _ _ _ g
  unfold inner
  conv_lhs => rw [← mp.map_eq]
  rw [integral_map mp.measurable.aemeasurable cf.aestronglyMeasurable]
  simp only [body_gtr]

/-- The constant of the loops. -/
def dm (N : Fin 4 → ℕ) [∀ i, NeZero (N i)] (m : ℕ) : ℝ := ∫ k : Site N → G2, wt N k ^ m ∂(Measure.pi fun _ => haarG UGroup.su2)

/-- One factor per site, so it drops out of a defect. -/
theorem dm_eq (m : ℕ) : dm N m = (∫ u : G2, Real.exp (-(ht u) ^ 2) ^ m ∂(haarG UGroup.su2)) ^ Fintype.card (Site N) := by
  have e : ∀ k : Site N → G2, wt N k ^ m = ∏ x, Real.exp (-(ht (k x)) ^ 2) ^ m := fun k => (Finset.prod_pow _ _ _).symm
  unfold dm
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun (_ : Site N) u => Real.exp (-(ht u) ^ 2) ^ m)]
  simp

/-- **The loops freeze at trace zero.** The limit is the theory of Track EN. -/
theorem freeze (β : ℝ) (n : ℕ) : Tendsto (fun m => ZFine N β n m / dm N m) atTop (𝓝 (ZHiggs (torus N) β n)) := by
  let σ : Site N → G2 := fun _ => qi
  have cw : Continuous (wt N) := continuous_wt
  have l1 : ∀ (k : Site N → G2) x, Real.exp (-(ht (k x)) ^ 2) ≤ 1 := fun k x => Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (ht (k x))])
  have l0 : ∀ (k : Site N → G2) x, 0 ≤ Real.exp (-(ht (k x)) ^ 2) := fun k x => (Real.exp_pos _).le
  have ci : Continuous (inner N β n) := by
    have h : Continuous (Function.uncurry fun (k : Site N → G2) (U : Site N × Fin 4 → G2) => body N β n (U, k)) := (continuous_body β n).comp continuous_swap
    have := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : Site N × Fin 4 => haarG UGroup.su2) h isCompact_univ
    simp only [setIntegral_univ] at this
    exact this
  have z : ∀ k, wt N k = 1 → inner N β n k - inner N β n σ = 0 := fun k hk => by
    have all : ∀ x, ht (k x) = 0 := fun x => by
      have h2 : wt N k ≤ Real.exp (-(ht (k x)) ^ 2) := by
        show ∏ x, _ ≤ _
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
        exact mul_le_of_le_one_right (l0 k x) (Finset.prod_le_one (fun i _ => l0 k i) fun i _ => l1 k i)
      rw [hk, Real.one_le_exp_iff] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    choose g hg using fun x => conj_qi (k x) (all x)
    rw [show k = fun x => g x * σ x * (g x)⁻¹ from funext hg, inner_conj, sub_self]
  have w1 : wt N σ = 1 := Finset.prod_eq_one fun x _ => by simp [σ, ht_qi]
  have key := tendsto_peak (μ := Measure.pi fun _ : Site N => haarG UGroup.su2) cw (fun k => Finset.prod_nonneg fun x _ => l0 k x)
    (fun k => Finset.prod_le_one (fun x _ => l0 k x) fun x _ => l1 k x) σ w1 (ci.sub continuous_const) z
  have lim : ZHiggs (torus N) β n = inner N β n σ := by
    have h : ∀ g : Site N → G2, inner N β n (fun x => g x * σ x * (g x)⁻¹) = inner N β n σ := fun g => inner_conj β n σ g
    show ∫ g : Site N → G2, inner N β n (fun x => g x * σ x * (g x)⁻¹) ∂(Measure.pi fun _ => haarG UGroup.su2) = _
    simp only [h]; simp
  rw [lim]
  have := key.add_const (inner N β n σ)
  rw [zero_add] at this
  refine this.congr fun m => ?_
  have hI := integral_pow_pos (μ := Measure.pi fun _ : Site N => haarG UGroup.su2) cw (fun k => Finset.prod_nonneg fun x _ => l0 k x) σ w1 m
  rw [fine_eq]
  have d : dm N m = ∫ k, wt N k ^ m ∂(Measure.pi fun _ : Site N => haarG UGroup.su2) := rfl
  have e : ∫ k, (inner N β n k - inner N β n σ) * wt N k ^ m ∂(Measure.pi fun _ : Site N => haarG UGroup.su2) =
      ∫ k, inner N β n k * wt N k ^ m ∂(Measure.pi fun _ => haarG UGroup.su2) - inner N β n σ * ∫ k, wt N k ^ m ∂(Measure.pi fun _ => haarG UGroup.su2) := by
    rw [← integral_const_mul]
    exact (integral_congr_ae (Eventually.of_forall fun k => sub_mul _ _ _)).trans (integral_sub (integrable_cont (ci.mul (cw.pow m))) (integrable_cont (continuous_const.mul (cw.pow m))))
  rw [d]
  refine (congrArg (fun r => r / _ + _) e).trans ?_
  field_simp
  ring

end Fine

/-! ## No closed property excludes U(1) -/

/-- The sides of a box. -/
abbrev Box := Fin 4 → ℕ+

instance (N : Box) : ∀ i, NeZero ((fun i => (N i : ℕ)) i) := fun i => ⟨(N i).pos.ne'⟩

/-- The pure SU(2) theory with the constants `β, n, m` on all boxes, up to one constant per link and one per loop. -/
def family (β : ℝ) (n m : ℕ) (N : Box) : ℝ := ZFine (fun i => (N i : ℕ)) β n m / dm (fun i => (N i : ℕ)) m / cn n ^ Fintype.card (torus fun i => (N i : ℕ)).E

/-- U(1) Wilson theory on all boxes. -/
def u1 (β : ℝ) (N : Box) : ℝ := ZU1 (torus fun i => (N i : ℕ)) β

/-- **No closed property excludes U(1).** If a set of functions of the box is closed under limits box by box and contains all the pure SU(2) theories `family β n m`, then it contains U(1) Wilson theory at
the same `β`, and with it every limit of U(1) theories that the set does not lose under a change of scale. -/
theorem closed_class (P : Set (Box → ℝ)) (hP : IsClosed P) (β : ℝ) (h : ∀ n m, family β n m ∈ P) : u1 β ∈ P := by
  have h1 : ∀ n, (fun N : Box => ZHiggs (torus fun i => (N i : ℕ)) β n / cn n ^ Fintype.card (torus fun i => (N i : ℕ)).E) ∈ P := fun n =>
    hP.mem_of_tendsto (tendsto_pi_nhds.2 fun N => (freeze (N := fun i => (N i : ℕ)) β n).div_const _) (Eventually.of_forall fun m => h n m)
  exact hP.mem_of_tendsto (tendsto_pi_nhds.2 fun N => su2_partition_tendsto (torus fun i => (N i : ℕ)) β) (Eventually.of_forall h1)

/-- **A pure SU(2) theory on a hypercubic torus fails the box test wherever U(1) does.** `a` is the box `2L × (4L)³`, `b` the box `(4L)⁴`; the fine tori have three times these sides. -/
theorem fine_fails (a b : Box) (hab : Fintype.card (Site fun i => (b i : ℕ)) = 2 * Fintype.card (Site fun i => (a i : ℕ))) (β θ : ℝ)
    (hU : θ < 2 * Real.log (u1 β a) - Real.log (u1 β b)) :
    ∃ n m, θ < 2 * Real.log (ZFine (fun i => (a i : ℕ)) β n m) - Real.log (ZFine (fun i => (b i : ℕ)) β n m) := by
  have hE : Fintype.card (torus fun i => (b i : ℕ)).E = 2 * Fintype.card (torus fun i => (a i : ℕ)).E := by
    have c : ∀ N : Box, Fintype.card (torus fun i => (N i : ℕ)).E = Fintype.card (Site fun i => (N i : ℕ)) * 4 := fun N => by
      show Fintype.card (Site (fun i => (N i : ℕ)) × Fin 4) = _
      rw [Fintype.card_prod, Fintype.card_fin]
    rw [c, c, hab]; ring
  have pos : ∀ N : Box, ∀ᶠ n in atTop, 0 < ZHiggs (torus fun i => (N i : ℕ)) β n := fun N => by
    filter_upwards [(su2_partition_tendsto (torus fun i => (N i : ℕ)) β).eventually (lt_mem_nhds (ZU1_pos _ β))] with n h
    exact (div_pos_iff_of_pos_right (pow_pos (cn_pos n) _)).1 h
  obtain ⟨n, hn, pa, pb⟩ := ((higgs_fails (torus fun i => (a i : ℕ)) (torus fun i => (b i : ℕ)) hE β θ hU).and ((pos a).and (pos b))).exists
  have ta := freeze (N := fun i => (a i : ℕ)) β n
  have tb := freeze (N := fun i => (b i : ℕ)) β n
  have lim := ((ta.log pa.ne').const_mul 2).sub (tb.log pb.ne')
  obtain ⟨m, hm, qa, qb⟩ := ((lim.eventually (lt_mem_nhds hn)).and ((ta.eventually (lt_mem_nhds pa)).and (tb.eventually (lt_mem_nhds pb)))).exists
  refine ⟨n, m, hm.trans_eq ?_⟩
  have za : ZFine (fun i => (a i : ℕ)) β n m ≠ 0 := fun h => by simp [h] at qa
  have zb : ZFine (fun i => (b i : ℕ)) β n m ≠ 0 := fun h => by simp [h] at qb
  have da : dm (fun i => (a i : ℕ)) m ≠ 0 := fun h => by simp [h] at qa
  have db : dm (fun i => (b i : ℕ)) m ≠ 0 := fun h => by simp [h] at qb
  rw [Real.log_div za da, Real.log_div zb db, dm_eq, dm_eq, Real.log_pow, Real.log_pow, hab]
  push_cast
  ring

end YangMills.TrackCL

#print axioms YangMills.TrackCL.fine_fails
#print axioms YangMills.TrackCL.base_step
#print axioms YangMills.TrackCL.fine_eq
#print axioms YangMills.TrackCL.freeze
#print axioms YangMills.TrackCL.closed_class
