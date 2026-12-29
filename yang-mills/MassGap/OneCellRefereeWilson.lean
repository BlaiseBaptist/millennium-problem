import MassGap.OneCellReferee

/-! # `PathCore` is false for the Wilson family

**The mass gap is not proved, and nothing here refutes it.** See `OneCellReferee.lean` for the idea.

* `link_ball`: in the Wilson law one link is spread over the group, by gauge invariance;
* `step_short`: a one-cell change that keeps one plaquette small moves a link in the first layer of a cell only a little;
* `exists_label`: some label has at least a fixed share of the Wilson law, if the complement of the core is rare;
* `not_pathCore`, `not_fluxPaths`, `not_coverPaths`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.OneCell.Referee
open MeasureTheory Filter Finset BoxBridge
open YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open YangMills.Transfer YangMills.LocalBox YangMills.Ultra YangMills.Defect
open YangMills.FluxReach YangMills.FluxReach.RefereeGraded
open scoped Topology

variable {g : GaugeGroup}

/-! ## The distance on the group -/

theorem ball_aux {d : ℕ} {G : UGroup d} (v : G.carrier) : Continuous fun u : G.carrier => FluxChess.dG (G := G) u v :=
  (FluxChess.continuous_dG (G := G)).comp (f := fun u : G.carrier => (u, v)) (Continuous.prodMk continuous_id continuous_const)

theorem pair_aux {d : ℕ} {G : UGroup d} {Y : Type*} [TopologicalSpace Y] {f f' : Y → G.carrier} (h : Continuous f) (h' : Continuous f') :
    Continuous fun y => FluxChess.dG (G := G) (f y) (f' y) := (FluxChess.continuous_dG (G := G)).comp (f := fun y => (f y, f' y)) (h.prodMk h')

/-- The distance of two group elements, as matrices. -/
def dG (u v : (toUGroup g).carrier) : ℝ := FluxChess.dG (G := toUGroup g) u v

theorem dG_nonneg (u v : (toUGroup g).carrier) : 0 ≤ dG u v := FluxChess.dG_nonneg (G := toUGroup g) u v
theorem dG_self (u : (toUGroup g).carrier) : dG u u = 0 := FluxChess.dG_self (G := toUGroup g) u
theorem dG_comm (u v : (toUGroup g).carrier) : dG u v = dG v u := FluxChess.dG_comm (G := toUGroup g) u v
theorem dG_triangle (u v w : (toUGroup g).carrier) : dG u w ≤ dG u v + dG v w := FluxChess.dG_triangle (G := toUGroup g) u v w
theorem dG_mul_left (h u v : (toUGroup g).carrier) : dG (h * u) (h * v) = dG u v := FluxChess.dG_mul_left (G := toUGroup g) h u v
theorem dG_mul_right (h u v : (toUGroup g).carrier) : dG (u * h) (v * h) = dG u v := FluxChess.dG_mul_right (G := toUGroup g) h u v
theorem continuous_ball (v : (toUGroup g).carrier) : Continuous fun u : (toUGroup g).carrier => dG u v := ball_aux v
theorem act_dG (u : g.image) : act u = dG (imageEquiv g u) 1 ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ)) :=
  FluxChess.one_sub_reTr (G := toUGroup g) (imageEquiv g u)

/-! ## One link in the Wilson law -/

section Link
variable {l : ℕ+}

/-- The link that is tested: it starts at the corner of the cell `0`, in direction `1`. -/
def eL (l : ℕ+) : Site l × Axis := (0, 1)

/-- The distance of two configurations at one link. -/
def linkD (U V : Configuration g l) : ℝ := dG (imageEquiv g (U (eL l))) (imageEquiv g (V (eL l)))

theorem continuous_link : Continuous fun U : Configuration g l => imageEquiv g (U (eL l)) :=
  (continuous_imageEquiv g).comp (continuous_apply _)

theorem continuous_linkD : Continuous fun q : Configuration g l × Configuration g l => linkD q.1 q.2 :=
  pair_aux (G := toUGroup g) (continuous_link.comp continuous_fst) (continuous_link.comp continuous_snd)

theorem continuous_linkD_left (V : Configuration g l) : Continuous fun U : Configuration g l => linkD U V :=
  pair_aux (G := toUGroup g) continuous_link continuous_const

theorem measurable_linkD : Measurable fun q : Configuration g l × Configuration g l => linkD q.1 q.2 := by
  haveI := borel_configuration (g := g) l
  haveI := Transfer.secondCountable_image g
  exact continuous_linkD.measurable

theorem measurable_near (V : Configuration g l) (r : ℝ) : MeasurableSet {U : Configuration g l | linkD U V ≤ r} := by
  haveI := borel_configuration (g := g) l
  exact (isClosed_le (continuous_linkD_left V) continuous_const).measurableSet

theorem measurable_large (t : ℝ) (q : Site l × Directions) : MeasurableSet {U : Configuration g l | t ≤ pterm U q} := by
  haveI := borel_configuration (g := g) l
  have h : Continuous fun U : Configuration g l => plaquette U q.1 q.2.val.1 q.2.val.2 := by unfold plaquette; fun_prop
  exact (isClosed_le continuous_const (continuous_act.comp h)).measurableSet

/-- Turning one link by a group element does not change its law. -/
theorem link_move (hl : 2 ≤ l.val) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    (h : (toUGroup g).carrier) {E : Set (toUGroup g).carrier} (mE : MeasurableSet E) :
    (wilsonLaw g l β haar).real {U | h * imageEquiv g (U (eL l)) ∈ E} = (wilsonLaw g l β haar).real {U | imageEquiv g (U (eL l)) ∈ E} := by
  classical
  haveI : ∀ i : Fin 4, NeZero ((fun _ : Fin 4 => l.val) i) := fun i => ⟨l.ne_zero⟩
  let k : Link (Torus fun _ => l) := ⟨(0 : Site l), 1⟩
  let F : Set (GaugeConfig (toUGroup g) (Torus fun _ => l)) := {V | V k ∈ E}
  have mF : MeasurableSet F := (measurable_pi_apply k) mE
  let r : GaugeTransformation (toUGroup g) (Torus fun _ => l) := Function.update (fun _ => 1) (0 : Site l) h
  have mr := measurable_gaugeAction (Site := Torus fun _ => l) r
  have ne : (0 : Site l) + Pi.single 1 1 ≠ 0 := fun e => by
    have e := congrFun e 1
    haveI : Fact (1 < l.val) := ⟨hl⟩
    simp at e
  have act : ∀ V : GaugeConfig (toUGroup g) (Torus fun _ => l), gaugeAction r V k = h * V k := fun V => by
    show r (0 : Site l) * V k * (r (Lattice4D.shift (0 : Site l) 1))⁻¹ = _
    have e1 : r (0 : Site l) = h := Function.update_self ..
    have e2 : r (Lattice4D.shift (0 : Site l) 1) = 1 := by
      have : Lattice4D.shift (0 : Site l) 1 = (0 : Site l) + Pi.single 1 1 := shift_eq (L := fun _ => l) 0 1
      rw [this]; exact Function.update_of_ne ne _ _
    rw [e1, e2, inv_one, mul_one]
  have h1 := wilsonLaw_real (l := l) haar hβ (mr mF)
  have h2 := wilsonLaw_real (l := l) haar hβ mF
  have h3 : (ymMeasureG (toUGroup g) (Site := Torus fun _ => l) β).real (gaugeAction r ⁻¹' F) =
      (ymMeasureG (toUGroup g) (Site := Torus fun _ => l) β).real F := by
    have := ymMeasure_gauge_invariant (Site := Torus fun _ => l) β r
    unfold Measure.real
    rw [← Measure.map_apply mr mF, this]
  have s1 : {U : Configuration g l | h * imageEquiv g (U (eL l)) ∈ E} = configE g (fun _ => l) ⁻¹' (gaugeAction r ⁻¹' F) := by
    ext U
    show _ ↔ gaugeAction r (configE g (fun _ => l) U) k ∈ E
    rw [act]; rfl
  rw [s1, h1, h3, ← h2]; rfl

/-- **One link is spread over the group.** -/
theorem link_ball (hl : 2 ≤ l.val) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] {β : ℝ} (hβ : 0 ≤ β)
    {n : ℕ} {r : ℝ} (h : Fin n → (toUGroup g).carrier) (sep : ∀ i j, i ≠ j → 2 * r < dG (h i) (h j)) (V : Configuration g l) :
    n * (wilsonLaw g l β haar).real {U | linkD U V ≤ r} ≤ 1 := by
  classical
  haveI := Sanity.wilsonLaw_isProbability l β haar
  haveI := borel_configuration (g := g) l
  let v : (toUGroup g).carrier := imageEquiv g (V (eL l))
  have cb := continuous_ball (g := g) v
  have mE : MeasurableSet {u : (toUGroup g).carrier | dG u v ≤ r} := (isClosed_le cb continuous_const).measurableSet
  have mS : ∀ i, MeasurableSet {U : Configuration g l | h i * imageEquiv g (U (eL l)) ∈ {u : (toUGroup g).carrier | dG u v ≤ r}} := fun i =>
    ((isClosed_le cb continuous_const).preimage (continuous_const.mul continuous_link)).measurableSet
  have dj : Pairwise fun i j => Disjoint {U : Configuration g l | h i * imageEquiv g (U (eL l)) ∈ {u : (toUGroup g).carrier | dG u v ≤ r}}
      {U : Configuration g l | h j * imageEquiv g (U (eL l)) ∈ {u : (toUGroup g).carrier | dG u v ≤ r}} := fun i j hij =>
    Set.disjoint_left.2 fun U h1 h2 => by
      have h1 : dG (h i * imageEquiv g (U (eL l))) v ≤ r := h1
      have h2 : dG (h j * imageEquiv g (U (eL l))) v ≤ r := h2
      have h3 := dG_triangle (h i * imageEquiv g (U (eL l))) v (h j * imageEquiv g (U (eL l)))
      rw [dG_mul_right, dG_comm v] at h3
      linarith [sep i j hij]
  have s := measureReal_iUnion_fintype (μ := wilsonLaw g l β haar) dj mS
  have e : ∀ i, (wilsonLaw g l β haar).real {U : Configuration g l | h i * imageEquiv g (U (eL l)) ∈ {u : (toUGroup g).carrier | dG u v ≤ r}} =
      (wilsonLaw g l β haar).real {U | linkD U V ≤ r} := fun i => link_move hl haar hβ (h i) mE
  rw [sum_congr rfl fun i _ => e i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  rw [← s]; exact measureReal_le_one

/-- The plaquette that is tested. Only the link `eL` lies in the cell `0`. -/
def pL (l : ℕ+) : Site l × Directions := (-Pi.single 0 1, ⟨(0, 1), by decide⟩)

theorem pterm_dG (U : Configuration g l) (p : Site l × Directions) :
    pterm U p = dG (imageEquiv g (plaquette U p.1 p.2.val.1 p.2.val.2)) 1 ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ)) :=
  act_dG (plaquette U p.1 p.2.val.1 p.2.val.2)

/-- **A small plaquette before and after pins the link.** -/
theorem step_short {Q : Type*} {cell : Site l × Axis → Q} {w : Configuration g l → ℝ} (hc : ∀ a : Axis, ∀ x : Site l, x 0 = -1 → cell (x, a) ≠ cell (eL l))
    {ε : ℝ} (hε : 0 ≤ ε) {U V : Configuration g l} (n : Near cell w U V)
    (hU : pterm U (pL l) < (ε / 2) ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ))) (hV : pterm V (pL l) < (ε / 2) ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ))) : linkD U V ≤ ε := by
  obtain ⟨-, -, y, hy⟩ := n
  have n0 : (0 : ℝ) < 2 * ((g.n + 1 : ℕ) : ℝ) := by positivity
  by_cases h : cell (eL l) = y
  · have o : ∀ (a : Axis) (x : Site l), x 0 = -1 → U (x, a) = V (x, a) := fun a x hx => hy _ fun e => hc a x hx (e.trans h.symm)
    have x0 : (-Pi.single 0 1 : Site l) 0 = -1 := by simp
    have x1 : (-Pi.single 0 1 + Pi.single 1 1 : Site l) 0 = -1 := by simp
    have e0 : (-Pi.single 0 1 + Pi.single 0 1 : Site l) = 0 := neg_add_cancel _
    have form : ∀ W : Configuration g l, plaquette W (pL l).1 (pL l).2.val.1 (pL l).2.val.2 =
        W (-Pi.single 0 1, 0) * (W (eL l) * ((W (-Pi.single 0 1 + Pi.single 1 1, 0))⁻¹ * (W (-Pi.single 0 1, 1))⁻¹)) := fun W => by
      show W (-Pi.single 0 1, 0) * (W (-Pi.single 0 1 + Pi.single 0 1, 1) * _) = _
      rw [e0]; rfl
    rw [pterm_dG, form, div_lt_div_iff_of_pos_right n0] at hU hV
    rw [o 0 _ x0, o 0 _ x1, o 1 _ x0] at hU
    have a1 := (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq hU (by linarith))
    have a2 := (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq hV (by linarith))
    set k := (V (-Pi.single 0 1 + Pi.single 1 1, 0))⁻¹ * (V (-Pi.single 0 1, 1))⁻¹
    set b := V (-Pi.single 0 1, 0)
    have t := dG_triangle (imageEquiv g (b * (U (eL l) * k))) 1 (imageEquiv g (b * (V (eL l) * k)))
    rw [dG_comm 1] at t
    simp only [map_mul] at t a1 a2
    rw [dG_mul_left, dG_mul_right] at t
    show dG _ _ ≤ ε
    linarith
  · show dG _ _ ≤ ε
    rw [hy _ h, dG_self]; exact hε

end Link

/-! ## A label with a fixed share -/

section Label
variable {C : WilsonFamily g} {N p : ℕ} {M : Type} [DecidableEq M]

/-- The law of a label is at most the Wilson law divided by its share. -/
theorem label_le (S : LocalSectors C N p) (lab : S.J → M) (m : M) (h : ∃ j, lab j = m) {s : ℝ} (hs : 0 < s)
    (share : s ≤ ∑ j with lab j = m, (S.sector j).share) {E : Set (Configuration g (side C N p))} (mE : MeasurableSet E) :
    ‖(labelWeight S lab m h).mean (E.indicator fun _ => (1 : ℂ))‖ ≤ (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E / s ∧
      (labelWeight S lab m h).meanR (E.indicator fun _ => 1) ≤ (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E / s := by
  classical
  haveI := C.probability
  set w := labelWeight S lab m h with hw
  have rE := ind_rough (T := Site (side C N p) × Axis) mE
  have cast : ∀ U, ((E.indicator (fun _ => (1 : ℝ)) U : ℝ) : ℂ) = E.indicator (fun _ => (1 : ℂ)) U := fun U => by by_cases h : U ∈ E <;> simp [h]
  have two : w.meanR (E.indicator fun _ => 1) ≤ (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E / s := by
    have hZ := integral_boltzmann_pos C N p
    set Z := ∫ U, boltzmann (C.beta N p) U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar) with hZdef
    have w1 : (wholeSector C N p).weight.toFun = boltzmann (C.beta N p) := funext fun U => one_mul _
    have e1 : (wilsonLaw g (side C N p) (C.beta N p) C.haar).real E =
        (∫ U, E.indicator (fun _ => (1 : ℝ)) U * boltzmann (C.beta N p) U ∂(Measure.pi fun _ => C.haar)) / Z := by
      have a := (wholeSector C N p).weight.meanR_eq (E.indicator fun _ => 1)
      rw [w1] at a
      rw [← hZdef] at a
      rw [← a]
      unfold Weight.meanR
      simp_rw [cast]
      rw [mean_whole, integral_indicator mE, setIntegral_const]; simp
    have e2 : ∑ j with lab j = m, (S.sector j).share = (∫ U, w.toFun U ∂(Measure.pi fun _ => C.haar)) / Z := by
      show _ = (∫ U, ∑ j with lab j = m, (S.sector j).weight.toFun U ∂(Measure.pi fun _ : Site (side C N p) × Axis => C.haar)) / Z
      rw [integral_finsetSum _ fun j _ => (S.sector j).weight.integrable_self, sum_div]
      rfl
    have le : ∀ U, w.toFun U ≤ boltzmann (C.beta N p) U := fun U => by
      show ∑ j with lab j = m, (S.sector j).chi U * boltzmann (C.beta N p) U ≤ _
      rw [← sum_mul]
      refine mul_le_of_le_one_left (Real.exp_pos _).le ?_
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => (S.sector j).chi_nonneg U).trans (S.disjoint U)
    obtain ⟨H, hH⟩ := rE.abs_le
    have i1 := w.intR rE.meas hH
    have i2 := (wholeSector C N p).weight.intR rE.meas hH
    rw [w1] at i2
    have le2 := integral_mono i1 i2 fun U => mul_le_mul_of_nonneg_left (le U) (rE.nonneg U)
    rw [e2, le_div_iff₀ hZ] at share
    rw [w.meanR_eq, e1, div_div, div_le_div_iff₀ w.pos (by positivity)]
    have n0 : 0 ≤ ∫ U, E.indicator (fun _ => (1 : ℝ)) U * w.toFun U ∂(Measure.pi fun _ => C.haar) :=
      integral_nonneg fun U => mul_nonneg (rE.nonneg U) (w.nonneg U)
    calc _ ≤ (∫ U, E.indicator (fun _ => (1 : ℝ)) U * w.toFun U ∂(Measure.pi fun _ => C.haar)) * ∫ U, w.toFun U ∂(Measure.pi fun _ => C.haar) :=
          mul_le_mul_of_nonneg_left (by linarith) n0
      _ ≤ _ := mul_le_mul_of_nonneg_right le2 w.pos.le
  refine ⟨le_of_eq_of_le ?_ two, two⟩
  have e : w.mean (E.indicator fun _ => (1 : ℂ)) = ((w.meanR (E.indicator fun _ => 1) : ℝ) : ℂ) := by
    rw [w.meanR_eq]
    unfold Weight.mean
    rw [Complex.ofReal_div]
    congr 1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun U => ?_)) (integral_complex_ofReal (f := fun U => E.indicator (fun _ => (1 : ℝ)) U * w.toFun U))
    show E.indicator (fun _ => (1 : ℂ)) U * (w.toFun U : ℂ) = ((E.indicator (fun _ => (1 : ℝ)) U * w.toFun U : ℝ) : ℂ)
    rw [Complex.ofReal_mul, cast]
  rw [e, Complex.norm_real, Real.norm_of_nonneg]
  rw [w.meanR_eq]
  exact div_nonneg (integral_nonneg fun U => mul_nonneg (rE.nonneg U) (w.nonneg U)) w.pos.le

/-- **Some label has a fixed share**, and it meets the condition on the mass in `PathCore`. -/
theorem exists_label [Fintype M] {S : LocalSectors C N p} {G : Set (Configuration g (side C N p))} (Λ : SliceLabels S G M) (hG : MeasurableSet G)
    (cov : ∀ U ∈ G, ∃ j, 0 < (S.sector j).density U) {k : ℝ} (hk : 1 ≤ k) (card : (Fintype.card M : ℝ) ≤ k) (small : offCore C N p G ≤ 1 / (4 * k ^ 2)) :
    ∃ m, (∃ j, Λ.lab j = m) ∧ offCore C N p G ≤ mass C.haar (C.beta N p) (Λ.A m) ^ 2 ∧
      1 / (4 * k) ≤ ∑ j with Λ.lab j = m, (S.sector j).share := by
  classical
  haveI := C.probability
  haveI := Sanity.wilsonLaw_isProbability (side C N p) (C.beta N p) C.haar
  have k0 : 0 < k := by linarith
  have u := Λ.uncovered hG cov
  have k1 : 1 / (4 * k ^ 2) ≤ 1 / (4 * k) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have k2 : 1 / (4 * k) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, 3 / (4 * k) ≤ mass C.haar (C.beta N p) (Λ.A m) := by
    by_contra hn
    push Not at hn
    have h1 := sum_le_sum fun m (_ : m ∈ univ) => (hn m).le
    rw [sum_const, card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card M : ℝ) * (3 / (4 * k)) ≤ k * (3 / (4 * k)) := mul_le_mul_of_nonneg_right card (by positivity)
    have h3 : k * (3 / (4 * k)) = 3 / 4 := by field_simp
    rcases isEmpty_or_nonempty M with e | ⟨⟨m⟩⟩
    · simp at u; linarith
    · have h4 := sum_lt_sum (fun m (_ : m ∈ univ) => (hn m).le) ⟨m, mem_univ m, hn m⟩
      rw [sum_const, card_univ, nsmul_eq_mul] at h4
      linarith
  have a := Λ.block_approx hG cov m (f := fun _ => (1 : ℂ)) measurable_const fun _ => by simp
  have e : (∫ U in allIn (Λ.A m), (1 : ℂ) ∂wilsonLaw g (side C N p) (C.beta N p) C.haar) = ((mass C.haar (C.beta N p) (Λ.A m) : ℝ) : ℂ) := by
    rw [setIntegral_const]; simp [mass]
  simp_rw [Weight.mean_const, mul_one] at a
  rw [e, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at a
  have a := (abs_le.1 a).2
  have e3 : 3 / (4 * k) = 3 * (1 / (4 * k)) := by ring
  have pos : 0 < 1 / (4 * k) := by positivity
  have share : 1 / (4 * k) ≤ ∑ j with Λ.lab j = m, (S.sector j).share := by linarith
  refine ⟨m, ?_, ?_, share⟩
  · by_contra h
    rw [filter_eq_empty_iff.2 fun j _ hj => h ⟨j, hj⟩, sum_empty] at share
    linarith
  · refine small.trans (le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2))
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg k]

end Label

/-! ## The refutation -/

theorem tile_corner {P D Q : ℕ+} (a : Axis) : tile P D Q (eL (P * D)) a = 0 := by
  show share P Q (linkCell P D (0, 1) a) = _
  have : linkCell P D (0, 1) a = 0 := by
    show ((((0 : ZMod (P * D : ℕ+).val).val / (D : ℕ) : ℕ)) : ZMod P.val) = _
    rw [ZMod.val_zero, Nat.zero_div, Nat.cast_zero]
  rw [this, share_zero]

theorem tile_ne {P D Q : ℕ+} (hQ : (Q : ℕ) ≤ P) (h2 : 2 ≤ (Q : ℕ)) (a : Axis) (x : Site (P * D)) (hx : x 0 = -1) :
    tile P D Q (x, a) ≠ tile P D Q (eL (P * D)) := by
  intro e
  have e := congrFun e 0
  have l1 : (((P * D : ℕ+) : ℕ+).val : ℕ) = (P : ℕ) * D := PNat.mul_coe P D
  have D0 := D.pos
  have P0 := P.pos
  have PD : 0 < (P : ℕ) * D := Nat.mul_pos P0 D0
  have v : (x 0).val = (P : ℕ) * D - 1 := by
    rw [hx, ZMod.neg_val]
    have l2 : 2 ≤ (P : ℕ) * D := (h2.trans hQ).trans (Nat.le_mul_of_pos_right _ D0)
    haveI : Fact (1 < (P * D : ℕ+).val) := ⟨by rw [l1]; omega⟩
    rw [if_neg one_ne_zero, ZMod.val_one, l1]
  have c1 : (x 0).val / (D : ℕ) = P - 1 := by
    rw [v]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul, one_mul]; omega
    · rw [Nat.sub_add_cancel P0]; omega
  have c2 : linkCell P D (x, a) 0 = ((P - 1 : ℕ) : ZMod P.val) := by
    show ((((x 0).val / (D : ℕ) : ℕ)) : ZMod P.val) = _
    rw [c1]
  have c3 : ((P - 1 : ℕ) : ZMod P.val).val = P - 1 := ZMod.val_natCast_of_lt (show (P : ℕ) - 1 < P by omega)
  have c4 : ((P : ℕ) - 1) * Q / P = Q - 1 := by
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [Nat.sub_mul, Nat.sub_mul, mul_comm (Q : ℕ)]; omega
    · rw [Nat.sub_add_cancel Q.pos, Nat.sub_mul, mul_comm (Q : ℕ)]
      have := Nat.mul_pos P0 Q.pos
      have := Q.pos
      omega
  have t1 : tile P D Q (x, a) 0 = ((Q - 1 : ℕ) : ZMod Q.val) := by
    show share P Q (linkCell P D (x, a) 0) = _
    unfold share; rw [c2, c3, c4]
  have t2 : tile P D Q (eL (P * D)) 0 = 0 := tile_corner 0
  rw [t1, t2] at e
  have := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (show (Q : ℕ) - 1 < Q by omega), ZMod.val_zero] at this
  omega

/-- Many group elements that keep a distance. -/
theorem exists_separated [Infinite g.image] (n : ℕ) : ∃ (r : ℝ) (h : Fin n → (toUGroup g).carrier), 0 < r ∧ ∀ i j, i ≠ j → 2 * r < dG (h i) (h j) := by
  classical
  let f : Fin n ↪ g.image := (Fin.valEmbedding.trans (Infinite.natEmbedding g.image))
  have pos : ∀ i j, i ≠ j → 0 < dG (imageEquiv g (f i)) (imageEquiv g (f j)) := fun i j hij => by
    have ne : f i * (f j)⁻¹ ≠ 1 := fun h => hij (f.injective (mul_inv_eq_one.1 h))
    have h := act_pos ne
    have e : act (f i * (f j)⁻¹) = dG (imageEquiv g (f i * (f j)⁻¹)) 1 ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ)) := act_dG _
    have e2 : dG (imageEquiv g (f i * (f j)⁻¹)) 1 = dG (imageEquiv g (f i)) (imageEquiv g (f j)) := by
      rw [← dG_mul_right (imageEquiv g (f j)), ← map_mul, inv_mul_cancel_right, one_mul]
    rw [e, e2] at h
    refine lt_of_le_of_ne (dG_nonneg _ _) fun h0 => ?_
    rw [← h0] at h; simp at h
  have ev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q : Fin n × Fin n, q.1 ≠ q.2 → 2 * r < dG (imageEquiv g (f q.1)) (imageEquiv g (f q.2)) :=
    eventually_all.2 fun q => by
      by_cases hq : q.1 = q.2
      · exact Eventually.of_forall fun _ h => absurd hq h
      have c : Tendsto (fun r : ℝ => 2 * r) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun r : ℝ => 2 * r) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact (c.eventually_lt_const (pos _ _ hq)).mono fun _ h _ => h
  obtain ⟨r, h, h0⟩ := (ev.and self_mem_nhdsWithin).exists
  exact ⟨r, fun i => imageEquiv g (f i), h0, fun i j hij => h (i, j) hij⟩

/-- **`PathCore` is false.** No assumption on the sectors or the labels beyond those that `pairDecay_of_paths` makes. Only `Joins` is used, so no choice of
the charge, of `δ` or of `R` helps. -/
theorem not_pathCore [Infinite g.image] {C : WilsonFamily g} (reg : WilsonRegularity C) (even : ∀ p, 2 ∣ (C.period p : ℕ))
    {S : ∀ N p, LocalSectors C N p} {G : ∀ N p, Set (Configuration g (side C N p))} (hG : ∀ N p, MeasurableSet (G N p))
    (cov : CoreCovered C S G) (rare : PowerRare C G) (M : Type) [Fintype M] [DecidableEq M] : ¬ PathCore C S G M := by
  classical
  haveI := C.probability; haveI := C.invariantHaar
  rintro ⟨R, δ, a, K, hδ, ha, box⟩
  set k : ℝ := Fintype.card M + 1 with hk
  have k1 : 1 ≤ k := by rw [hk]; linarith [(Nat.cast_nonneg (Fintype.card M) : (0 : ℝ) ≤ _)]
  have k0 : 0 < k := by linarith
  -- the group has many separated elements
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * k)
  have n0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨r, h, r0, sep⟩ := exists_separated (g := g) n
  obtain ⟨A₀, j, hA₀, large⟩ := large_field (g := g) C.haar
  have hper : Tendsto (fun p => ((C.period p : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp C.periodStrict.tendsto_atTop
  obtain ⟨p, box, cov, rare, hp⟩ := (box.and (cov.and (rare.and ((hper.const_mul_atTop ha).eventually_ge_atTop 2)))).exists
  obtain ⟨A, hA, box⟩ := box (1 / 4) (by norm_num)
  have A0 : 0 < A := by linarith
  set ε := r / A with hε
  have ε0 : 0 < ε := div_pos r0 A0
  set t := (ε / 2) ^ 2 / (2 * ((g.n + 1 : ℕ) : ℝ)) with ht
  have t0 : 0 < t := by positivity
  -- small spacing
  have lim : Tendsto (fun N => A₀ * C.beta N p ^ j * Real.exp (-(C.beta N p * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ j * Real.exp (-t * x)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (j : ℝ) t t0
      simpa [Real.rpow_natCast] using this
    have h2 := (h1.comp (tendsto_beta reg p)).const_mul A₀
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    show A₀ * (C.beta N p ^ j * Real.exp (-t * C.beta N p)) = _
    rw [mul_assoc]; ring_nf
  have off := rare 0
  simp only [pow_zero, one_mul] at off
  obtain ⟨N, ⟨Q, aQ, hQ, Λ, path⟩, cov, hβ, plaq, off⟩ := ((box 1 one_pos).and_eventually (cov.and (((tendsto_beta reg p).eventually_ge_atTop 1).and
    ((lim.eventually_le_const (show 0 < 1 / (16 * k * A) by positivity)).and
      (off.eventually_le_const (show 0 < 1 / (4 * k ^ 2) by positivity)))))).exists
  have Q2 : 2 ≤ (Q : ℕ) := by exact_mod_cast hp.trans aQ
  have l2 : 2 ≤ (side C N p).val := by
    show 2 ≤ ((C.period p * C.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    exact (Q2.trans hQ).trans (Nat.le_mul_of_pos_right _ (C.denominator N).pos)
  have ev : Even (side C N p).val := by
    show Even ((C.period p * C.denominator N : ℕ+) : ℕ)
    rw [PNat.mul_coe]; exact (even_iff_two_dvd.2 (even p)).mul_right _
  obtain ⟨m, occ, om, share⟩ := exists_label Λ (hG N p) cov k1 (by rw [hk]; linarith) off
  obtain ⟨G', c, -, -, -, -, join⟩ := path m occ om
  set B : Set (Configuration g (side C N p)) := {U | t ≤ pterm U (pL _)} with hB
  have eB : B = {U | ∀ q ∈ ({pL _} : Finset (Site (side C N p) × Directions)), t ≤ pterm U q} := by ext; simp [hB]
  have mB : MeasurableSet B := measurable_large t _
  have wB : (wilsonLaw g (side C N p) (C.beta N p) C.haar).real B ≤ 1 / (16 * k * A) := by
    rw [eB]
    refine (large _ hβ _ ev _ t).trans ?_
    rw [card_singleton, pow_one]; exact plaq
  have s0 : (0 : ℝ) < 1 / (4 * k) := by positivity
  have Aε : A * ε = r := by rw [hε]; field_simp
  have key := joins_bound (w := labelWeight (S N p) Λ.lab m occ) (D := linkD) measurable_linkD
    (fun U V W => dG_triangle _ _ _) (fun U V e => by
      have : U (eL _) = V (eL _) := e (eL _) (by
        have z : tile (C.period p) (C.denominator N) Q (eL (side C N p)) timeAxis = 0 := tile_corner _
        show cdist _ 0 ≤ _
        rw [z]; simp [cdist])
      unfold linkD; rw [this, dG_self]) mB (ε := ε) (κ := 1 / 4) ε0.le
    (fun U V nr hU hV => step_short (fun b x hx => tile_ne hQ Q2 b x hx) ε0.le nr (not_le.1 hU) (not_le.1 hV))
    (fun V => by
      rw [Aε]
      refine (label_le (S N p) Λ.lab m occ s0 share (measurable_near V r)).1.trans ?_
      have b := link_ball l2 C.haar (by linarith : 0 ≤ C.beta N p) h sep V
      rw [div_le_iff₀ s0]
      have b' : (wilsonLaw g (side C N p) (C.beta N p) C.haar).real {U | linkD U V ≤ r} ≤ 1 / n := by rw [le_div_iff₀ n0]; linarith
      refine b'.trans ?_
      rw [show (1 : ℝ) / 4 * (1 / (4 * k)) = 1 / (16 * k) by field_simp; norm_num]
      exact one_div_le_one_div_of_le (by positivity) hn.le) join
  have mean := (label_le (S N p) Λ.lab m occ s0 share mB).2
  have h1 : A * (labelWeight (S N p) Λ.lab m occ).meanR (B.indicator fun _ => 1) ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (mean.trans (div_le_div_of_nonneg_right wB s0.le)) A0.le).trans (le_of_eq ?_)
    field_simp; norm_num
  linarith

/-! ## The clauses of `OneCellGap.lean` -/

/-- A group with a double cover by `SU(2)` is infinite. -/
theorem infinite_of_cover (κ : DoubleCover g) : Infinite g.image := by
  haveI : ConnectedSpace Sanity.SU2.image := YangMills.isConnected_SU2
  haveI : ConnectedSpace g.image := κ.surj.connectedSpace κ.continuous
  have m : !![Complex.I, 0; 0, -Complex.I] ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]
  let u : Sanity.SU2.image := ⟨⟨_, m⟩, by constructor <;> simp⟩
  have hu : κ.π u ≠ 1 := fun h => by
    rcases (κ.kernel u).1 h with h | h
    · have := congrArg Complex.re (congrFun (congrFun h 0) 0); simp [u] at this
    · have := congrArg Complex.re (congrFun (congrFun h 0) 0); simp [u] at this
  haveI : Nontrivial g.image := ⟨_, _, hu⟩
  exact PreconnectedSpace.infinite

/-- **`FluxPaths` is false** for every published family and every group with a double cover by `SU(2)`, `SO(3)` among them. -/
theorem not_fluxPaths (κ : DoubleCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) : ¬ FluxPaths C κ := fun paths => by
  haveI := infinite_of_cover κ
  obtain ⟨hδ, hc, H⟩ := (exists_fluxLabels κ).choose_spec.choose_spec
  have even := Ultra.even_period real
  refine not_pathCore real.construction.1 even (fun N p => haveI := borel_configuration (g := g) (side C N p)
      (isOpen_sparseBy (coverDefects κ) (κ.coverAt (coverSmall κ)) _ _ _).measurableSet) ?_
    (powerRare_fluxCoreBy hc real.construction.1 (fun p => even_iff_two_dvd.2 (even p)) _ (κ.roundAt hδ)) _ (pathCore_of_fluxPaths κ paths)
  filter_upwards [C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p hp
  exact (H C p hp).mono fun N h => h.1

/-- The case of `SO(3)`: the two hypotheses of `SO3_massGapStrong_of_paths` exclude each other. So that theorem says nothing. -/
theorem SO3_opens_false
    (published : ∃ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C ∧ PowerInsertions C) :
    ¬ ∀ (B : Strong.Maxwell.Reference SO3.group) (C : WilsonFamily SO3.group), Strong.Realizes B C → FluxPaths C SO3.cover := fun opens => by
  obtain ⟨B, C, hC, -⟩ := published
  exact not_fluxPaths SO3.cover hC.upstream (opens B C hC)

/-- **`CoverPaths` is false** for every published family of an infinite gauge group. -/
theorem not_coverPaths [Infinite g.image] (κ : YangMills.FluxCover g) {C : WilsonFamily g} (real : Upstream.Realizes C) : ¬ CoverPaths κ C := by
  rintro ⟨M, _, _, core⟩
  have even := Ultra.even_period real
  obtain ⟨hδ, hc, hr⟩ := (FluxCover.ruleReached κ).choose_spec.choose_spec
  exact not_pathCore real.construction.1 even (S := AnyUnitAll.fluxSectors C κ) (fun N p => haveI := borel_configuration (g := g) (side C N p)
      (isOpen_sparseBy (AnyUnitAll.defects κ) (FluxCover.coverAt κ (AnyUnitAll.small κ)) _ _ _).measurableSet)
    (coreCovered_of_reached (coreReached_of_rule (hr C)))
    (FluxCover.powerRare κ hc real.construction.1 (fun p => even_iff_two_dvd.2 (even p)) hδ) M core

end YangMills.OneCell.Referee

#print axioms YangMills.OneCell.Referee.not_pathCore
#print axioms YangMills.OneCell.Referee.not_fluxPaths
#print axioms YangMills.OneCell.Referee.not_coverPaths
#print axioms YangMills.OneCell.Referee.SO3_opens_false
