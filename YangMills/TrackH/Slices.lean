import YangMills.TrackH.Twist

/-!
# Track H.2: the twisted partition function as a twisted trace of the transfer kernel

`twistV h m` multiplies the spatial link `(y, k)` by `(-1)^{m k}` when `y k = 0`. It is the action of
the centre symmetry on a time slice, up to a gauge transformation.

* `kernel_twistV`: the transfer kernel is invariant under the simultaneous twist of both slices.
* `twPartition_eq_trace`: `Z_twist(m) = ∫ K⁽ⁿ⁾(a, twistV m a) da` on `RTorus (n+1) S`.

`tfac`, `twist` and the invariance of the kernel follow `Pure3Center.lean` of
JoseClaudioSJr/yang-mills-mass-gap-lean (MIT, José Cláudio da Silva Junior). The link between the
twisted lattice partition function and the twisted trace is not in that file.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

namespace YangMills.TrackH

variable {d : ℕ} {G : UGroup d} {h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier}

/-! ## The centre action on a slice -/

section Slice

variable {S : Fin 3 → ℕ}

/-- Exponent of the twist on the spatial link `(y, k)`. -/
def tw (m : K3) (e : SLink S) : ZMod 2 := if e.1 e.2 = 0 then m e.2 else 0

theorem tw_add (m m' : K3) (e : SLink S) : tw (m + m') e = tw m e + tw m' e := by
  unfold tw; split_ifs <;> simp

@[simp] theorem tw_zero (e : SLink S) : tw 0 e = 0 := by simp [tw]

/-- Centre twist of a slice configuration. -/
def twistV (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (m : K3) (V : SConfigG G S) :
    SConfigG G S := fun e => zc h (tw m e) * V e

theorem twistV_twistV (m m' : K3) (V : SConfigG G S) :
    twistV h m (twistV h m' V) = twistV h (m + m') V := by
  funext e; simp only [twistV, tw_add, zc_add, mul_assoc]

@[simp] theorem twistV_zero (V : SConfigG G S) : twistV h 0 V = V := by
  funext e; simp [twistV]

theorem continuous_twistV (m : K3) : Continuous (twistV h m : SConfigG G S → SConfigG G S) :=
  continuous_pi fun e => continuous_const.mul (continuous_apply e)

theorem tw_sshift (m : K3) (y : SSite S) {a b : Fin 3} (hab : a ≠ b) :
    tw m (sshift y b, a) = tw m (y, a) := by
  simp [tw, sshift, hab]

theorem sHol_twistV (m : K3) (V : SConfigG G S) (q : SPlaq S) :
    sHol (twistV h m V) q = sHol V q := by
  have hab : q.2.1.1 ≠ q.2.1.2 := ne_of_lt q.2.2
  have hc := fun a => zc_central (h := h) (G := G) a
  simp only [sHol, twistV]
  rw [tw_sshift m q.1 hab, tw_sshift m q.1 (Ne.symm hab),
    hol_central4 (hc _) (hc _) (hc _), zc_inv, zc_inv, ← zc_add, ← zc_add, ← zc_add]
  have h2 : ∀ a b : ZMod 2, a + b + a + b = 0 := by decide
  rw [h2, zc_zero, one_mul]

variable [∀ k, NeZero (S k)]

theorem sAction_twistV (m : K3) (V : SConfigG G S) :
    sActionG G (twistV h m V) = sActionG G V := by
  unfold sActionG
  simp only [sHol_twistV]

omit [∀ k, NeZero (S k)] in
/-- A twist of the later slice multiplies the temporal plaquette by the sign. -/
theorem tTerm_twist_right (m : K3) (V V' : SConfigG G S) (W : TConfigG G S) (e : SLink S) :
    tTerm V (twistV h m V') W e =
      1 - sgn (tw m e) * reTrG G (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) / (d : ℝ) := by
  unfold tTerm twistV
  have : W e.1 * (zc h (tw m e) * V' e) * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹ =
      zc h (tw m e) * (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) := by
    rw [← mul_assoc (W e.1), ← zc_central]; group
  rw [this]
  unfold reTrG
  rw [re_trace_zc]

omit [∀ k, NeZero (S k)] in
theorem tTerm_twist_both (m : K3) (V V' : SConfigG G S) (W : TConfigG G S) (e : SLink S) :
    tTerm (twistV h m V) (twistV h m V') W e = tTerm V V' W e := by
  unfold tTerm twistV
  have hc := fun a => zc_central (h := h) (G := G) a
  have : W e.1 * (zc h (tw m e) * V' e) * (W (sshift e.1 e.2))⁻¹ * (zc h (tw m e) * V e)⁻¹ =
      W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc (W e.1), ← zc_central]
    calc zc h (tw m e) * W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * ((V e)⁻¹ * (zc h (tw m e))⁻¹)
        = zc h (tw m e) * (W e.1 * V' e * (W (sshift e.1 e.2))⁻¹ * (V e)⁻¹) *
          (zc h (tw m e))⁻¹ := by group
      _ = _ := by rw [zc_central]; group
  rw [this]

/-- **`K(τ V, τ V') = K(V, V')`.** -/
theorem kernel_twistV (β : ℝ) (m : K3) (V V' : SConfigG G S) :
    kernel β (twistV h m V) (twistV h m V') = kernel β V V' := by
  unfold kernel tAction
  simp only [sAction_twistV, tTerm_twist_both]

theorem measurePreserving_twistV (m : K3) :
    MeasurePreserving (twistV h m : SConfigG G S → SConfigG G S) (sHaarG G) (sHaarG G) := by
  refine ⟨(continuous_twistV m).measurable, ?_⟩
  have hf : ∀ e : SLink S, AEMeasurable (fun u : G.carrier => zc h (tw m e) * u * 1) (haarG G) :=
    fun e => ((continuous_const.mul continuous_id).mul continuous_const).measurable.aemeasurable
  have hact : (twistV h m : SConfigG G S → SConfigG G S) =
      fun V e => (fun u : G.carrier => zc h (tw m e) * u * 1) (V e) := by
    funext V e; simp [twistV]
  unfold sHaarG
  rw [hact, Measure.pi_map_pi hf]
  congr 1
  funext e
  exact haarSU2_map_mul_mul _ _

end Slice

/-! ## Transport between `RTorus` and `QTorus` -/

section Iso

variable {X Y : Type} [Lattice4D X] [Lattice4D Y]

/-- The plaquette bijection of a shift-preserving bijection of sites. -/
def plaqMap (φ : X ≃ Y) : Plaquette X ≃ Plaquette Y where
  toFun p := ⟨φ p.site, p.dir1, p.dir2, p.h_lt⟩
  invFun p := ⟨φ.symm p.site, p.dir1, p.dir2, p.h_lt⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

variable [Fintype X] [Fintype Y]

theorem twPartition_iso (φ : X ≃ Y)
    (hφ : ∀ x μ, φ (Lattice4D.shift x μ) = Lattice4D.shift (φ x) μ) (β : ℝ)
    (s : Plaquette Y → ZMod 2) :
    twPartition G β (fun p => s (plaqMap φ p)) = twPartition G β s := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Link Y => haarG G)
    (LSymm.linkMap φ (Equiv.refl _))
  have hi := hmp.integral_comp' (g := fun V : GaugeConfig G Y => twBoltz β s V)
  unfold twPartition haarConfigG
  refine Eq.trans ?_ hi
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  obtain ⟨V, hV⟩ : ∃ V, V = MeasurableEquiv.piCongrLeft (fun _ : Link Y => G.carrier)
    (LSymm.linkMap φ (Equiv.refl _)) U := ⟨_, rfl⟩
  have hU : ∀ ℓ, U ℓ = V ⟨φ ℓ.site, ℓ.dir⟩ := fun ℓ => by
    rw [hV]
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => G.carrier)
      (LSymm.linkMap φ (Equiv.refl _)) U ℓ).symm
  show twBoltz β _ U = twBoltz β s (MeasurableEquiv.piCongrLeft (fun _ : Link Y => G.carrier)
    (LSymm.linkMap φ (Equiv.refl _)) U)
  rw [← hV]
  unfold twBoltz
  rw [← (plaqMap φ).sum_comp]
  congr 3
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [twTerm, plaquetteHolonomy, hU, hφ, plaqMap, Equiv.coe_fn_mk]

end Iso

/-! ## Slicing the twisted action -/

section Cyclic

variable {n : ℕ} [NeZero n] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- Twist field on `RTorus n S` with slice twist `M t` between the times `t` and `t + 1`. -/
def IsSliced (s : Plaquette (RTorus n S) → ZMod 2) (M : ZMod n → K3) : Prop :=
  (∀ t y (k l : Fin 3) (hkl : k < l),
    s ⟨site t y, k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ = 0) ∧
  ∀ t y (k : Fin 3), s ⟨site t y, 0, k.succ, Fin.succ_pos k⟩ = tw (M t) (y, k)

theorem twSum_slices {s : Plaquette (RTorus n S) → ZMod 2} {M : ZMod n → K3}
    (hs : IsSliced s M) (U : GaugeConfig G (RTorus n S)) :
    ∑ p, twTerm s U p = ∑ t, (sActionG G (sliceV U t) +
      tAction (sliceV U t) (twistV h (M t) (sliceV U (t + 1))) (sliceW U t)) := by
  rw [← (plaqSplit (n := n) (S := S)).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sActionG tAction
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨y, ⟨⟨k, l⟩, hkl⟩⟩ := q
    show twTerm s U ⟨site t y, k.succ, l.succ, Fin.succ_lt_succ_iff.mpr hkl⟩ = _
    unfold twTerm reTrG
    rw [hol_site_spatial U t y hkl, hs.1 t y k l hkl, sgn_zero, one_mul]
  · refine Finset.sum_congr rfl fun e _ => ?_
    obtain ⟨y, k⟩ := e
    show twTerm s U ⟨site t y, 0, k.succ, Fin.succ_pos k⟩ = _
    rw [tTerm_twist_right]
    unfold twTerm reTrG
    rw [hol_site_temporal U t y k, hs.2]

/-- The twisted weight in slice variables. -/
def twWeight (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) (β : ℝ) (M : ZMod n → K3)
    (z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S)) : ℝ :=
  Real.exp (-(β * ∑ t, (sActionG G (z.1 t) +
    tAction (z.1 t) (twistV h (M t) (z.1 (t + 1))) (z.2 t))))

omit [NeZero n] in
theorem continuous_twTerm_slice (m : K3) (t : ZMod n) :
    Continuous fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) =>
      sActionG G (z.1 t) + tAction (z.1 t) (twistV h m (z.1 (t + 1))) (z.2 t) := by
  have hV : ∀ t, Continuous fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => z.1 t :=
    fun t => (continuous_apply t).comp continuous_fst
  have hW : Continuous fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) => z.2 t :=
    (continuous_apply t).comp continuous_snd
  have hV' : Continuous fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) =>
      twistV h m (z.1 (t + 1)) := (continuous_twistV m).comp (hV (t + 1))
  have hS : Continuous fun z : (ZMod n → SConfigG G S) × (ZMod n → TConfigG G S) =>
      sActionG G (z.1 t) := continuous_sAction.comp (hV t)
  have hT := continuous_tAction_full.comp (((hV t).prodMk hV').prodMk hW)
  exact hS.add hT

theorem continuous_twWeight (β : ℝ) (M : ZMod n → K3) :
    Continuous (twWeight (S := S) h β M) := by
  have hsum := continuous_finsetSum Finset.univ
    fun t _ => continuous_twTerm_slice (S := S) (h := h) (M t) t
  have := Real.continuous_exp.comp (continuous_const.mul hsum).neg (f := fun z => -(β * _))
  exact this

theorem prod_kernel_twisted (β : ℝ) (M : ZMod n → K3) (V : ZMod n → SConfigG G S) :
    ∏ t, kernel β (V t) (twistV h (M t) (V (t + 1))) =
      (∏ t, Real.exp (-β * sActionG G (V t))) *
        ∏ t, ∫ W, Real.exp (-β * tAction (V t) (twistV h (M t) (V (t + 1))) W)
          ∂(tHaarG G (S := S)) := by
  unfold kernel
  simp only [sAction_twistV]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hshift : ∏ t : ZMod n, Real.exp (-(β / 2) * sActionG G (V (t + 1))) =
      ∏ t, Real.exp (-(β / 2) * sActionG G (V t)) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun t => rfl
  rw [hshift, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

theorem integral_twWeight (β : ℝ) (M : ZMod n → K3) (V : ZMod n → SConfigG G S) :
    ∫ W, twWeight h β M (V, W) ∂(Measure.pi fun _ : ZMod n => tHaarG G (S := S)) =
      ∏ t, kernel β (V t) (twistV h (M t) (V (t + 1))) := by
  have hsplit : ∀ W : ZMod n → TConfigG G S, twWeight h β M (V, W) =
      (∏ t, Real.exp (-β * sActionG G (V t))) *
        ∏ t, Real.exp (-β * tAction (V t) (twistV h (M t) (V (t + 1))) (W t)) := by
    intro W
    unfold twWeight
    rw [← Finset.prod_mul_distrib]
    simp_rw [← Real.exp_add]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_const_mul,
    integral_fintype_prod_eq_prod
      (fun t w => Real.exp (-β * tAction (V t) (twistV h (M t) (V (t + 1))) w)),
    prod_kernel_twisted]

/-- The twisted partition function as a cyclic product of twisted transfer kernels. -/
theorem twPartition_eq_cyclic (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) {s : Plaquette (RTorus n S) → ZMod 2} {M : ZMod n → K3} (hs : IsSliced s M) :
    twPartition G β s = ∫ V, ∏ t : ZMod n, kernel β (V t) (twistV h (M t) (V (t + 1)))
      ∂(Measure.pi fun _ : ZMod n => sHaarG G (S := S)) := by
  have hgc := continuous_twWeight (S := S) (h := h) β M
  have hint : Integrable (twWeight (S := S) h β M)
      ((Measure.pi fun _ : ZMod n => sHaarG G (S := S)).prod
        (Measure.pi fun _ : ZMod n => tHaarG G (S := S))) := by
    refine Integrable.of_bound hgc.measurable.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => ?_)
    unfold twWeight
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (Finset.sum_nonneg fun t _ =>
      add_nonneg (sAction_nonneg _) (tAction_nonneg _ _ _))))
  have hi := integral_map (μ := haarConfigG G (Site := RTorus n S)) measurable_slices.aemeasurable
    hgc.measurable.aestronglyMeasurable
  rw [haarConfig_map_slices] at hi
  calc twPartition G β s
      = ∫ U, twWeight h β M (slicesG G U) ∂(haarConfigG G (Site := RTorus n S)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => by
          simp only [twBoltz, twWeight, slicesG, twSum_slices (h := h) hs])
    _ = _ := hi.symm
    _ = _ := integral_prod _ hint
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (integral_twWeight β M))

end Cyclic

/-! ## The twist between the last slice and the first -/

variable {n : ℕ} {S : Fin 3 → ℕ} [∀ k, NeZero (S k)]

/-- An open twisted cycle: only the step from the last slice to the first is twisted. -/
theorem integral_twisted_cycle {β : ℝ} (hβ : 0 ≤ β) (m : K3) (M : Fin (n + 1) → K3)
    (hM : ∀ i : Fin n, M i.castSucc = 0) (hMl : M (Fin.last n) = m) :
    ∫ V, ∏ t : Fin (n + 1), kernel β (V t) (twistV h (M t) (V (t + 1)))
      ∂(Measure.pi fun _ : Fin (n + 1) => sHaarG G (S := S)) =
      ∫ a, kpowG G β n (a, twistV h m a) ∂(sHaarG G (S := S)) := by
  have hpt : ∀ V : Fin (n + 1) → SConfigG G S,
      ∏ t : Fin (n + 1), kernel β (V t) (twistV h (M t) (V (t + 1))) =
        chain β n (fun _ _ => 1) (V 0) (Fin.tail V) (twistV h m (V 0)) := by
    intro V
    have hc := chain_open_eq β n (fun _ _ => (1 : ℝ)) V (twistV h m (V 0))
    have ht : Fin.tail (fun _ _ => (1 : ℝ) : Fin (n + 1) → SConfigG G S → ℝ) =
      fun _ _ => 1 := rfl
    rw [ht] at hc
    simp only [one_mul] at hc
    have e1 : ∀ i : Fin n, kernel β (V i.castSucc)
        (twistV h (M i.castSucc) (V (i.castSucc + 1))) = kernel β (V i.castSucc) (V i.succ) :=
      fun i => by rw [hM, twistV_zero, Fin.coeSucc_eq_succ]
    rw [Fin.prod_univ_castSucc, Finset.prod_congr rfl fun i _ => e1 i, hMl, Fin.last_add_one]
    exact hc
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_fin_cons]
  simp only [Fin.cons_zero, Fin.tail_cons]
  have hp : Measurable fun p : SConfigG G S × (Fin n → SConfigG G S) =>
      (p.1, p.2, twistV h m p.1) := measurable_fst.prodMk (measurable_snd.prodMk
        ((continuous_twistV m).measurable.comp measurable_fst))
  have hm : Measurable fun p : SConfigG G S × (Fin n → SConfigG G S) =>
      chain β n (fun _ _ => 1) p.1 p.2 (twistV h m p.1) := by
    have := (measurable_chain (G := G) (S := S) β n (fun _ _ => 1) fun _ => measurable_const).comp hp
    exact this
  have hint : Integrable (fun p : SConfigG G S × (Fin n → SConfigG G S) =>
      chain β n (fun _ _ => 1) p.1 p.2 (twistV h m p.1))
      ((sHaarG G (S := S)).prod (Measure.pi fun _ : Fin n => sHaarG G (S := S))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (1 ^ n)
      (Filter.Eventually.of_forall fun p => ?_)
    exact abs_chain_le hβ zero_le_one n _ (fun _ _ => by simp) _ _ _
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show ∫ w, chain β n (fun _ _ => 1) a w (twistV h m a)
    ∂(Measure.pi fun _ : Fin n => sHaarG G (S := S)) = _
  rw [integral_chain hβ zero_le_one n _ (fun _ => measurable_const) (fun _ _ => by simp), wk_one]

theorem neg_one_eq_last (n : ℕ) : (-1 : ZMod (n + 1)) = Fin.last n :=
  (eq_neg_of_add_eq_zero_left (Fin.last_add_one n)).symm

/-- `Z_twist(m) = ∫ K⁽ⁿ⁾(a, τ_m a) da`. -/
theorem twPartition_eq_trace (h : (-1 : Matrix (Fin d) (Fin d) ℂ) ∈ G.carrier) {β : ℝ}
    (hβ : 0 ≤ β) (m : K3) {s : Plaquette (RTorus (n + 1) S) → ZMod 2}
    (hs : IsSliced s fun t => if t = -1 then m else 0) :
    twPartition G β s = ∫ a, kpowG G β n (a, twistV h m a) ∂(sHaarG G (S := S)) := by
  rw [twPartition_eq_cyclic h hβ hs]
  exact integral_twisted_cycle hβ m (fun t => if t = (-1 : ZMod (n + 1)) then m else 0)
    (fun i => if_neg (by rw [neg_one_eq_last]; exact (Fin.castSucc_lt_last i).ne))
    (if_pos (neg_one_eq_last n).symm)

end YangMills.TrackH
