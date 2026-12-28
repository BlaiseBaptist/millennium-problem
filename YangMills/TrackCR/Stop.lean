import YangMills.TrackCR.Compact

/-!
# Track CR, part 2: the stopping step and the weights found there

`stop b κ β` is the first `n ≥ 1` at which `f_n = decW su2 b β n` has width at most `κ`.

* `stop_le`: `stop b κ β ≤ (β + h0 b · log (β/κ)) / c0 b + 2`. Only this upper bound is needed in part 3.
* `limits b κ`: the limit points of the weights `f_(stop b κ β)` as `β → ∞`. It is compact and not empty, and
  contained in `Wts κ`.
* `LimitGap b δ L₀ κ` (**open** except for tiny `κ`): each limit weight passes strictly on some box `b ^ j L₀`.
  `limitGap_iff`: this is EQUIVALENT to a bound at the stopping step that is uniform in `β`.
* `PointGap b δ L₀ κ`: the same for every weight in `Wts κ`. Stronger; `docs/tracks/CR.md` explains why it should be
  false for large `κ`. `pointGap_small`: it is true if `V κ π² < δ`, `V` the plaquette count of the box.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

noncomputable section

namespace YangMills.TrackCR

open YangMills.TrackF YangMills.TrackBE YangMills.TrackSF

/-- The first step `n ≥ 1` at which the decimated weight has width at most `κ`. -/
def stop (b : ℕ) (κ β : ℝ) : ℕ :=
  sInf {n | 1 ≤ n ∧ Curv torusSU2 (decW UGroup.su2 b β n) κ}

theorem curv_orb {b : ℕ} (hb : 2 ≤ b) {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Curv torusSU2 (decW UGroup.su2 b β n) (orb b β n) :=
  flow_sharp (continuous_wilsonW _ β) (wilsonW_pos _ β) (isClass_wilson β) hβ
    (curv_wilson_su2 hβ.le) hb le_rfl n

theorem stop_nonempty {b : ℕ} (hb : 2 ≤ b) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) {n : ℕ} (h1 : 1 ≤ n)
    (hn : (β + h0 b * Real.log (β / κ)) / c0 b ≤ n) :
    n ∈ {n | 1 ≤ n ∧ Curv torusSU2 (decW UGroup.su2 b β n) κ} :=
  ⟨h1, (curv_orb hb hβ n).mono (orb_le hb hβ hκ hn)⟩

theorem stop_mem {b : ℕ} (hb : 2 ≤ b) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) :
    1 ≤ stop b κ β ∧ Curv torusSU2 (decW UGroup.su2 b β (stop b κ β)) κ :=
  Nat.sInf_mem ⟨_, stop_nonempty hb hκ hβ (le_max_left 1 _)
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))⟩

/-- Before the stopping step the width is above `κ`. -/
theorem width_before_stop {b : ℕ} {κ β : ℝ} {n : ℕ} (h1 : 1 ≤ n) (hn : n < stop b κ β) :
    ¬ Curv torusSU2 (decW UGroup.su2 b β n) κ := fun h => Nat.notMem_of_lt_sInf hn ⟨h1, h⟩

/-- **The upper bound on the stopping step.** -/
theorem stop_le {b : ℕ} (hb : 2 ≤ b) {κ β : ℝ} (hκ : 0 < κ) (hβ : κ ≤ β) :
    (stop b κ β : ℝ) ≤ (β + h0 b * Real.log (β / κ)) / c0 b + 2 := by
  have hβ0 := hκ.trans_le hβ
  have hc := c0_pos hb
  have hl : 0 ≤ Real.log (β / κ) := Real.log_nonneg ((one_le_div hκ).2 hβ)
  set X := (β + h0 b * Real.log (β / κ)) / c0 b with hX
  have hX0 : 0 ≤ X := by have := h0_pos b; positivity
  have h1 : stop b κ β ≤ ⌈X⌉₊ + 1 := Nat.sInf_le (stop_nonempty hb hκ hβ0 (by omega)
    ((Nat.le_ceil X).trans (by push_cast; linarith)))
  have h2 : (stop b κ β : ℝ) ≤ ⌈X⌉₊ + 1 := by exact_mod_cast h1
  linarith [Nat.ceil_lt_add_one hX0]

/-- Stopping at a larger width stops earlier. -/
theorem stop_anti {b : ℕ} (hb : 2 ≤ b) {κ κ' β : ℝ} (hκ : 0 < κ) (h : κ ≤ κ') (hβ : 0 < β) :
    stop b κ' β ≤ stop b κ β :=
  have hm := stop_mem hb hκ hβ
  Nat.sInf_le ⟨hm.1, hm.2.mono h⟩

/-- The number of steps is at most `a β + M` for any `a` above `1 / c0 b`. -/
theorem stop_le_linear {b : ℕ} (hb : 2 ≤ b) {κ a : ℝ} (hκ : 0 < κ) (ha : 1 / c0 b < a) :
    ∀ᶠ β in atTop, (stop b κ β : ℝ) ≤ a * β := by
  have hc := c0_pos hb
  have hh := h0_pos b
  have hg : 0 < a * c0 b - 1 := by rw [div_lt_iff₀ hc] at ha; linarith
  have hlog := Real.isLittleO_log_id_atTop.bound (show 0 < (a * c0 b - 1) / (2 * h0 b) by positivity)
  filter_upwards [hlog, eventually_ge_atTop 1, eventually_ge_atTop κ,
    eventually_ge_atTop (2 * (h0 b * |Real.log κ| + 2 * c0 b) / (a * c0 b - 1))] with β h1 h2 h3 h4
  have hβ : 0 < β := by linarith
  simp only [id, Real.norm_eq_abs, abs_of_pos hβ, abs_of_nonneg (Real.log_nonneg h2)] at h1
  have h5 : h0 b * Real.log β ≤ (a * c0 b - 1) / 2 * β := by
    calc h0 b * Real.log β ≤ h0 b * ((a * c0 b - 1) / (2 * h0 b) * β) := by gcongr
      _ = _ := by field_simp
  rw [div_le_iff₀ hg] at h4
  refine (stop_le hb hκ h3).trans ?_
  rw [← sub_nonneg]
  have h6 : (β + h0 b * Real.log (β / κ)) / c0 b + 2 =
      (β + h0 b * Real.log (β / κ) + 2 * c0 b) / c0 b := by field_simp
  rw [h6, sub_nonneg, div_le_iff₀ hc, Real.log_div hβ.ne' hκ.ne']
  have h7 : -(h0 b * Real.log κ) ≤ h0 b * |Real.log κ| := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log κ)) hh.le
    linarith
  nlinarith

/-! ## The weights at the stopping step -/

/-- The logarithm of the weight at the stopping step. -/
def lw (b : ℕ) (κ β : ℝ) : C(S2, ℝ) :=
  ⟨fun x => Real.log (decW UGroup.su2 b β (stop b κ β) x),
    (decW_cont_pos UGroup.su2 b β _).1.log fun x => ((decW_cont_pos UGroup.su2 b β _).2 x).ne'⟩

theorem wt_lw (b : ℕ) (κ β : ℝ) : wt (lw b κ β) = decW UGroup.su2 b β (stop b κ β) :=
  funext fun x => Real.exp_log ((decW_cont_pos UGroup.su2 b β _).2 x)

theorem lw_mem {b : ℕ} (hb : 2 ≤ b) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 < β) : lw b κ β ∈ Wts κ := by
  obtain ⟨h1, h2⟩ := stop_mem hb hκ hβ
  have hc := decW_cont_pos UGroup.su2 b β (stop b κ β)
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · refine abs_log_le_of_osc hS hc.1 hc.2 ?_ (h2.osc hκ.le hc.1 hc.2) x
    obtain ⟨m, hm⟩ : ∃ m, stop b κ β = m + 1 := ⟨stop b κ β - 1, by omega⟩
    have h := decW_cont_pos UGroup.su2 b β m
    rw [hm]
    exact integral_mkStep hS h.1 h.2 (by omega) _
  · rw [wt_lw]; exact isClass_mkFlow (isClass_wilson β) b 4 _
  · rw [wt_lw]; exact h2
  · rw [wt_lw]; exact (Nn.wilson hβ.le).mkFlow (wilsonW_pos _ β) b 4 _

/-- The limit points, as `β → ∞`, of the weights at the stopping step. No `β` is left in them. -/
def limits (b : ℕ) (κ : ℝ) : Set C(S2, ℝ) := {h | MapClusterPt h atTop (lw b κ)}

theorem lw_eventually {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) :
    map (lw b κ) atTop ≤ 𝓟 (Wts κ) := by
  rw [le_principal_iff, mem_map]
  filter_upwards [eventually_gt_atTop 0] with β hβ using lw_mem hb hκ hβ

theorem limits_subset {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : limits b κ ⊆ Wts κ := fun _ hh =>
  (isClosed_wts κ).closure_subset (mem_closure_iff_clusterPt.2 (ClusterPt.mono hh (lw_eventually hb hκ)))

theorem limits_nonempty {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : (limits b κ).Nonempty :=
  have ⟨h, _, hh⟩ := (isCompact_wts hκ.le).exists_mapClusterPt (lw_eventually hb hκ)
  ⟨h, hh⟩

theorem isCompact_limits {b : ℕ} (hb : 2 ≤ b) {κ : ℝ} (hκ : 0 < κ) : IsCompact (limits b κ) :=
  (isCompact_wts hκ.le).of_isClosed_subset isClosed_setOf_clusterPt (limits_subset hb hκ)

/-! ## The pointwise gap -/

/-- **UNPROVED INPUT, with no uniformity.** Each limit weight passes on some box `b ^ j * L₀`; `j` may depend on
the weight in any way. -/
def LimitGap (b : ℕ) (δ : ℝ) (L₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ h ∈ limits b κ, ∃ j : ℕ, defectW UGroup.su2 (wt h) (b ^ j * L₀) < δ

/-- **UNPROVED INPUT.** The same for every weight in `Wts κ`. -/
def PointGap (b : ℕ) (δ : ℝ) (L₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ h ∈ Wts κ, ∃ j : ℕ, defectW UGroup.su2 (wt h) (b ^ j * L₀) < δ

theorem limitGap_of_pointGap {b L₀ : ℕ} (hb : 2 ≤ b) {δ κ : ℝ} (hκ : 0 < κ)
    (h : PointGap b δ L₀ κ) : LimitGap b δ L₀ κ := fun g hg => h g (limits_subset hb hκ hg)

/-- A uniform bound at the stopping step: some box among finitely many passes, with a fixed margin. -/
def UniformStop (b : ℕ) (δ : ℝ) (L₀ : ℕ) (κ : ℝ) : Prop :=
  ∃ (J : ℕ) (δ' : ℝ), δ' < δ ∧ ∀ᶠ β in atTop, ∃ j ≤ J,
    defectW UGroup.su2 (decW UGroup.su2 b β (stop b κ β)) (b ^ j * L₀) ≤ δ'

/-- **Compactness removes the uniformity, and loses nothing.** -/
theorem limitGap_iff {b L₀ : ℕ} (hb : 2 ≤ b) {δ κ : ℝ} (hκ : 0 < κ) :
    LimitGap b δ L₀ κ ↔ UniformStop b δ L₀ κ := by
  constructor
  · intro H
    let U : ℕ → Set C(S2, ℝ) := fun i =>
      ⋃ j ∈ Finset.range (i + 1), {h | defectW UGroup.su2 (wt h) (b ^ j * L₀) < δ - 1 / ((i : ℝ) + 1)}
    have hU : ∀ i, IsOpen (U i) := fun i =>
      isOpen_biUnion fun j _ => isOpen_lt (continuous_box _) continuous_const
    have hmono : Monotone U := by
      intro i i' hii h hh
      simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop] at hh ⊢
      obtain ⟨j, hj, hd⟩ := hh
      refine ⟨j, by omega, hd.trans_le ?_⟩
      have : (i : ℝ) ≤ i' := by exact_mod_cast hii
      have := one_div_le_one_div_of_le (show (0 : ℝ) < i + 1 by positivity)
        (show (i : ℝ) + 1 ≤ i' + 1 by linarith)
      linarith
    have hcov : limits b κ ⊆ ⋃ i, U i := by
      intro h hh
      obtain ⟨j, hj⟩ := H h hh
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hj)
      refine Set.mem_iUnion.2 ⟨max n j, ?_⟩
      simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, exists_prop]
      refine ⟨j, by omega, ?_⟩
      have h1 : (n : ℝ) ≤ (max n j : ℕ) := by exact_mod_cast le_max_left n j
      have := one_div_le_one_div_of_le (show (0 : ℝ) < n + 1 by positivity)
        (show (n : ℝ) + 1 ≤ (max n j : ℕ) + 1 by linarith)
      linarith
    obtain ⟨i, hi⟩ := (isCompact_limits hb hκ).elim_directed_cover U hU hcov hmono.directed_le
    refine ⟨i, δ - 1 / ((i : ℝ) + 1), sub_lt_self _ (by positivity), ?_⟩
    have h1 := (isCompact_wts hκ.le).adherence_nhdset (lw_eventually hb hκ) (hU i)
      fun h _ hh => hi hh
    filter_upwards [mem_map.1 h1] with β hβ
    simp only [U, Set.mem_preimage, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq,
      exists_prop, wt_lw] at hβ
    obtain ⟨j, hj, hd⟩ := hβ
    exact ⟨j, by omega, hd.le⟩
  · rintro ⟨J, δ', hδ, hev⟩ h hh
    by_contra! hcon
    have ho : IsOpen (⋂ j ∈ Finset.range (J + 1),
        {g : C(S2, ℝ) | δ' < defectW UGroup.su2 (wt g) (b ^ j * L₀)}) :=
      isOpen_biInter_finset fun j _ => isOpen_lt continuous_const (continuous_box _)
    have hm := ho.mem_nhds (Set.mem_iInter₂.2 fun j _ => hδ.trans_le (hcon j) : h ∈ _)
    obtain ⟨β, h1, j, hj, h2⟩ := ((MapClusterPt.frequently hh hm).and_eventually hev).exists
    have h3 := Set.mem_iInter₂.1 h1 j (Finset.mem_range.2 (by omega))
    rw [Set.mem_setOf_eq, wt_lw] at h3
    exact absurd h2 (not_le.2 h3)

/-- **What is proved of the pointwise gap: tiny widths only.** -/
theorem pointGap_small {b L₀ : ℕ} {δ κ : ℝ} (hκ : 0 ≤ κ)
    (h : (2 * nP ![L₀, 2 * L₀, 2 * L₀, 2 * L₀] + nP ![2 * L₀, 2 * L₀, 2 * L₀, 2 * L₀]) *
      (κ * Real.pi ^ 2) < δ) : PointGap b δ L₀ κ := fun g hg => ⟨0, by
  rw [pow_zero, one_mul]
  refine (TrackSF.defectW_le (continuous_wt g) (wt_pos g) (by positivity) (fun x => ?_) L₀).trans_lt h
  simpa [wt] using hg.1 x⟩

/-- A larger width asks for more. -/
theorem PointGap.anti {b L₀ : ℕ} {δ κ κ' : ℝ} (h : PointGap b δ L₀ κ') (hk : κ ≤ κ') :
    PointGap b δ L₀ κ := fun g hg => h g ⟨fun x => (hg.1 x).trans (by gcongr), hg.2.1,
  hg.2.2.1.mono hk, hg.2.2.2⟩

end YangMills.TrackCR

#print axioms YangMills.TrackCR.stop_le_linear
#print axioms YangMills.TrackCR.limits_nonempty
#print axioms YangMills.TrackCR.limitGap_iff
#print axioms YangMills.TrackCR.pointGap_small
