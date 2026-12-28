import YangMills.TrackBH.Compact
import YangMills.TrackA.Purity
import YangMills.TrackB.Upgrade
import YangMills.TrackBF.Seed

/-!
# Track BH, part 4: weaker replacements for NFP

`NFP → NFPSome` (some step among `J`), `NFPAvg → NFPSome`, `NFPSome → Descent`, and
`∃ Descent ↔ no trapped trajectory`. Separately, NFP is equivalent to "no fixed point" plus the
sign of one step at the single value `U`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology YangMillsMassGap YangMillsMassGap.G5A

namespace YangMills.TrackBH

variable {d : ℕ}

/-! ## Several steps, and averages -/

/-- **NFP over at most `J` doublings.** -/
def NFPSome (G : UGroup d) (U η : ℝ) (J L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → 0.058 ≤ defect G β L → defect G β L ≤ U →
    ∃ j ≤ J, defect G β (2 ^ j * L) ≤ defect G β L - η

/-- **NFP on average over `J` doublings.** -/
def NFPAvg (G : UGroup d) (U η : ℝ) (J L₀ : ℕ) (b : ℝ) : Prop :=
  ∀ β, b ≤ β → 0 ≤ β → ∀ L, L₀ ≤ L → 0.058 ≤ defect G β L → defect G β L ≤ U →
    ∑ j ∈ Finset.range J, defect G β (2 ^ (j + 1) * L) ≤ J * (defect G β L - η)

theorem nfpSome_of_nfp {G : UGroup d} {U η b : ℝ} {L₀ : ℕ} (h : NFP G U η L₀ b) :
    NFPSome G U η 1 L₀ b := fun β hb hβ L hL h1 h2 =>
  ⟨1, le_rfl, by rw [pow_one]; exact (nfp_iff_forall G U η L₀ b).1 h L hL β hb hβ h1 h2⟩

theorem nfpSome_of_avg {G : UGroup d} {U η b : ℝ} {J L₀ : ℕ} (hJ : 0 < J)
    (h : NFPAvg G U η J L₀ b) : NFPSome G U η J L₀ b := by
  intro β hb hβ L hL h1 h2
  have h3 := h β hb hβ L hL h1 h2
  rw [← nsmul_eq_mul, ← Finset.card_range J, ← Finset.sum_const, Finset.card_range] at h3
  obtain ⟨j, hj, hd⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hJ.ne') h3
  exact ⟨j + 1, Finset.mem_range.1 hj, hd⟩

/-- Several-step NFP gives descent, with `M = J · steps U η`. -/
theorem descent_of_some {G : UGroup d} {U η b : ℝ} {J L₀ : ℕ} (hη : 0 < η)
    (h : NFPSome G U η J L₀ b) : Descent G U (J * steps U η) L₀ b := by
  have key : ∀ β, b ≤ β → 0 ≤ β → ∀ (k : ℕ) (u : ℝ) (L : ℕ), L₀ ≤ L → u ≤ U →
      defect G β L ≤ u → u - k * η ≤ 0.058 → ∃ j ≤ J * k, defect G β (2 ^ j * L) ≤ 0.058 := by
    intro β hb hβ k
    induction k with
    | zero => intro u L _ _ hd hk; exact ⟨0, le_rfl, by simp at hk ⊢; linarith⟩
    | succ k ih =>
      intro u L hL hu hd hk
      rcases le_total (defect G β L) 0.058 with h1 | h1
      · exact ⟨0, by omega, by simpa using h1⟩
      · obtain ⟨i, hi, h2⟩ := h β hb hβ L hL h1 (hd.trans hu)
        push_cast at hk
        obtain ⟨j, hj, hs⟩ := ih (u - η) (2 ^ i * L)
          (hL.trans (Nat.le_mul_of_pos_left L (by positivity))) (by linarith) (by linarith)
          (by linarith)
        exact ⟨j + i, by rw [Nat.mul_succ]; omega, by rwa [pow_add, mul_assoc]⟩
  intro β hb hβ L hL hd
  exact key β hb hβ _ U L hL le_rfl hd (steps_spec hη)

/-- Once the seed holds at `S ≤ m L`, the defect at `2^j L` is below `0.037` when `400 m ≤ 2^j`. -/
theorem defect_lt_of_seed {G : UGroup d} {β : ℝ} (hβ : 0 ≤ β) {S L j : ℕ} {m : ℝ}
    (hs : SeedAt G β S) (hm : (S : ℝ) ≤ m * L) (hj : 400 * m ≤ 2 ^ j) :
    defect G β (2 ^ j * L) < 0.037 := by
  have hS : (0 : ℝ) < S := by exact_mod_cast (by have := hs.1; omega : 0 < S)
  have hle : 400 * (S : ℝ) ≤ ((2 ^ j * L : ℕ) : ℝ) := by
    push_cast
    calc 400 * (S : ℝ) ≤ 400 * m * L := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hj (by positivity)
  have hSL : S ≤ 2 ^ j * L := by
    have : (S : ℝ) ≤ ((2 ^ j * L : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  refine (TrackA.defect_decay hβ hs hSL).trans_lt (lt_of_le_of_lt ?_ TrackB.two_exp_neg_four)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Conversely, descent gives several-step NFP. So the two are equivalent. -/
theorem some_of_descent {G : UGroup d} {U b : ℝ} {M L₀ : ℕ} (h : Descent G U M L₀ b) :
    NFPSome G U 0.021 (M + 9) (max L₀ 256) b := by
  intro β hb hβ L hL h1 h2
  obtain ⟨j, hj, hs⟩ := seed_of_descent h hb hβ ((le_max_left _ _).trans hL)
    ((le_max_right _ _).trans hL) h2
  refine ⟨j + 9, by omega, ?_⟩
  have := defect_lt_of_seed (L := L) (j := j + 9) (m := 2 ^ j) hβ hs (by push_cast; rfl)
    (by rw [pow_add]; have : (0:ℝ) < 2 ^ j := by positivity
        linarith)
  linarith

/-! ## Trajectories in the continuum limit -/

/-- `w` is a **trapped trajectory**: along some `βₙ → ∞`, `Lₙ → ∞` with `defect ≤ U` at `Lₙ`, the
defects at `2^j Lₙ` converge to `w j` for every `j`, and `w j ≥ 0.058` for every `j`. -/
def Trapped (G : UGroup d) (U : ℝ) (w : ℕ → ℝ) : Prop :=
  ∃ (β : ℕ → ℝ) (L : ℕ → ℕ), Tendsto β atTop atTop ∧ Tendsto L atTop atTop ∧
    (∀ n, defect G (β n) (L n) ≤ U) ∧
    (∀ j, Tendsto (fun n => defect G (β n) (2 ^ j * L n)) atTop (𝓝 (w j))) ∧ ∀ j, 0.058 ≤ w j

/-- **Descent (for some `M`, `L₀`, `b`) holds iff there is no trapped trajectory.** -/
theorem exists_descent_iff (G : UGroup d) (U : ℝ) :
    (∃ M L₀ b, Descent G U M L₀ b) ↔ ∀ w, ¬ Trapped G U w := by
  constructor
  · rintro ⟨M, L₀, b, h⟩ w ⟨β, L, hβ, hL, hU, hw, hw'⟩
    have hev : ∀ᶠ n in atTop, ∃ j ∈ Finset.range (M + 1), defect G (β n) (2 ^ (j + 9) * L n) < 0.037 := by
      filter_upwards [hβ.eventually_ge_atTop (max b 0), hL.eventually_ge_atTop (max L₀ 256)]
        with n h1 h2
      have h0 : 0 ≤ β n := (le_max_right _ _).trans h1
      obtain ⟨j, hj, hs⟩ := seed_of_descent h ((le_max_left _ _).trans h1) h0
        ((le_max_left _ _).trans h2) ((le_max_right _ _).trans h2) (hU n)
      refine ⟨j, Finset.mem_range.2 (by omega), defect_lt_of_seed (m := 2 ^ j) h0 hs
        (by push_cast; rfl) ?_⟩
      rw [pow_add]; have : (0:ℝ) < 2 ^ j := by positivity
      linarith
    have hno : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (M + 1), 0.037 < defect G (β n) (2 ^ (j + 9) * L n) :=
      (Finset.eventually_all _).2 fun j _ =>
        (hw (j + 9)).eventually_const_lt (lt_of_lt_of_le (by norm_num) (hw' (j + 9)))
    obtain ⟨n, ⟨j, hj, h1⟩, h2⟩ := (hev.and hno).exists
    exact absurd (h2 j hj) (not_lt.2 h1.le)
  · intro h
    by_contra hc
    have hbad : ∀ n : ℕ, ∃ (β : ℝ) (L : ℕ), (n : ℝ) ≤ β ∧ n + 2 ≤ L ∧ defect G β L ≤ U ∧
        ∀ j ≤ n, 0.058 < defect G β (2 ^ j * L) := by
      intro n
      by_contra hn
      refine hc ⟨n, n + 2, n, fun β hb _ L hL hd => ?_⟩
      by_contra h2
      push Not at h2
      exact hn ⟨β, L, hb, hL, hd, h2⟩
    choose β L hβ hL hU hlow using hbad
    have h0 : ∀ n, 0 ≤ β n := fun n => (Nat.cast_nonneg n).trans (hβ n)
    have hmem : ∀ n, (fun j => defect G (β n) (2 ^ j * L n)) ∈
        Set.univ.pi fun j => Set.Icc (0 : ℝ) (27 ^ j * U) := by
      intro n j _
      show defect G (β n) (2 ^ j * L n) ∈ Set.Icc (0 : ℝ) (27 ^ j * U)
      induction j with
      | zero => simpa using ⟨defect_nonneg G (h0 n) (by have := hL n; omega), hU n⟩
      | succ j ih =>
        have h2 : 2 ≤ 2 ^ j * L n :=
          le_trans (by have := hL n; omega) (Nat.le_mul_of_pos_left (L n) (by positivity : 0 < 2 ^ j))
        rw [show 2 ^ (j + 1) * L n = 2 * (2 ^ j * L n) by ring]
        refine ⟨defect_nonneg G (h0 n) (by omega), (defect_double_le G (h0 n) h2).trans ?_⟩
        have := (ih (Set.mem_univ j)).2
        rw [pow_succ]; linarith
    obtain ⟨w, -, φ, hφ, hlim⟩ :=
      (isCompact_univ_pi fun j => isCompact_Icc (a := (0:ℝ)) (b := 27 ^ j * U)).tendsto_subseq hmem
    have hw := tendsto_pi_nhds.1 hlim
    have hβt : Tendsto β atTop atTop := tendsto_atTop_mono hβ tendsto_natCast_atTop_atTop
    have hLt : Tendsto L atTop atTop :=
      tendsto_atTop_mono (fun n => show n ≤ L n by have := hL n; omega) tendsto_id
    refine h w ⟨β ∘ φ, L ∘ φ, hβt.comp hφ.tendsto_atTop, hLt.comp hφ.tendsto_atTop,
      fun n => hU _, hw, fun j => ge_of_tendsto (hw j) ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop j] with n hn
    exact (hlow (φ n) j hn).le

/-- **T3 from UV and the absence of trapped trajectories.** Both hypotheses are open. -/
theorem su2ScalingSeed_of_noTrapped_uv {U K β₀ : ℝ} (hK : 0 < K)
    (h : ∀ w, ¬ Trapped UGroup.su2 U w) (huv : UV U K β₀) : SU2ScalingSeed := by
  obtain ⟨M, L₀, b, hd⟩ := (exists_descent_iff UGroup.su2 U).2 h
  exact su2ScalingSeed_of_descent_uv hK hd huv

/-- **Converse.** If the defect is at most `U` only at scales `L ≥ κ · twoLoopLength β` (`hlow`, open),
then T3 gives descent. So under `hlow`, T3 is equivalent to UV and Descent together. -/
theorem descent_of_scalingSeed {U κ b : ℝ} (hκ : 0 < κ) (h : SU2ScalingSeed)
    (hlow : ∀ β, b ≤ β → ∀ L : ℕ, 256 ≤ L → defect UGroup.su2 β L ≤ U → κ * twoLoopLength β ≤ L) :
    ∃ M L₀ b', Descent UGroup.su2 U M L₀ b' := by
  obtain ⟨K, β₀, hK, -, h⟩ := h
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (400 * (K / κ)) (one_lt_two (α := ℝ))
  refine ⟨j, 256, max b β₀, fun β hb hβ L hL hd => ⟨j, le_rfl, ?_⟩⟩
  obtain ⟨S, hs, hS⟩ := h β ((le_max_right _ _).trans hb)
  have h1 := hlow β ((le_max_left _ _).trans hb) L hL hd
  have h2 : (S : ℝ) ≤ K / κ * L := by
    refine hS.trans ?_
    calc K * twoLoopLength β = K / κ * (κ * twoLoopLength β) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  exact ((defect_lt_of_seed hβ hs h2 hj.le).trans (by norm_num)).le

/-! ## NFP from "no fixed point" and one sign -/

/-- **NFP is equivalent to: no limit fixed point `(u, u)`, and one step decreases the single value
`U`.** Continuity in `β` from a seeded coupling (`β = 0`) does the rest. -/
theorem exists_nfp_iff_noFixed (G : UGroup d) {U : ℝ} (hU : 0.058 ≤ U) :
    (∃ η L₀, 0 < η ∧ NFP G U η L₀ 0) ↔
      (∀ u, ¬ LimitPair G 0 U u u) ∧
      ∃ L₀, ∀ L, L₀ ≤ L → ∀ β, 0 ≤ β → defect G β L = U → defect G β (2 * L) < U := by
  constructor
  · rintro ⟨η, L₀, hη, h⟩
    refine ⟨fun u hu => lt_irrefl u ((exists_nfp_iff G 0 U).1 ⟨η, L₀, hη, h⟩ u u hu),
      L₀, fun L hL β hβ hd => ?_⟩
    have := (nfp_iff_forall G U η L₀ 0).1 h L hL β hβ hβ (hd ▸ hU) hd.le
    linarith
  · rintro ⟨hfix, L₀, hsign⟩
    by_contra hc
    -- it is enough to find exact fixed points at arbitrarily large `L`
    have hcross : ∀ᶠ L : ℕ in atTop, ∀ β, 0 ≤ β → 0.058 ≤ defect G β L → defect G β L ≤ U →
        defect G β (2 * L) < defect G β L := by
      by_contra hne
      have hex : ∀ n : ℕ, ∃ L, n ≤ L ∧ ∃ x, 0 ≤ x ∧ 0.058 ≤ defect G x L ∧ defect G x L ≤ U ∧
          defect G x (2 * L) = defect G x L := by
        intro n
        obtain ⟨L, hL, hbad⟩ := (frequently_atTop.1 (not_eventually.1 hne)) (max n (max L₀ 1024))
        push Not at hbad
        obtain ⟨β, hβ, h1, h2, h3⟩ := hbad
        have hL1 : 1024 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
        have hL0 : L₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
        refine ⟨L, (le_max_left _ _).trans hL, ?_⟩
        have hc1 := TrackB.continuous_defect G L
        have hc2 := TrackB.continuous_defect G (2 * L)
        -- last time in `[0, β]` at which the defect at `L` is `≤ 0.058` or `≥ U`
        let A : Set ℝ := Set.Icc 0 β ∩ {t | defect G t L ≤ 0.058 ∨ U ≤ defect G t L}
        have hAc : IsCompact A := isCompact_Icc.inter_right
          ((isClosed_le hc1 continuous_const).union (isClosed_le continuous_const hc1))
        have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hβ⟩, Or.inl (by rw [defect_zero]; norm_num)⟩
        obtain ⟨t, ⟨⟨ht0, htβ⟩, ht⟩, hmax⟩ := hAc.exists_isGreatest ⟨0, hA0⟩
        have hin : ∀ s, t < s → s ≤ β → 0.058 < defect G s L ∧ defect G s L < U := by
          intro s hs hsβ
          by_contra hh
          refine absurd (hmax ⟨⟨ht0.trans hs.le, hsβ⟩, ?_⟩) (not_le.2 hs)
          by_contra h4
          simp only [Set.mem_setOf_eq, not_or, not_le] at h4
          exact hh h4
        have hin' : 0.058 ≤ defect G t L ∧ defect G t L ≤ U := by
          rcases htβ.eq_or_lt with rfl | hlt
          · exact ⟨h1, h2⟩
          · have hne' : (𝓝[>] t).NeBot := inferInstance
            have hev : ∀ᶠ s in 𝓝[>] t, 0.058 < defect G s L ∧ defect G s L < U := by
              filter_upwards [Ioc_mem_nhdsGT hlt] with s hs using hin s hs.1 hs.2
            have hl : Tendsto (fun s => defect G s L) (𝓝[>] t) (𝓝 (defect G t L)) :=
              hc1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            exact ⟨ge_of_tendsto hl (hev.mono fun _ h => h.1.le),
              le_of_tendsto hl (hev.mono fun _ h => h.2.le)⟩
        have hstart : defect G t (2 * L) - defect G t L ≤ 0 := by
          rcases ht with h | h
          · have := (nfp_iff_forall G 0.0585 (1 / 5000) 1024 0).1 (nfp_purity G) L hL1 t ht0 ht0
              hin'.1 (h.trans (by norm_num))
            linarith
          · have e : defect G t L = U := le_antisymm hin'.2 h
            have := hsign L hL0 t ht0 e
            linarith
        obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc htβ (hc2.sub hc1).continuousOn
          (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hstart, by simp only [Pi.sub_apply]; linarith⟩)
        have hxr : 0.058 ≤ defect G x L ∧ defect G x L ≤ U := by
          rcases hx.1.eq_or_lt with rfl | h
          · exact hin'
          · exact ⟨(hin x h hx.2).1.le, (hin x h hx.2).2.le⟩
        exact ⟨x, ht0.trans hx.1, hxr.1, hxr.2, by simp only [Pi.sub_apply] at hx0; linarith⟩
      choose L hL x hx0 hx1 hx2 hx3 using hex
      obtain ⟨u, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0.058:ℝ)) (b := U)).tendsto_subseq
        (fun n => (⟨hx1 n, hx2 n⟩ : defect G (x n) (L n) ∈ Set.Icc 0.058 U))
      exact hfix u ⟨L ∘ φ, _, _, (tendsto_atTop_mono hL tendsto_id).comp hφ.tendsto_atTop,
        fun n => ⟨hx1 (φ n), hx2 (φ n), x (φ n), hx0 _, hx0 _, rfl, hx3 (φ n)⟩, hlim, hlim⟩
    -- strict decrease at all large `L`, so limit pairs have `u' ≤ u`, and equality is excluded
    refine hc ((exists_nfp_iff G 0 U).2 fun u u' hp => ?_)
    obtain ⟨L, v, v', hL, hv, h1, h2⟩ := hp
    have hle : u' ≤ u := le_of_tendsto_of_tendsto h2 h1 (by
      filter_upwards [hL.eventually hcross] with n hn
      obtain ⟨a1, a2, β, -, hβ, a3, a4⟩ := hv n
      rw [← a3] at a1 a2 ⊢; rw [← a4]; exact (hn β hβ a1 a2).le)
    refine lt_of_le_of_ne hle fun e => ?_
    subst e
    exact hfix u' ⟨L, v, v', hL, hv, h1, h2⟩

/-! ## The ℤ₂ control -/

/-- **For ℤ₂ the two inputs cannot hold together**, at any `U`, `M`, `L₀`, `b` and any coupling
`β ≥ 1`: a defect at most `U` at one `L ≥ max L₀ 256` and descent would give a seed (Track BF). -/
theorem z2_not_both {U b β : ℝ} {M L₀ : ℕ} (hd : Descent TrackE.z2 U M L₀ b) (hb : b ≤ β)
    (h1 : 1 ≤ β) : ∀ L, max L₀ 256 ≤ L → U < defect TrackE.z2 β L := by
  intro L hL
  by_contra hc
  obtain ⟨j, -, hs⟩ := seed_of_descent hd hb (by linarith) ((le_max_left _ _).trans hL)
    ((le_max_right _ _).trans hL) (not_lt.1 hc)
  exact TrackBF.z2_no_seed h1 _ hs

/-- **Descent is false for ℤ₂ when `U > 3 log 2`.** -/
theorem not_descent_z2 {U : ℝ} (hU : 3 * Real.log 2 < U) (M L₀ : ℕ) (b : ℝ) :
    ¬ Descent TrackE.z2 U M L₀ b := by
  intro h
  have h1 := TrackE.tendsto_defect_z2 (L := max L₀ 256) (le_trans (by norm_num) (le_max_right _ _))
  obtain ⟨β, a1, a2, a3⟩ := (h1.eventually_lt_const hU |>.and
    ((eventually_ge_atTop b).and (eventually_ge_atTop 1))).exists
  exact absurd (z2_not_both h a2 a3 _ le_rfl) (not_lt.2 a1.le)

end YangMills.TrackBH

#print axioms YangMills.TrackBH.nfpSome_of_avg
#print axioms YangMills.TrackBH.descent_of_some
#print axioms YangMills.TrackBH.some_of_descent
#print axioms YangMills.TrackBH.exists_descent_iff
#print axioms YangMills.TrackBH.su2ScalingSeed_of_noTrapped_uv
#print axioms YangMills.TrackBH.descent_of_scalingSeed
#print axioms YangMills.TrackBH.exists_nfp_iff_noFixed
#print axioms YangMills.TrackBH.z2_not_both
#print axioms YangMills.TrackBH.not_descent_z2
