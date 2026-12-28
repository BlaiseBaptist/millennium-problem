import YangMills.TrackSC.Kernel
import YangMills.TrackD.MetricDob

/-!
# Track SC (9): invariance and Dobrushin data for the theory without B-links

* `mw_invariant`: a measure invariant under the gauge-fixed one-link kernels at `i` and at the
  B-links next to it is, after the B-links are set to `1`, invariant under the kernel of `mw i`.
* `kerDataW`: Dobrushin data for these kernels; `sum_coefB_le`: row sum at most `90 K₁ K₂ β²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory Quaternion Function YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5
open scoped InnerProductSpace

noncomputable section

namespace YangMills.TrackSC

open TrackD Dob Dob.Wilson Dob.Geom YangMills.TrackC

variable {T : ℕ} [NeZero T] {S : Fin 3 → ℕ} [∀ k, NeZero (S k)] (C : Coord (RTorus T S))

local notation "Cfg" => GaugeConfig UGroup.su2 (RTorus T S)

/-- The action of the gauge-fixed theory. -/
def fA (β : ℝ) (x : Cfg) : ℝ := wilsonAction β (C.freeze x)

theorem continuous_fA (β : ℝ) : Continuous (fA C β) :=
  (continuous_wilsonAction' β).comp C.continuous_freeze

theorem condK_fA (β : ℝ) {j : Link (RTorus T S)} (hj : ¬ C.Frozen j) :
    condK sig (fA C β) j = C.fixK (G := UGroup.su2) β j := by
  funext x
  exact condK_congr sig j j x (C.freeze x) fun r => by unfold fA; rw [C.freeze_update x hj]

/-- Plaquettes that avoid every link of `B`. -/
def Av (B : Finset (Link (RTorus T S))) : Finset (Plaquette (RTorus T S)) :=
  Finset.univ.filter fun p => ∀ b ∈ B, b ∉ plaqSupp p

/-- The weight with the links in `B` integrated out. -/
def GG (β : ℝ) (B : Finset (Link (RTorus T S))) (x : Cfg) : ℝ :=
  Real.exp (-(β * ∑ p ∈ Av B, plaqTerm (C.freeze x) p))
    * ∏ b ∈ B, (Real.exp (-(β * (Pl b).card)) * ze (fld C β b x))

theorem continuous_GG (β : ℝ) (B : Finset (Link (RTorus T S))) : Continuous (GG C β B) := by
  have h : Continuous fun x : Cfg => ∑ p ∈ Av B, plaqTerm (C.freeze x) p :=
    continuous_finsetSum _ fun p _ => (continuous_plaqTerm p).comp C.continuous_freeze
  exact ((continuous_const.mul h).neg.rexp).mul (continuous_finsetProd _ fun b _ =>
    continuous_const.mul (continuous_ze.comp (continuous_fld C β b)))

theorem GG_empty (β : ℝ) (x : Cfg) : GG C β ∅ x = Real.exp (-fA C β x) := by
  simp [GG, Av, fA, wilsonAction]

/-- Field after updating the link itself: no change. -/
theorem fld_update_self {β : ℝ} {b : Link (RTorus T S)} (hb : ∀ p ∈ Pl b, NW C p)
    (hF : ¬ C.Frozen b) (x : Cfg) (s : S2) : fld C β b (update x b s) = fld C β b x := by
  unfold fld
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [fz_update C hF]
  exact st_update_of_notMem (hb p hp).nd (mem_Pl.1 hp) (by simp) _ _

/-- Two different B-links do not see each other. -/
theorem fld_update_B {β : ℝ} {b b' : Link (RTorus T S)} (hb : ∀ p ∈ Pl b, NW C p)
    (hbB : IsB C b) (hB' : IsB C b') (hF : ¬ C.Frozen b') (x : Cfg) (s : S2) :
    fld C β b (update x b' s) = fld C β b x := by
  unfold fld
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [fz_update C hF]
  refine st_update_of_notMem (hb p hp).nd (mem_Pl.1 hp) (fun h => ?_) _ _
  have h1 := bl_spec C (hb p hp)
  exact Finset.ne_of_mem_erase h
    ((h1.2.2 _ (Finset.mem_of_mem_erase h) hB').trans (h1.2.2 _ (mem_Pl.1 hp) hbB).symm)

/-- The plaquettes through a link: action as a function of the link. -/
theorem sum_plaq_update {β : ℝ} {b : Link (RTorus T S)} (hb : ∀ p ∈ Pl b, NW C p)
    (hF : ¬ C.Frozen b) (x : Cfg) (s : S2) :
    -(β * ∑ p ∈ Pl b, plaqTerm (C.freeze (update x b s)) p)
      = -(β * (Pl b).card) + ⟪fld C β b x, qt s⟫_ℝ := by
  have h : ∀ p ∈ Pl b, plaqTerm (C.freeze (update x b s)) p = 1 - ⟪st p b (fz C x), qt s⟫_ℝ := by
    intro p hp
    have e := inner_st (hb p hp).nd (mem_Pl.1 hp) (update (fz C x) b (qt s))
    rw [update_self, st_update_of_notMem (hb p hp).nd (mem_Pl.1 hp) (by simp)] at e
    rw [plaqTerm_Pq, e, ← fz_update C hF]; rfl
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  unfold fld
  rw [inner_smul_left, sum_inner]
  simp; ring

theorem Avg_GG {β : ℝ} {B : Finset (Link (RTorus T S))} {b : Link (RTorus T S)} (hbn : b ∉ B)
    (hB : ∀ b' ∈ insert b B, IsB C b' ∧ ¬ C.Frozen b' ∧ ∀ p ∈ Pl b', NW C p) (x : Cfg) :
    Avg sig b (GG C β B) x = GG C β (insert b B) x := by
  obtain ⟨hbB, hbF, hbN⟩ := hB b (Finset.mem_insert_self b B)
  have hsplit : Av B = Av (insert b B) ∪ Pl b := by
    ext p
    simp only [Av, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_Pl,
      Finset.mem_insert, forall_eq_or_imp]
    constructor
    · intro h; by_cases hp : b ∈ plaqSupp p
      · exact Or.inr hp
      · exact Or.inl ⟨hp, h⟩
    · rintro (h | h)
      · exact h.2
      · intro b' hb' hp
        have hs := bl_spec C (hbN p (mem_Pl.2 h))
        have : b' = b := (hs.2.2 b' hp (hB b' (Finset.mem_insert_of_mem hb')).1).trans
          (hs.2.2 b h hbB).symm
        exact hbn (this ▸ hb')
  have hdisj : Disjoint (Av (insert b B)) (Pl b) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.1 h1).2 b (Finset.mem_insert_self b B) (mem_Pl.1 h2)
  have e : ∀ s, GG C β B (update x b s)
      = (Real.exp (-(β * ∑ p ∈ Av (insert b B), plaqTerm (C.freeze x) p))
        * (∏ b ∈ B, (Real.exp (-(β * (Pl b).card)) * ze (fld C β b x)))
        * Real.exp (-(β * (Pl b).card))) * (1 * Real.exp ⟪fld C β b x, qt s⟫_ℝ) := by
    intro s
    unfold GG
    rw [hsplit, Finset.sum_union hdisj, mul_add, neg_add, Real.exp_add,
      sum_plaq_update C hbN hbF, Real.exp_add]
    have e1 : ∑ p ∈ Av (insert b B), plaqTerm (C.freeze (update x b s)) p
        = ∑ p ∈ Av (insert b B), plaqTerm (C.freeze x) p := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [C.freeze_update x hbF]
      exact plaqTerm_update_of_not_mem p _ b s
        ((Finset.mem_filter.1 hp).2 b (Finset.mem_insert_self b B))
    have e2 : ∏ b' ∈ B, (Real.exp (-(β * (Pl b').card)) * ze (fld C β b' (update x b s)))
        = ∏ b' ∈ B, (Real.exp (-(β * (Pl b').card)) * ze (fld C β b' x)) := by
      refine Finset.prod_congr rfl fun b' hb' => ?_
      obtain ⟨h1, -, h3⟩ := hB b' (Finset.mem_insert_of_mem hb')
      rw [fld_update_B C h3 h1 hbB hbF]
    rw [e1, e2]; ring
  unfold Avg
  simp only [e]
  rw [integral_const_mul]
  unfold GG
  rw [Finset.prod_insert hbn]
  have : ∫ s, 1 * Real.exp ⟪fld C β b x, qt s⟫_ℝ ∂sig = ze (fld C β b x) := rfl
  rw [this]; ring

variable {C}

/-- The B-links next to `i`. -/
def BB (C : Coord (RTorus T S)) (i : Link (RTorus T S)) : Finset (Link (RTorus T S)) :=
  (Pl i).image (bl C)

theorem Good.BB_spec {i : Link (RTorus T S)} (hi : Good C i) :
    ∀ b ∈ BB C i, IsB C b ∧ ¬ C.Frozen b ∧ ∀ p ∈ Pl b, NW C p := by
  intro b hb
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
  have h := (bl_spec C (hi.nw p hp)).2.1
  exact ⟨h, fun hF => not_isB_of_frozen C hF h, hi.nw2 p hp⟩

theorem Good.mw_blind {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) {b : Link (RTorus T S)}
    (hb : C.Frozen b ∨ IsB C b) (x : Cfg) (t s : S2) :
    mw C β i (update (update x b t) i s) = mw C β i (update x i s) := by
  rw [mw_update hi, mw_update hi]
  unfold wt
  exact Finset.prod_congr rfl fun p hp => by rw [rr_blind hi hb x t hp]

theorem Good.nk_blind {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) {b : Link (RTorus T S)}
    (hb : C.Frozen b ∨ IsB C b) (x : Cfg) (t : S2) :
    nk sig (mw C β i) i (update x b t) = nk sig (mw C β i) i x := by
  funext s; unfold nk; simp only [hi.mw_blind hb]

theorem Good.Kop_blind {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) {b : Link (RTorus T S)}
    (hb : C.Frozen b ∨ IsB C b) {g : Cfg → ℝ} (hg : ∀ x t, g (update x b t) = g x) (x : Cfg) (t : S2) :
    Kop sig (nk sig (mw C β i) i) i g (update x b t) = Kop sig (nk sig (mw C β i) i) i g x := by
  have hbi : b ≠ i := by rintro rfl; exact hb.elim hi.nf hi.nb
  unfold Kop
  rw [hi.nk_blind hb]
  congr 1; funext s
  rw [update_comm hbi, hg]

/-- **Invariance on functions that do not see the B-links.** -/
theorem Good.inv_blind {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) (μ : Measure Cfg)
    (hμ : ∀ j ∈ insert i (BB C i), ∀ g : Cfg → ℝ, Continuous g →
      ∫ x, Kop sig (C.fixK β j) j g x ∂μ = ∫ x, g x ∂μ)
    {g : Cfg → ℝ} (cg : Continuous g) (hg : ∀ b, IsB C b → ∀ x t, g (update x b t) = g x) :
    ∫ x, Kop sig (nk sig (mw C β i) i) i g x ∂μ = ∫ x, g x ∂μ := by
  have hAv : ∀ (x : Cfg) (s : S2), ∑ p ∈ Av (BB C i), plaqTerm (C.freeze (update x i s)) p
      = ∑ p ∈ Av (BB C i), plaqTerm (C.freeze x) p := by
    intro x s
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [C.freeze_update x hi.nf]
    refine plaqTerm_update_of_not_mem p _ i s fun h => ?_
    have hp' := mem_Pl.2 h
    exact (Finset.mem_filter.1 hp).2 (bl C p) (Finset.mem_image_of_mem _ hp')
      (bl_spec C (hi.nw p hp')).1
  have hsum : Continuous fun x : Cfg => ∑ p ∈ Av (BB C i), plaqTerm (C.freeze x) p :=
    continuous_finsetSum _ fun p _ => (continuous_plaqTerm p).comp C.continuous_freeze
  refine marg_invariant sig (continuous_fA C β) μ (B := BB C i) (fun j hj g cg => ?_)
    (G := GG C β) (E := fun x => Real.exp (-(β * ∑ p ∈ Av (BB C i), plaqTerm (C.freeze x) p))
      * ∏ b ∈ BB C i, Real.exp (-(β * (Pl b).card)))
    (continuous_GG C β) ((continuous_const.mul hsum).neg.rexp.mul continuous_const)
    (continuous_mw C β i) (mw_pos C β i) (GG_empty C β) (fun B b hb hB x => ?_) (fun x => ?_)
    (fun x s => ?_) cg (fun b hb => hg b (hi.BB_spec b hb).1)
    (fun b hb => hi.Kop_blind (Or.inr (hi.BB_spec b hb).1) (hg b (hi.BB_spec b hb).1))
  · have hjF : ¬ C.Frozen j := by
      rcases Finset.mem_insert.1 hj with rfl | h
      · exact hi.nf
      · exact (hi.BB_spec j h).2.1
    rw [condK_fA C β hjF]; exact hμ j hj g cg
  · exact Avg_GG C hb (fun b' hb' => hi.BB_spec b' (hB hb')) x
  · unfold GG mw
    rw [Finset.prod_mul_distrib, mul_assoc]
    congr 2
    unfold BB
    exact Finset.prod_image fun p hp p' hp' h => hi.bl_inj hp hp' h
  · simp only [hAv]

open Classical in
/-- Set the B-links to `1`. -/
def kill (C : Coord (RTorus T S)) (x : Cfg) : Cfg := fun ℓ => if IsB C ℓ then 1 else x ℓ

theorem continuous_kill : Continuous (kill C) := by
  apply continuous_pi; intro ℓ; unfold kill
  split_ifs
  · exact continuous_const
  · exact continuous_apply _

theorem kill_update {i : Link (RTorus T S)} (hi : ¬ IsB C i) (x : Cfg) (s : S2) :
    kill C (update x i s) = update (kill C x) i s := by
  funext ℓ
  by_cases h : ℓ = i
  · subst h; simp [kill, hi]
  · simp [kill, update_of_ne h]

theorem kill_update_B {b : Link (RTorus T S)} (hb : IsB C b) (x : Cfg) (s : S2) :
    kill C (update x b s) = kill C x := by
  funext ℓ
  by_cases h : ℓ = b
  · subst h; simp [kill, hb]
  · simp [kill, update_of_ne h]

/-- A function blind to each B-link is blind to `kill`. -/
theorem blind_kill {α : Type*} {h : Cfg → α} (hh : ∀ b, IsB C b → ∀ x t, h (update x b t) = h x)
    (x : Cfg) : h (kill C x) = h x := by
  classical
  have key : ∀ F : Finset (Link (RTorus T S)), (∀ b ∈ F, IsB C b) →
      h (fun ℓ => if ℓ ∈ F then 1 else x ℓ) = h x := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simp
    | insert b F hb ih =>
      intro hF
      rw [← ih fun b' hb' => hF b' (Finset.mem_insert_of_mem hb'),
        ← hh b (hF b (Finset.mem_insert_self b F)) (fun ℓ => if ℓ ∈ F then 1 else x ℓ) 1]
      congr 1; funext ℓ
      by_cases hℓ : ℓ = b
      · subst hℓ; simp
      · simp [hℓ]
  have := key (Finset.univ.filter fun ℓ => IsB C ℓ) (by simp)
  rw [← this]; congr 1; funext ℓ; simp [kill]

/-- **Invariance after the B-links are set to `1`.** -/
theorem Good.mw_invariant {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) (μ : Measure Cfg)
    (hμ : ∀ j ∈ insert i (BB C i), ∀ g : Cfg → ℝ, Continuous g →
      ∫ x, Kop sig (C.fixK β j) j g x ∂μ = ∫ x, g x ∂μ)
    {g : Cfg → ℝ} (cg : Continuous g) :
    ∫ x, Kop sig (nk sig (mw C β i) i) i g x ∂(μ.map (kill C)) = ∫ x, g x ∂(μ.map (kill C)) := by
  have hm := (continuous_kill (C := C)).measurable.aemeasurable (μ := μ)
  have cK : Continuous (Kop sig (nk sig (mw C β i) i) i g) :=
    continuous_Kop' sig (continuous_nk sig (continuous_mw C β i) (mw_pos C β i) i) i cg
  rw [integral_map hm cK.aestronglyMeasurable, integral_map hm cg.aestronglyMeasurable]
  refine Eq.trans ?_ (hi.inv_blind (β := β) μ hμ (cg.comp continuous_kill)
      fun b hb x t => congrArg g (kill_update_B hb x t))
  congr 1; funext x
  unfold Kop
  rw [blind_kill (C := C) (h := nk sig (mw C β i) i) (fun b hb x t => hi.nk_blind (Or.inr hb) x t) x]
  simp only [kill_update hi.nb]

/-! ### Dobrushin data -/

open Classical in
/-- Influence of `j` on `i`. -/
def coefB (C : Coord (RTorus T S)) (β : ℝ) (i j : Link (RTorus T S)) : ℝ :=
  if j = i ∨ C.Frozen j ∨ IsB C j then 0 else K1 * K2 * β * β * ∑ p ∈ Pl i, nn C p j

theorem nn_nonneg (p : Plaquette (RTorus T S)) (j : Link (RTorus T S)) : 0 ≤ nn C p j :=
  add_nonneg (by split_ifs <;> norm_num)
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

theorem coefB_nonneg {β : ℝ} (hβ : 0 ≤ β) (i j : Link (RTorus T S)) : 0 ≤ coefB C β i j := by
  unfold coefB
  split_ifs
  · exact le_rfl
  · have : 0 ≤ K1 * K2 := by unfold K1 K2; norm_num
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => nn_nonneg p j)

theorem int_nk {β : ℝ} {i : Link (RTorus T S)} (hi : Good C i) (x : Cfg) (f : S2 → ℝ) :
    ∫ s, f s * nk sig (mw C β i) i x s ∂sig = mn (Pl i) β (rr C β i x) f := by
  unfold nk mn
  simp only [mw_update hi, ← mul_div_assoc]
  rw [integral_div]

/-- **Dobrushin data for the theory without B-links.** -/
theorem kerDataW {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) (J : Finset (Link (RTorus T S)))
    (hJ : ∀ i ∈ J, Good C i) :
    KerDataW dq sig (fun i => nk sig (mw C β i) i) J (coefB C β) := by
  have cn := fun i => continuous_nk sig (continuous_mw C β i) (mw_pos C β i) i
  refine ⟨fun i _ => cn i, fun i _ x s => ?_, fun i _ x => ?_, fun i _ x t => ?_,
    fun i hi x j t hji f M cf hM hf => ?_, coefB_nonneg hβ⟩
  · exact div_nonneg (mw_pos C β i _).le (Avg_pos sig (continuous_mw C β i) (mw_pos C β i) i x).le
  · unfold nk
    rw [integral_div]
    exact div_self (Avg_pos sig (continuous_mw C β i) (mw_pos C β i) i x).ne'
  · funext s; simp only [nk, update_idem]
  · have hg := hJ i hi
    by_cases hj : C.Frozen j ∨ IsB C j
    · simp only [hg.nk_blind hj, sub_self, abs_zero, coefB, if_pos (Or.inr hj)]; simp
    · have hF : ¬ C.Frozen j := fun h => hj (Or.inl h)
      have hB : ¬ IsB C j := fun h => hj (Or.inr h)
      rw [int_nk hg, int_nk hg]
      have h5 : 5 * β ≤ 2 := by linarith
      refine (mn_sens hβ hβ1 (card_Pl i) (fun p hp => (norm_rr hg hβ x hp).trans h5)
        (fun p hp => (norm_rr hg hβ _ hp).trans h5) hM hf cf).trans ?_
      have h1 : ∑ p ∈ Pl i, ‖rr C β i (update x j t) p - rr C β i x p‖
          ≤ ∑ p ∈ Pl i, β * nn C p j * dq t (x j) :=
        Finset.sum_le_sum fun p hp => norm_rr_sub hg hβ hji hF hB x t hp
      have h2 : 0 ≤ K1 * K2 * β * M := by
        have : 0 ≤ K1 * K2 := by unfold K1 K2; norm_num
        positivity
      refine (mul_le_mul_of_nonneg_left h1 h2).trans (le_of_eq ?_)
      unfold coefB
      rw [if_neg (by tauto), ← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- **Row sum**: `90 K₁ K₂ β²`. -/
theorem sum_coefB_le {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 2 / 5) {i : Link (RTorus T S)}
    (hi : Good C i) : ∑ j, coefB C β i j ≤ 0.9983 := by
  classical
  refine le_trans ?_ (numerics hβ hβ1)
  have h0 : 0 ≤ K1 * K2 * β * β := by
    have : 0 ≤ K1 * K2 := by unfold K1 K2; norm_num
    positivity
  have e : ∑ j, coefB C β i j = K1 * K2 * β * β
      * ∑ p ∈ Pl i, ∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j ∨ IsB C j)), nn C p j := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coefB; split_ifs <;> simp_all
  rw [e]
  have h1 : ∑ p ∈ Pl i, ∑ j ∈ Finset.univ.filter (fun j => ¬ (j = i ∨ C.Frozen j ∨ IsB C j)),
      nn C p j ≤ 90 := by
    calc _ ≤ ∑ p ∈ Pl i, (15 : ℝ) := Finset.sum_le_sum fun p hp => by
          convert sum_nn_le hi hp
      _ ≤ 90 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have : ((Pl i).card : ℝ) ≤ 6 := by exact_mod_cast card_Pl i
          linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]

/-- Influence reaches over at most two plaquettes. -/
theorem of_coefB_ne {β : ℝ} {i j : Link (RTorus T S)} (hi : Good C i) (h : coefB C β i j ≠ 0) :
    ¬ C.Frozen j ∧ ¬ IsB C j ∧ ∃ p ∈ Pl i, ∃ p' ∈ Pl (bl C p), j ∈ plaqSupp p' := by
  unfold coefB at h
  split_ifs at h with h1
  · exact absurd rfl h
  · refine ⟨fun h => h1 (by tauto), fun h => h1 (by tauto), ?_⟩
    by_contra hcon
    push Not at hcon
    apply h
    rw [Finset.sum_eq_zero, mul_zero]
    intro p hp
    unfold nn
    rw [if_neg (hcon p hp p (hi.mem_bl hp)), zero_add]
    exact Finset.sum_eq_zero fun p' hp' => if_neg (hcon p hp p' (Finset.mem_of_mem_erase hp'))

end YangMills.TrackSC
