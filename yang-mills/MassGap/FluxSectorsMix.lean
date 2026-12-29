import MassGap.LocalBoxInfluence

/-! # Mixing when only most configurations are joined, and two weights with the same local rule

`Joined` in `LocalBoxInfluence` asks that **all** configurations of the support be joined by changes of
one cell. Here only a set `G` of nearly full weight, the *core*, has to be joined to one reference
configuration, in at most `M` steps (`Linked`).

* `core_mixing`: the finite-box condition still gives decay of correlations with mean-square norms;
* `means_agree`: two weights whose heat baths have the same inner factors, and whose reference
  configurations agree on a large set of cells, have nearly the same means of bounded local
  observables. In the application the weights are two flux classes;
* `meanSq_agree`: the same for unbounded observables, with mean-square norms. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Finset
open scoped InnerProductSpace ComplexConjugate

/-! ## Log-convexity at a finite time -/

section Convex
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_pow_convex (S : E →ₗ[ℂ] E) (sym : ∀ f g, ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ) (f : E) (l : ℕ) :
    ‖S f‖ ^ (l + 1) ≤ ‖f‖ ^ l * ‖(S ^ (l + 1)) f‖ := by
  have conv : ∀ m, ‖(S ^ (m + 1)) f‖ ^ 2 ≤ ‖(S ^ m) f‖ * ‖(S ^ (m + 2)) f‖ := fun m => by
    have e : ⟪(S ^ (m + 1)) f, (S ^ (m + 1)) f⟫_ℂ = ⟪(S ^ m) f, (S ^ (m + 2)) f⟫_ℂ := by
      rw [show m + 2 = (m + 1) + 1 by ring, pow_succ' S (m + 1), pow_succ' S m]
      exact sym _ _
    have h1 : ‖(S ^ (m + 1)) f‖ ^ 2 = ‖⟪(S ^ (m + 1)) f, (S ^ (m + 1)) f⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp
    rw [h1, e]
    exact norm_inner_le_norm _ _
  have ratio : ∀ l, ‖S f‖ * ‖(S ^ l) f‖ ≤ ‖f‖ * ‖(S ^ (l + 1)) f‖ := fun l => by
    induction l with
    | zero => simp [mul_comm]
    | succ l ih =>
      rcases (norm_nonneg ((S ^ (l + 1)) f)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; positivity
      · refine le_of_mul_le_mul_right ?_ h0
        calc ‖S f‖ * ‖(S ^ (l + 1)) f‖ * ‖(S ^ (l + 1)) f‖
            = ‖S f‖ * ‖(S ^ (l + 1)) f‖ ^ 2 := by ring
          _ ≤ ‖S f‖ * (‖(S ^ l) f‖ * ‖(S ^ (l + 2)) f‖) :=
              mul_le_mul_of_nonneg_left (conv l) (norm_nonneg _)
          _ = ‖S f‖ * ‖(S ^ l) f‖ * ‖(S ^ (l + 2)) f‖ := by ring
          _ ≤ ‖f‖ * ‖(S ^ (l + 1)) f‖ * ‖(S ^ (l + 2)) f‖ :=
              mul_le_mul_of_nonneg_right ih (norm_nonneg _)
          _ = _ := by ring
  induction l with
  | zero => simp
  | succ l ih =>
    calc ‖S f‖ ^ (l + 1 + 1) = ‖S f‖ * ‖S f‖ ^ (l + 1) := by ring
      _ ≤ ‖S f‖ * (‖f‖ ^ l * ‖(S ^ (l + 1)) f‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖f‖ ^ l * (‖S f‖ * ‖(S ^ (l + 1)) f‖) := by ring
      _ ≤ ‖f‖ ^ l * (‖f‖ * ‖(S ^ (l + 1 + 1)) f‖) :=
          mul_le_mul_of_nonneg_left (ratio _) (by positivity)
      _ = _ := by ring

/-- A bound at one late time gives a bound at an early time, without the constant. -/
theorem norm_le_of_late (S : E →ₗ[ℂ] E) (sym : ∀ f g, ⟪S f, g⟫_ℂ = ⟪f, S g⟫_ℂ) (f : E) {x : ℝ}
    (hx : 0 ≤ x) {k l : ℕ} (h : ‖(S ^ (k * (l + 1))) f‖ ≤ x ^ (l + 1)) :
    ‖(S ^ k) f‖ ≤ x * max ‖f‖ 1 := by
  have symk : ∀ k : ℕ, ∀ f g, ⟪(S ^ k) f, g⟫_ℂ = ⟪f, (S ^ k) g⟫_ℂ := fun k => by
    induction k with
    | zero => intro f g; simp
    | succ k ih =>
      intro f g
      rw [pow_succ, Module.End.mul_apply, ih, sym, ← Module.End.mul_apply, ← pow_succ', pow_succ]
  have h1 := norm_pow_convex (S ^ k) (symk k) f l
  rw [← pow_mul] at h1
  have hm : (0 : ℝ) ≤ max ‖f‖ 1 := zero_le_one.trans (le_max_right _ _)
  refine le_of_pow_le_pow_left₀ (Nat.succ_ne_zero l) (mul_nonneg hx hm) (h1.trans ?_)
  rw [mul_pow, mul_comm]
  refine mul_le_mul h ?_ (by positivity) (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (Nat.le_succ l))

variable {ι Q : Type*} [Fintype ι] [DecidableEq Q]
  {κ : ι → E →ₗ[ℂ] E} {V : Finset Q → Set E} {Λ Λ' : ι → Finset Q}

/-- `abstract_mixing` with relaxation known only at the one time `k`. -/
theorem mixing_at [Nonempty ι] (h : Local κ V Λ Λ') {o : E} (fixo : ∀ i, κ i o = o)
    {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A B : E}
    {YA YB : Finset Q} (hA : A ∈ V YA) (hB : B ∈ V YB) (h1 : ∀ z ∈ YA, 1 ≤ ψ z) (k : ℕ) {q : ℝ}
    (d : ‖(avg κ ^ k) (B - ⟪o, B⟫_ℂ • o)‖ ≤ q) :
    ‖⟪A, B⟫_ℂ - ⟪A, o⟫_ℂ * ⟪o, B⟫_ℂ‖ ≤
      ‖A‖ * q + 2 * ‖A‖ * ‖B‖ * ((∑ z ∈ YB, ψ z) * (1 + L / Fintype.card ι) ^ k) := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fixp : ∀ m : ℕ, (avg κ ^ m) o = o := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have : avg κ o = o := by
        rw [avg_apply]; simp only [fixo, sum_const, card_univ]
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
      rw [pow_succ, Module.End.mul_apply, this, ih]
  have e : ⟪A, B⟫_ℂ - ⟪A, o⟫_ℂ * ⟪o, B⟫_ℂ =
      ⟪A, (avg κ ^ k) (B - ⟪o, B⟫_ℂ • o)⟫_ℂ - (⟪A, (avg κ ^ k) B⟫_ℂ - ⟪A, B⟫_ℂ) := by
    rw [map_sub, map_smul, fixp, inner_sub_right, inner_smul_right]; ring
  have c := cone_bound h hψ hL hstep hA h1 k YB B hB
  have hS : 0 ≤ ∑ z ∈ YB, ψ z := sum_nonneg fun z _ => hψ z
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left d (norm_nonneg _))) (c.trans ?_))
  rw [mul_assoc (2 * ‖A‖ * ‖B‖)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hS) (by positivity)

end Convex

variable {T X Q ι : Type*} [Fintype T] [Fintype Q] [Fintype ι] [DecidableEq Q] [MeasurableSpace X]

/-- `U` and `V` are joined by `M` changes of one cell inside `A`. -/
def Linked (cell : T → Q) (A : Set (T → X)) (M : ℕ) (U V : T → X) : Prop :=
  ∃ path : ℕ → T → X, path 0 = U ∧ path M = V ∧ (∀ j, path j ∈ A) ∧
    ∀ j, ∃ y, ∀ e, cell e ≠ y → path j e = path (j + 1) e

/-- `Joined` says that all configurations of the support are linked. -/
theorem joined_iff_linked (cell : T → Q) (w : (T → X) → ℝ) :
    Joined cell w ↔ ∃ M : ℕ, ∀ U V, 0 < w U → 0 < w V → Linked cell {U | 0 < w U} M U V := Iff.rfl

/-- **A conserved quantity obstructs `Joined`.** If no change of one cell in the support changes `f`,
then `f` is constant on the support. So a sector must fix every flux that such changes preserve. -/
theorem Joined.constant {cell : T → Q} {w : (T → X) → ℝ} (J : Joined cell w) {β : Type*}
    (f : (T → X) → β) (hf : ∀ (y : Q) (U V : T → X), 0 < w U → 0 < w V →
      (∀ e, cell e ≠ y → U e = V e) → f U = f V) {U V : T → X} (hU : 0 < w U) (hV : 0 < w V) :
    f U = f V := by
  obtain ⟨M, J⟩ := J
  obtain ⟨path, p0, pM, pw, pj⟩ := J U V hU hV
  have key : ∀ j : ℕ, f (path 0) = f (path j) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => obtain ⟨y, hy⟩ := pj j; exact ih.trans (hf y _ _ (pw j) (pw _) hy)
  rw [← p0, ← pM]; exact key M

variable {μ : Measure X} [IsProbabilityMeasure μ] {cell : T → Q} {w : Weight T μ}
  {Λ Λ' : ι → Finset Q}

/-- The part of a weight outside `G`. -/
def Weight.gap (w : Weight T μ) (G : Set (T → X)) : ℝ :=
  (∫ U, Gᶜ.indicator w.toFun U ∂(Measure.pi fun _ : T => μ)) /
    ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ)

section Gap
variable (w) {G : Set (T → X)}

theorem Weight.gap_nonneg : 0 ≤ w.gap G :=
  div_nonneg (integral_nonneg fun U => Set.indicator_nonneg (fun V _ => w.nonneg V) U) w.pos.le

theorem Weight.gap_le_one (hG : MeasurableSet G) : w.gap G ≤ 1 := by
  refine (div_le_one w.pos).2 (integral_mono (w.integrable_self.indicator hG.compl)
    w.integrable_self fun U => Set.indicator_le_self' (fun _ _ => w.nonneg _) U)

/-- A bound on the core and a weaker one elsewhere. -/
theorem Weight.norm_mean_le_core (hG : MeasurableSet G) {F : (T → X) → ℂ} {a b : ℝ} (ha : 0 ≤ a)
    (h1 : ∀ U ∈ G, 0 < w.toFun U → ‖F U‖ ≤ a) (h2 : ∀ U, 0 < w.toFun U → ‖F U‖ ≤ b) :
    ‖w.mean F‖ ≤ a + b * w.gap G := by
  have i2 := (w.integrable_self.indicator hG.compl).const_mul b
  have e : a + b * w.gap G = (∫ U, (a * w.toFun U + b * Gᶜ.indicator w.toFun U)
      ∂(Measure.pi fun _ : T => μ)) / ∫ U, w.toFun U ∂(Measure.pi fun _ : T => μ) := by
    rw [integral_add (w.integrable_self.const_mul a) i2, integral_const_mul, integral_const_mul,
      add_div, mul_div_assoc, div_self w.pos.ne', mul_one, mul_div_assoc]
    rfl
  rw [e]
  unfold Weight.mean
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg w.pos.le]
  refine div_le_div_of_nonneg_right ?_ w.pos.le
  refine norm_integral_le_of_norm_le ((w.integrable_self.const_mul a).add i2)
    (Filter.Eventually.of_forall fun U => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg U)]
  rcases (w.nonneg U).eq_or_lt with h0 | h0
  · by_cases hU : U ∈ Gᶜ
    · simp [Set.indicator_of_mem hU, ← h0]
    · simp [Set.indicator_of_notMem hU, ← h0]
  · by_cases hU : U ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hU), mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (h1 U hU h0) h0.le
    · rw [Set.indicator_of_mem (Set.mem_compl hU)]
      have := mul_le_mul_of_nonneg_right (h2 U h0) h0.le
      have := mul_nonneg ha h0.le
      linarith

theorem Weight.mean_sub_const {F : (T → X) → ℂ} (hF : F ∈ bounded T X) (c : ℂ) :
    (w.mean fun V => F V - c) = w.mean F - c := by
  have h := w.mean_add hF (G := fun _ => -c) ⟨measurable_const, ‖-c‖, fun _ => le_rfl⟩
  rw [w.mean_const] at h
  rw [sub_eq_add_neg, ← h]
  congr 1

end Gap

/-! ## Iterated heat baths -/

section Iterate
variable (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i))

theorem avg_val (f : Obs w) (U : T → X) : avg (fun i => (s i).map w) f U =
    (Fintype.card ι : ℂ)⁻¹ * ∑ i, (s i).bath μ f.1 U := by
  rw [avg_apply]
  have : ∀ t : Finset ι, (∑ i ∈ t, (s i).map w f : Obs w) U = ∑ i ∈ t, (s i).bath μ f.1 U :=
    fun t => by
      classical
      induction t using Finset.induction_on with
      | empty => rfl
      | insert i t hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; rfl
  rw [← this]; rfl

theorem pow_avg_val (f : Obs w) (k : ℕ) (U : T → X) :
    (avg (fun i => (s i).map w) ^ (k + 1)) f U =
      (Fintype.card ι : ℂ)⁻¹ * ∑ i, (avg (fun i => (s i).map w) ^ k) ((s i).map w f) U := by
  rw [pow_succ, Module.End.mul_apply, avg_apply, map_smul, map_sum]
  have : ∀ t : Finset ι, (∑ i ∈ t, (avg (fun i => (s i).map w) ^ k) ((s i).map w f) : Obs w) U =
      ∑ i ∈ t, (avg (fun i => (s i).map w) ^ k) ((s i).map w f) U := fun t => by
    classical
    induction t using Finset.induction_on with
    | empty => rfl
    | insert i t hi ih => rw [sum_insert hi, sum_insert hi, ← ih]; rfl
  rw [← this]; rfl

theorem Split.bath_le {D D' : Finset Q} {v : (T → X) → ℝ} (s : Split cell v D D') {f : (T → X) → ℂ}
    {b : ℝ} (hb : ∀ U, ‖f U‖ ≤ b) (U : T → X) : ‖s.bath μ f U‖ ≤ b := by
  unfold Split.bath
  split_ifs with h
  · exact hb U
  · have hZ : 0 < s.Z μ U := lt_of_le_of_ne (s.Z_nonneg U) (Ne.symm h)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
    exact s.norm_num_le hb U

theorem Split.bath_congr {D D' : Finset Q} {v v' : (T → X) → ℝ} (s : Split cell v D D')
    (s' : Split cell v' D D') (h : s.inner = s'.inner) (f : (T → X) → ℂ) :
    s.bath μ f = s'.bath μ f := by
  unfold Split.bath Split.Z Split.num; rw [h]

theorem inv_card_mul_le [Nonempty ι] {F : ι → ℂ} {b : ℝ} (h : ∀ i, ‖F i‖ ≤ b) :
    ‖(Fintype.card ι : ℂ)⁻¹ * ∑ i, F i‖ ≤ b := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => h i).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem pow_avg_le [Nonempty ι] (k : ℕ) : ∀ (f : Obs w) {b : ℝ}, (∀ U, ‖f U‖ ≤ b) → ∀ U : T → X,
    ‖(avg (fun i => (s i).map w) ^ k) f U‖ ≤ b := by
  induction k with
  | zero => intro f b hb U; simpa using hb U
  | succ k ih =>
    intro f b hb U
    rw [pow_avg_val]
    exact inv_card_mul_le fun i => ih _ (fun V => (s i).bath_le hb V) U

/-- Heat baths with the same inner factors are the same maps, whatever the weights. -/
theorem pow_avg_congr {w' : Weight T μ} (s' : ∀ i, Split cell w'.toFun (Λ i) (Λ' i))
    (h : ∀ i, (s i).inner = (s' i).inner) (k : ℕ) : ∀ (f : Obs w) (f' : Obs w'),
    (∀ U, f U = f' U) → ∀ U, (avg (fun i => (s i).map w) ^ k) f U =
      (avg (fun i => (s' i).map w') ^ k) f' U := by
  induction k with
  | zero => intro f f' hf U; simpa using hf U
  | succ k ih =>
    intro f f' hf U
    rw [pow_avg_val, pow_avg_val]
    congr 1
    refine sum_congr rfl fun i _ => ih _ _ (fun V => ?_) U
    show (s i).bath μ f.1 V = (s' i).bath μ f'.1 V
    rw [show f.1 = f'.1 from funext hf, (s i).bath_congr (s' i) (h i)]

theorem mean_pow_avg [Nonempty ι] (hsub : ∀ i, Λ i ⊆ Λ' i) (f : Obs w) (m : ℕ) :
    (avg (fun i => (s i).map w) ^ m) (Obs.one w) = Obs.one w ∧
      w.mean ((avg (fun i => (s i).map w) ^ m) f) = w.mean f := by
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have fix1 : avg (fun i => (s i).map w) (Obs.one w) = Obs.one w := by
    rw [avg_apply]; simp only [bath_one s hsub, sum_const, card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  constructor
  · induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Module.End.mul_apply, fix1, ih]
  · rw [← Obs.one_inner, ← Obs.one_inner]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ← loc.avg_sym, fix1, ih]

end Iterate

/-! ## Relaxation on the core -/

/-- The rate per block of the finite-box condition. -/
def rate (ι : Type*) [Fintype ι] (δ : ℝ) : ℝ := Real.exp (-(δ / Fintype.card ι))

section Core
variable [Nonempty ι] (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {δ : ℝ}

theorem osc_iterate_le (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) {b : ℝ}
    (hb : ∀ U, ‖f U‖ ≤ b) (m : ℕ) : ∃ a : Q → ℝ, (∀ z, 0 ≤ a z) ∧
      Osc cell w.toFun ((avg (fun i => (s i).map w) ^ m) f) a ∧
        ∑ z, a z ≤ 2 * b * Fintype.card Q * rate ι δ ^ m := by
  induction m with
  | zero =>
    by_cases hT : Nonempty (T → X)
    · have b0 : 0 ≤ b := (norm_nonneg _).trans (hb hT.some)
      refine ⟨fun _ => 2 * b, fun _ => by positivity, fun y U V _ _ _ => ?_, ?_⟩
      · exact (norm_sub_le (f U) (f V)).trans (by linarith [hb U, hb V])
      · rw [sum_const, card_univ, nsmul_eq_mul, pow_zero]; exact le_of_eq (by ring)
    · exact absurd (by
        by_contra hne
        haveI : IsEmpty (T → X) := not_nonempty_iff.1 hT
        have := w.pos
        rw [integral_of_isEmpty] at this
        exact lt_irrefl _ this) (fun h : False => h)
  | succ m ih =>
    obtain ⟨a, a0, a1, a2⟩ := ih
    obtain ⟨c, c0, c1, c2⟩ := osc_avg s h _ a0 a1
    refine ⟨c, c0, by rw [pow_succ', Module.End.mul_apply]; exact c1, c2.trans ?_⟩
    calc _ ≤ rate ι δ * _ := mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le
      _ = _ := by ring

theorem Linked.sub_le {A : Set (T → X)} {M : ℕ} {U V : T → X} (hl : Linked cell A M U V)
    (hA : ∀ U ∈ A, 0 < w.toFun U) {f : (T → X) → ℂ} {a : Q → ℝ} (ha : ∀ z, 0 ≤ a z)
    (hf : Osc cell w.toFun f a) : ‖f U - f V‖ ≤ M * ∑ z, a z := by
  obtain ⟨path, p0, pM, pw, pj⟩ := hl
  have key : ∀ j : ℕ, ‖f (path 0) - f (path j)‖ ≤ j * ∑ z, a z := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨y, hy⟩ := pj j
      have h1 := hf y _ _ (hA _ (pw j)) (hA _ (pw (j + 1))) hy
      have h2 : a y ≤ ∑ z, a z := single_le_sum (fun z _ => ha z) (mem_univ y)
      calc _ ≤ ‖f (path 0) - f (path j)‖ + ‖f (path j) - f (path (j + 1))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ j * ∑ z, a z + ∑ z, a z := add_le_add ih (h1.trans h2)
        _ = _ := by push_cast; ring
  have := key M
  rwa [p0, pM] at this

/-- The core `G` is measurable and each of its configurations in the support is linked to `o`. -/
structure Core (cell : T → Q) (w : Weight T μ) (G : Set (T → X)) (M : ℕ) (o : T → X) : Prop where
  meas : MeasurableSet G
  link : ∀ U ∈ G, 0 < w.toFun U → Linked cell {U | 0 < w.toFun U} M U o

variable {G : Set (T → X)} {M : ℕ} {o : T → X}

/-- The error of `m` steps on the core. -/
def slack (ι Q : Type*) [Fintype ι] [Fintype Q] (δ : ℝ) (M : ℕ) (b : ℝ) (m : ℕ) : ℝ :=
  M * (2 * b * Fintype.card Q * rate ι δ ^ m)

theorem Core.near (c : Core cell w G M o) (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) {b : ℝ}
    (hb : ∀ U, ‖f U‖ ≤ b) (m : ℕ) {U : T → X} (hU : U ∈ G) (hw : 0 < w.toFun U) :
    ‖(avg (fun i => (s i).map w) ^ m) f U - (avg (fun i => (s i).map w) ^ m) f o‖ ≤
      slack ι Q δ M b m := by
  obtain ⟨a, a0, a1, a2⟩ := osc_iterate_le s h f hb m
  exact ((c.link U hU hw).sub_le (fun _ h => h) a0 a1).trans
    (mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg M))

theorem slack_nonneg {b : ℝ} (hb : 0 ≤ b) (m : ℕ) : 0 ≤ slack ι Q δ M b m := by
  unfold slack rate; positivity

/-- The mean is close to the value at the reference configuration. -/
theorem Core.center (c : Core cell w G M o) (hsub : ∀ i, Λ i ⊆ Λ' i)
    (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ U, ‖f U‖ ≤ b) (m : ℕ) :
    ‖w.mean f - (avg (fun i => (s i).map w) ^ m) f o‖ ≤ slack ι Q δ M b m + 2 * b * w.gap G := by
  rw [← (mean_pow_avg s hsub f m).2, ← w.mean_sub_const ((avg (fun i => (s i).map w) ^ m) f).2]
  refine w.norm_mean_le_core c.meas (slack_nonneg hb0 m) (fun U hU hw => c.near s h f hb m hU hw)
    fun U _ => ?_
  have h1 := pow_avg_le s m f hb U
  have h2 := pow_avg_le s m f hb o
  exact (norm_sub_le _ _).trans (by linarith)

theorem Core.square (c : Core cell w G M o) (hsub : ∀ i, Λ i ⊆ Λ' i)
    (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ U, ‖f U‖ ≤ b) (m : ℕ) :
    ‖(avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w)‖ ^ 2 ≤
      (2 * slack ι Q δ M b m + 2 * b * w.gap G) ^ 2 + (2 * b) ^ 2 * w.gap G := by
  set g := (avg (fun i => (s i).map w) ^ m) f with hg
  have e : (avg (fun i => (s i).map w) ^ m) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w) =
      g - w.mean f • Obs.one w := by
    rw [map_sub, map_smul, (mean_pow_avg s hsub f m).1, Obs.one_inner]
  have ev : ∀ U, (g - w.mean f • Obs.one w : Obs w) U = g U - w.mean f := fun U => by
    show g U - w.mean f * 1 = _
    rw [mul_one]
  have hs := slack_nonneg (ι := ι) (Q := Q) (δ := δ) (M := M) hb0 m
  have hγ := w.gap_nonneg (G := G)
  have hcen := c.center s hsub h f hb0 hb m
  have hmean : ‖w.mean f‖ ≤ b := w.norm_mean_le fun U _ => hb U
  have h1 : ‖((‖g - w.mean f • Obs.one w‖ ^ 2 : ℝ) : ℂ)‖ ≤
      (2 * slack ι Q δ M b m + 2 * b * w.gap G) ^ 2 + (2 * b) ^ 2 * w.gap G := by
    rw [Obs.norm_sq]
    refine w.norm_mean_le_core c.meas (sq_nonneg _) (fun U hU hw => ?_) fun U _ => ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ev]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have h2 := c.near s h f hb m hU hw
      calc ‖g U - w.mean f‖ = ‖(g U - g o) - (w.mean f - g o)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ev]
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      linarith [pow_avg_le s m f hb U]
  rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  rw [e]; exact h1

/-- **Relaxation at a fixed time `k`, free of the sup norm**, if the core is large enough: `l` is a
late time at which the sup norm `b` has been beaten, and the rest of the core must be small then. -/
theorem Core.relax (c : Core cell w G M o) (hsub : ∀ i, Λ i ⊆ Λ' i) (hδ : 0 ≤ δ)
    (h : BlockContracts μ cell w.toFun Λ δ) (f : Obs w) {b : ℝ} (hb1 : 1 ≤ b)
    (hb : ∀ U, ‖f U‖ ≤ b) (k l : ℕ) (hl : 16 * M * b * Fintype.card Q ≤ 2 ^ (l + 1))
    (hγ : 16 * b ^ 2 * w.gap G ≤ (rate ι δ ^ k) ^ (2 * (l + 1))) :
    ‖(avg (fun i => (s i).map w) ^ k) (f - ⟪Obs.one w, f⟫_ℂ • Obs.one w)‖ ≤
      2 * rate ι δ ^ k * max ‖f - ⟪Obs.one w, f⟫_ℂ • Obs.one w‖ 1 := by
  have loc := local_bath cell w Λ Λ' hsub s
  have hρ0 : 0 < rate ι δ := Real.exp_pos _
  have hρ1 : rate ι δ ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  refine norm_le_of_late (l := l) _ loc.avg_sym _ (by positivity) ?_
  have h1 := c.square s hsub h f (zero_le_one.trans hb1) hb (k * (l + 1))
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  set x := (rate ι δ ^ k) ^ (l + 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ hρ0.le hρ1)
  set y : ℝ := 2 ^ (l + 1) with hy
  have hy1 : 1 ≤ y := one_le_pow₀ one_le_two
  set γ := w.gap G with hγdef
  have g0 : 0 ≤ γ := w.gap_nonneg
  have e1 : slack ι Q δ M b (k * (l + 1)) = 2 * M * b * Fintype.card Q * x := by
    unfold slack; rw [pow_mul, hx]; ring
  have e2 : (rate ι δ ^ k) ^ (2 * (l + 1)) = x ^ 2 := by
    rw [hx, ← pow_mul (rate ι δ ^ k) (l + 1) 2, mul_comm (l + 1) 2]
  rw [e2] at hγ
  rw [e1, mul_pow 2 (rate ι δ ^ k) (l + 1), ← hy, ← hx]
  have a1 : 2 * (2 * M * b * Fintype.card Q * x) ≤ y * x / 4 := by
    have := mul_le_mul_of_nonneg_right hl hx0.le
    linarith
  have a2 : 2 * b * γ ≤ y * x / 4 := by
    have h2 : b * γ ≤ b ^ 2 * γ := mul_le_mul_of_nonneg_right (by nlinarith) g0
    have h3 : x ^ 2 ≤ x := by nlinarith
    have h4 : x ≤ y * x := by nlinarith
    linarith
  have a0 : 0 ≤ 2 * (2 * M * b * Fintype.card Q * x) + 2 * b * γ := by positivity
  have a3 : (2 * (2 * M * b * Fintype.card Q * x) + 2 * b * γ) ^ 2 ≤ (y * x / 2) ^ 2 :=
    pow_le_pow_left₀ a0 (by linarith) 2
  have a4 : x ^ 2 ≤ (y * x) ^ 2 := pow_le_pow_left₀ hx0.le (by nlinarith) 2
  nlinarith

/-- **Mixing in mean square with a core.** -/
theorem core_mixing (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (c : Core cell w G M o) (hsub : ∀ i, Λ i ⊆ Λ' i) (hδ : 0 ≤ δ)
    (h : BlockContracts μ cell w.toFun Λ δ) {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {A B : Obs w}
    {YA YB : Finset Q} (hA : A ∈ reads cell w YA) (hB : B ∈ reads cell w YB)
    (h1 : ∀ z ∈ YA, 1 ≤ ψ z) {b : ℝ} (hb1 : 1 ≤ b) (hb : ∀ U, ‖B U‖ ≤ b) (m l : ℕ)
    (hl : 16 * M * b * Fintype.card Q ≤ 2 ^ (l + 1))
    (hγ : 16 * b ^ 2 * w.gap G ≤ Real.exp (-(δ * m)) ^ (2 * (l + 1))) :
    ‖(w.mean fun U => conj (A U) * B U) - conj (w.mean A) * w.mean B‖ ≤
      (3 * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 1) *
        (Real.exp (-(δ * m)) + (∑ z ∈ YB, ψ z) * Real.exp (L * m)) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have er : rate ι δ ^ (Fintype.card ι * m) = Real.exp (-(δ * m)) := by
    unfold rate; rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have d := c.relax s hsub hδ h B hb1 hb (Fintype.card ι * m) l hl (by rw [er]; exact hγ)
  rw [er] at d
  have key := mixing_at (local_bath cell w Λ Λ' hsub s) (bath_one s hsub) hψ hL hstep hA hB h1 _ d
  rw [Obs.inner_one, Obs.one_inner, Obs.inner_eq] at key
  have hS : 0 ≤ ∑ z ∈ YB, ψ z := sum_nonneg fun z _ => hψ z
  have p1 : (1 + L / Fintype.card ι) ^ (Fintype.card ι * m) ≤ Real.exp (L * m) := by
    calc _ ≤ Real.exp (L / Fintype.card ι) ^ (Fintype.card ι * m) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          linarith [Real.add_one_le_exp (L / Fintype.card ι)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have p2 : max ‖B - w.mean B • Obs.one w‖ 1 ≤ 2 * ‖B‖ + 1 := by
    refine max_le ((norm_sub_le _ _).trans ?_) (by linarith [norm_nonneg B])
    rw [norm_smul, Obs.norm_one, mul_one, ← Obs.one_inner]
    have := norm_inner_le_norm (𝕜 := ℂ) (Obs.one w) B
    rw [Obs.norm_one, one_mul] at this
    linarith
  set ρ := Real.exp (-(δ * m)) with hρ
  have hρ0 : 0 < ρ := Real.exp_pos _
  set P := (∑ z ∈ YB, ψ z) * Real.exp (L * m) with hP
  have hP0 : 0 ≤ P := by positivity
  refine key.trans ?_
  have q1 : ‖A‖ * (2 * ρ * max ‖B - w.mean B • Obs.one w‖ 1) ≤ ‖A‖ * (2 * ρ * (2 * ‖B‖ + 1)) := by
    gcongr
  have q2 : 2 * ‖A‖ * ‖B‖ * ((∑ z ∈ YB, ψ z) * (1 + L / Fintype.card ι) ^ (Fintype.card ι * m)) ≤
      2 * ‖A‖ * ‖B‖ * P :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p1 hS) (by positivity)
  have q3 : 2 * ‖A‖ * ‖B‖ ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 := by nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
  have q4 : 2 * ‖A‖ ≤ 1 + ‖A‖ ^ 2 := by nlinarith [sq_nonneg (‖A‖ - 1)]
  have q5 : ‖A‖ * (2 * (2 * ‖B‖ + 1)) ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 1 := by
    nlinarith [sq_nonneg ‖B‖]
  have q6 : 2 * ‖A‖ * ‖B‖ ≤ 3 * (‖A‖ ^ 2 + ‖B‖ ^ 2) + 1 := by nlinarith [sq_nonneg ‖A‖, sq_nonneg ‖B‖]
  have r1 := mul_le_mul_of_nonneg_right q5 hρ0.le
  have r2 := mul_le_mul_of_nonneg_right q6 hP0
  linarith

end Core

/-! ## Two weights with the same local rule -/

section Two
variable [Nonempty ι]

/-- **Finite speed in sup norm.** Iterated heat baths of a bounded local observable take nearly the
same value at two configurations that agree on a large set `Z` of cells. -/
theorem cone_value (hsub : ∀ i, Λ i ⊆ Λ' i) (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) {U V : T → X}
    {Z : Finset Q} (hUV : ∀ e, cell e ∈ Z → U e = V e) {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z)
    (hZ : ∀ z ∉ Z, 1 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {b : ℝ} (hb0 : 0 ≤ b) (k : ℕ) :
    ∀ (Y : Finset Q) (B : Obs w), B ∈ reads cell w Y → (∀ U, ‖B U‖ ≤ b) →
      ‖(avg (fun i => (s i).map w) ^ k) B U - (avg (fun i => (s i).map w) ^ k) B V‖ ≤
        2 * b * (∑ z ∈ Y, ψ z) * (1 + L / Fintype.card ι) ^ k := by
  classical
  have loc := local_bath cell w Λ Λ' hsub s
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero =>
    intro Y B hB hb
    have hS : 0 ≤ ∑ z ∈ Y, ψ z := sum_nonneg fun z _ => hψ z
    rw [pow_zero, pow_zero, mul_one]
    show ‖B U - B V‖ ≤ _
    by_cases hY : Y ⊆ Z
    · rw [hB U V fun e he => hUV e (hY he), sub_self, norm_zero]; positivity
    · obtain ⟨z, hz, hz'⟩ := not_subset.1 hY
      have h1 : 1 ≤ ∑ z ∈ Y, ψ z := (hZ z hz').trans (single_le_sum (fun z _ => hψ z) hz)
      calc _ ≤ 2 * b * 1 := (norm_sub_le _ _).trans (by linarith [hb U, hb V])
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  | succ k ih =>
    intro Y B hB hb
    set Φ := ∑ z ∈ Y, ψ z with hΦ
    have hΦ0 : 0 ≤ Φ := sum_nonneg fun z _ => hψ z
    set n : ℝ := (Fintype.card ι : ℝ) with hndef
    set c := (1 + L / n) ^ k with hc
    have hc0 : 0 ≤ c := by positivity
    let t : ι → ℝ := fun i => if Disjoint Y (Λ i) then 0 else ∑ z' ∈ Λ' i, ψ z'
    have ht : ∑ i, t i ≤ L * Φ := by
      calc ∑ i, t i ≤ ∑ i, ∑ z ∈ Y with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            refine sum_le_sum fun i _ => ?_
            by_cases hd : Disjoint Y (Λ i)
            · simp only [t, if_pos hd]
              exact sum_nonneg fun _ _ => sum_nonneg fun z _ => hψ z
            · simp only [t, if_neg hd]
              obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
              exact single_le_sum (f := fun _ => ∑ z' ∈ Λ' i, ψ z')
                (fun _ _ => sum_nonneg fun z _ => hψ z) (mem_filter.2 ⟨hz1, hz2⟩)
        _ = ∑ z ∈ Y, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' := by
            simp_rw [sum_filter]; exact sum_comm
        _ ≤ ∑ z ∈ Y, L * ψ z := sum_le_sum fun z _ => hstep z
        _ = _ := by rw [hΦ, mul_sum]
    have term : ∀ i, ‖(avg (fun i => (s i).map w) ^ k) ((s i).map w B) U -
        (avg (fun i => (s i).map w) ^ k) ((s i).map w B) V‖ ≤ 2 * b * (Φ + t i) * c := fun i => by
      by_cases hd : Disjoint Y (Λ i)
      · rw [loc.fix i Y B hB hd]
        simp only [t, if_pos hd, add_zero]
        exact ih Y B hB hb
      · refine (ih _ _ (loc.grow i Y B hB) fun W => (s i).bath_le hb W).trans ?_
        have a2 : ∑ z ∈ Y ∪ Λ' i, ψ z ≤ Φ + t i := by
          simp only [t, if_neg hd]
          rw [hΦ, ← sum_union_inter]
          exact le_add_of_nonneg_right (sum_nonneg fun z _ => hψ z)
        gcongr
    rw [pow_avg_val, pow_avg_val, ← mul_sub, ← sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, inv_mul_le_iff₀ hn]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => term i).trans ?_)
    rw [← sum_mul, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hndef]
    calc 2 * b * (n * Φ + ∑ i, t i) * c ≤ 2 * b * (n * Φ + L * Φ) * c := by gcongr
      _ = _ := by rw [pow_succ, ← hc]; field_simp

variable {w' : Weight T μ} {G : Set (T → X)} {M : ℕ} {o o' : T → X} {δ : ℝ}

/-- **Means of bounded local observables agree** between two weights with the same local rule whose
reference configurations agree on `Z`. -/
theorem means_agree (c : Core cell w G M o) (c' : Core cell w' G M o') (hsub : ∀ i, Λ i ⊆ Λ' i)
    (s : ∀ i, Split cell w.toFun (Λ i) (Λ' i)) (s' : ∀ i, Split cell w'.toFun (Λ i) (Λ' i))
    (hs : ∀ i, (s i).inner = (s' i).inner) (h : BlockContracts μ cell w.toFun Λ δ)
    (h' : BlockContracts μ cell w'.toFun Λ δ) {Z : Finset Q} (hZo : ∀ e, cell e ∈ Z → o e = o' e)
    {ψ : Q → ℝ} (hψ : ∀ z, 0 ≤ ψ z) (hZ : ∀ z ∉ Z, 1 ≤ ψ z) {L : ℝ} (hL : 0 ≤ L)
    (hstep : ∀ z, ∑ i with z ∈ Λ i, ∑ z' ∈ Λ' i, ψ z' ≤ L * ψ z) {H : (T → X) → ℂ}
    (hm : Measurable H) (hH : ∀ U, ‖H U‖ ≤ 1) {Y : Finset Q}
    (hY : ∀ U V : T → X, (∀ e, cell e ∈ Y → U e = V e) → H U = H V) (m : ℕ) :
    ‖w.mean H - w'.mean H‖ ≤ 4 * M * Fintype.card Q * Real.exp (-(δ * m)) +
      2 * (w.gap G + w'.gap G) + 2 * (∑ z ∈ Y, ψ z) * Real.exp (L * m) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let f : Obs w := ⟨H, hm, 1, hH⟩
  let f' : Obs w' := ⟨H, hm, 1, hH⟩
  set k := Fintype.card ι * m with hk
  have er : slack ι Q δ M 1 k = 2 * M * Fintype.card Q * Real.exp (-(δ * m)) := by
    have : rate ι δ ^ k = Real.exp (-(δ * m)) := by
      unfold rate; rw [← Real.exp_nat_mul]; congr 1; rw [hk]; push_cast; field_simp
    unfold slack; rw [this]; ring
  have a1 := c.center s hsub h f zero_le_one hH k
  have a2 := c'.center s' hsub h' f' zero_le_one hH k
  have a3 := cone_value hsub s hZo hψ hZ hL hstep zero_le_one k Y f hY hH
  rw [pow_avg_congr s s' hs k f f' (fun _ => rfl) o'] at a3
  rw [er] at a1 a2
  have p1 : (1 + L / Fintype.card ι) ^ k ≤ Real.exp (L * m) := by
    calc _ ≤ Real.exp (L / Fintype.card ι) ^ (Fintype.card ι * m) := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          linarith [Real.add_one_le_exp (L / Fintype.card ι)]
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  have hS : 0 ≤ ∑ z ∈ Y, ψ z := sum_nonneg fun z _ => hψ z
  have a4 : 2 * 1 * (∑ z ∈ Y, ψ z) * (1 + L / Fintype.card ι) ^ k ≤
      2 * (∑ z ∈ Y, ψ z) * Real.exp (L * m) := by
    rw [mul_one]; gcongr
  set x := (avg (fun i => (s i).map w) ^ k) f o
  set x' := (avg (fun i => (s' i).map w') ^ k) f' o'
  calc ‖w.mean H - w'.mean H‖ = ‖(w.mean f - x) + (x - x') - (w'.mean f' - x')‖ := by
        congr 1; show w.mean H - w'.mean H = (w.mean H - x) + (x - x') - (w'.mean H - x'); ring
    _ ≤ ‖w.mean f - x‖ + ‖x - x'‖ + ‖w'.mean f' - x'‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ _ := by linarith

/-- **From bounded observables to mean squares.** The sup norm of `F` does not appear. -/
theorem meanSq_agree {Y : Finset Q} {τ : ℝ} (hτ : 0 < τ)
    (agree : ∀ H : (T → X) → ℂ, Measurable H → (∀ U, ‖H U‖ ≤ 1) →
      (∀ U V : T → X, (∀ e, cell e ∈ Y → U e = V e) → H U = H V) → ‖w.mean H - w'.mean H‖ ≤ τ)
    (F : Obs w) (F' : Obs w') (hF : ∀ U, F U = F' U) (hY : F ∈ reads cell w Y) :
    ‖w.mean F - w'.mean F'‖ ^ 2 ≤ 4 * τ * (‖F‖ ^ 2 + ‖F'‖ ^ 2) := by
  classical
  have hFF : F'.1 = F.1 := (funext hF).symm
  have trunc : ∀ t : ℝ, 0 < t → ‖w.mean F - w'.mean F'‖ ≤ t * τ + (‖F‖ ^ 2 + ‖F'‖ ^ 2) / t := by
    intro t ht
    let H : (T → X) → ℂ := fun U => if ‖F U‖ ≤ t then (t : ℂ)⁻¹ * F U else 0
    have hFm : Measurable F.1 := F.2.1
    have hm : Measurable H := Measurable.ite (measurableSet_le hFm.norm measurable_const)
      (hFm.const_mul _) measurable_const
    have hb : ∀ U, ‖H U‖ ≤ 1 := fun U => by
      by_cases hU : ‖F U‖ ≤ t
      · simp only [H, if_pos hU, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
        rw [inv_mul_le_iff₀ ht, mul_one]; exact hU
      · simp only [H, if_neg hU, norm_zero, zero_le_one]
    have hR : ∀ U V : T → X, (∀ e, cell e ∈ Y → U e = V e) → H U = H V := fun U V hUV => by
      simp only [H, hY U V hUV]
    have cut : ∀ (v : Weight T μ) (K : Obs v), K.1 = F.1 →
        ‖v.mean K - (t : ℂ) * v.mean H‖ ≤ ‖K‖ ^ 2 / t := fun v K hK => by
      have e1 : v.mean K - (t : ℂ) * v.mean H = v.mean fun U => K U - (t : ℂ) * H U := by
        have h1 := v.mean_add K.2 (G := fun U => (-(t : ℂ)) * H U)
          ((bounded T X).smul_mem (-(t : ℂ)) ⟨hm, 1, hb⟩)
        rw [v.mean_smul] at h1
        rw [sub_eq_add_neg, ← neg_mul, ← h1]
        congr 1; funext U; ring
      have e2 : ((‖K‖ ^ 2 / t : ℝ) : ℂ) = v.mean fun U => ((‖K U‖ ^ 2 / t : ℝ) : ℂ) := by
        have h1 : (v.mean fun U => ((‖K U‖ ^ 2 / t : ℝ) : ℂ)) =
            (t : ℂ)⁻¹ * v.mean fun U => ((‖K U‖ ^ 2 : ℝ) : ℂ) := by
          rw [← v.mean_smul]; congr 1; funext U; push_cast; ring
        rw [h1, ← Obs.norm_sq]; push_cast; ring
      have e3 : ‖K‖ ^ 2 / t = (∫ U, ‖K U‖ ^ 2 / t * v.toFun U ∂(Measure.pi fun _ : T => μ)) /
          ∫ U, v.toFun U ∂(Measure.pi fun _ : T => μ) := by
        have h1 := e2
        unfold Weight.mean at h1
        rw [show (∫ U, ((‖K U‖ ^ 2 / t : ℝ) : ℂ) * (v.toFun U : ℂ) ∂(Measure.pi fun _ : T => μ)) =
          ((∫ U, ‖K U‖ ^ 2 / t * v.toFun U ∂(Measure.pi fun _ : T => μ) : ℝ) : ℂ) by
            rw [← integral_complex_ofReal]; congr 1; funext U; push_cast; rfl] at h1
        exact_mod_cast h1
      have int : Integrable (fun U => ‖K U‖ ^ 2 / t * v.toFun U) (Measure.pi fun _ : T => μ) := by
        obtain ⟨hKm, C, hC⟩ := K.2
        obtain ⟨M', hM'⟩ := v.bdd
        refine Integrable.of_bound (((hKm.norm.pow_const 2).div_const t).mul
          v.meas).aestronglyMeasurable (C ^ 2 / t * M') (Filter.Eventually.of_forall fun U => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (v.nonneg U))]
        have h2 : ‖K U‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC U) 2
        exact mul_le_mul (div_le_div_of_nonneg_right h2 ht.le) (hM' U) (v.nonneg U) (by positivity)
      rw [e1, e3]
      unfold Weight.mean
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg v.pos.le]
      refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le int
        (Filter.Eventually.of_forall fun U => ?_)) v.pos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (v.nonneg U)]
      refine mul_le_mul_of_nonneg_right ?_ (v.nonneg U)
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
      have main : ‖F.1 U - (t : ℂ) * H U‖ ≤ ‖F.1 U‖ ^ 2 / t := by
        by_cases hU : ‖F.1 U‖ ≤ t
        · have : H U = (t : ℂ)⁻¹ * F.1 U := if_pos hU
          rw [this, mul_inv_cancel_left₀ htc, sub_self, norm_zero]; positivity
        · have : H U = 0 := if_neg hU
          rw [this, mul_zero, sub_zero, le_div_iff₀ ht, sq]
          exact mul_le_mul_of_nonneg_left (not_le.1 hU).le (norm_nonneg _)
      rw [← hK] at main
      exact main
    have c1 := cut w F rfl
    have c2 := cut w' F' hFF
    have c3 := agree H hm hb hR
    calc ‖w.mean F - w'.mean F'‖ = ‖(w.mean F - (t : ℂ) * w.mean H) +
          (t : ℂ) * (w.mean H - w'.mean H) - (w'.mean F' - (t : ℂ) * w'.mean H)‖ := by
          congr 1; ring
      _ ≤ ‖w.mean F - (t : ℂ) * w.mean H‖ + ‖(t : ℂ) * (w.mean H - w'.mean H)‖ +
          ‖w'.mean F' - (t : ℂ) * w'.mean H‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ ‖F‖ ^ 2 / t + t * τ + ‖F'‖ ^ 2 / t := by
          refine add_le_add (add_le_add c1 ?_) c2
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact mul_le_mul_of_nonneg_left c3 ht.le
      _ = _ := by ring
  set Δ := ‖w.mean F - w'.mean F'‖ with hΔ
  rcases (norm_nonneg (w.mean F - w'.mean F')).eq_or_lt with h0 | h0
  · rw [hΔ, ← h0, zero_pow two_ne_zero]
    exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · have h1 := trunc (Δ / (2 * τ)) (by positivity)
    have h2 : Δ / (2 * τ) * τ = Δ / 2 := by field_simp
    rw [h2, div_div_eq_mul_div] at h1
    have h3 : Δ / 2 ≤ (‖F‖ ^ 2 + ‖F'‖ ^ 2) * (2 * τ) / Δ := by linarith
    rw [le_div_iff₀ h0] at h3
    nlinarith

end Two

end YangMills.LocalBox

#print axioms YangMills.LocalBox.core_mixing
#print axioms YangMills.LocalBox.means_agree
#print axioms YangMills.LocalBox.meanSq_agree
