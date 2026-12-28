import YangMills.TrackPF.GaussCS

/-!
# Track PF: Gaussian domination on a ring

`P l x y` is the kernel of a chain whose bonds carry the shifts in the list `l`; `tr l` closes it to
a ring. `tr_le`: on a ring of even length `2m ≥ 4` no shifts increase the weight.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open MeasureTheory ProbabilityTheory

namespace YangMills.TrackPF

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (β : ℝ) (φ : X → V)

/-- One bond with shift `h`. -/
def kb (h : V) (x y : X) : ℝ := gk β (φ x - φ y - h)

/-- The chain kernel. Only nonempty lists matter. -/
def P : List V → X → X → ℝ
  | [] => fun _ _ => 0
  | [c] => kb β φ c
  | c :: h :: l => fun x y => ∫ z, kb β φ c x z * P (h :: l) z y ∂ν

/-- The ring. -/
def tr (l : List V) : ℝ := ∫ x, P ν β φ l x x ∂ν

/-- A bound for all chain kernels of a given length. -/
def Mb (n : ℕ) : ℝ := (1 + ν.real Set.univ) ^ n

variable {ν β φ}

theorem Mb_pos (n : ℕ) : 0 < Mb ν n := by unfold Mb; positivity

theorem P_cons {l : List V} (hl : l ≠ []) (c : V) (x y : X) :
    P ν β φ (c :: l) x y = ∫ z, kb β φ c x z * P ν β φ l z y ∂ν := by
  obtain ⟨h, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  rfl

theorem kb_nonneg (h : V) (x y : X) : 0 ≤ kb β φ h x y := (gk_pos _ _).le

theorem kb_le_one (hβ : 0 ≤ β) (h : V) (x y : X) : kb β φ h x y ≤ 1 := gk_le_one hβ _

theorem kb_neg (h : V) (x y : X) : kb β φ (-h) x y = kb β φ h y x := by
  unfold kb; rw [← gk_neg]; congr 1; abel

theorem measurable_kb (hφ : Measurable φ) (h : V) :
    Measurable (Function.uncurry (kb β φ h)) := by
  unfold kb Function.uncurry
  exact (measurable_gk β).comp (by fun_prop)

theorem P_nonneg (l : List V) (x y : X) : 0 ≤ P ν β φ l x y := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons c l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact kb_nonneg _ _ _
    · rw [P_cons hl]; exact integral_nonneg fun z => mul_nonneg (kb_nonneg _ _ _) (ih z)

theorem P_le (hβ : 0 ≤ β) (l : List V) (x y : X) : P ν β φ l x y ≤ Mb ν l.length := by
  induction l generalizing x with
  | nil => exact (Mb_pos _).le
  | cons c l ih =>
    have h1 : (1 : ℝ) ≤ 1 + ν.real Set.univ := le_add_of_nonneg_right measureReal_nonneg
    rcases eq_or_ne l [] with rfl | hl
    · exact (kb_le_one hβ _ _ _).trans (by simp [Mb])
    · rw [P_cons hl]
      have hM := Mb_pos (ν := ν) l.length
      have h2 : ‖∫ z, kb β φ c x z * P ν β φ l z y ∂ν‖ ≤ Mb ν l.length * ν.real Set.univ := by
        refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (kb_nonneg _ _ _) (P_nonneg _ _ _))]
        calc _ ≤ 1 * Mb ν l.length :=
              mul_le_mul (kb_le_one hβ _ _ _) (ih z) (P_nonneg _ _ _) zero_le_one
          _ = _ := one_mul _
      refine (Real.le_norm_self _).trans (h2.trans ?_)
      simp only [Mb, List.length_cons, pow_succ] at hM ⊢
      nlinarith

theorem abs_P_le (hβ : 0 ≤ β) (l : List V) (x y : X) : |P ν β φ l x y| ≤ Mb ν l.length := by
  rw [abs_of_nonneg (P_nonneg _ _ _)]; exact P_le hβ _ _ _

theorem measurable_P (hφ : Measurable φ) (l : List V) :
    Measurable (Function.uncurry (P ν β φ l)) := by
  induction l with
  | nil => exact measurable_const
  | cons c l ih =>
    rcases eq_or_ne l [] with rfl | hl
    · exact measurable_kb hφ c
    · have h : Function.uncurry (P ν β φ (c :: l)) =
          fun w : X × X => ∫ z, kb β φ c w.1 z * P ν β φ l z w.2 ∂ν := by
        funext w; exact P_cons hl c _ _
      rw [h]
      have m : Measurable (fun w : (X × X) × X => kb β φ c w.1.1 w.2 * P ν β φ l w.2 w.1.2) :=
        ((measurable_kb hφ c).comp (f := fun w : (X × X) × X => (w.1.1, w.2)) (by fun_prop)).mul
          (ih.comp (f := fun w : (X × X) × X => (w.2, w.1.2)) (by fun_prop))
      exact (m.stronglyMeasurable.integral_prod_right (ν := ν)).measurable

theorem mP (hφ : Measurable φ) (l : List V) {Y : Type*} [MeasurableSpace Y] {f g : Y → X}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun y => P ν β φ l (f y) (g y) :=
  (measurable_P hφ l).comp (hf.prodMk hg)

/-- Concatenation of chains. -/
theorem P_append (hβ : 0 ≤ β) (hφ : Measurable φ) {l l' : List V} (hl : l ≠ []) (hl' : l' ≠ [])
    (x y : X) : P ν β φ (l ++ l') x y = ∫ z, P ν β φ l x z * P ν β φ l' z y ∂ν := by
  induction l generalizing x with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    rcases eq_or_ne l [] with rfl | hl2
    · exact P_cons hl' c x y
    · rw [List.cons_append, P_cons (by simp [hl2])]
      simp_rw [ih hl2, P_cons hl2, ← integral_const_mul, ← integral_mul_const]
      rw [integral_integral_swap]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only []; ring)
      · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
          (1 * (Mb ν l.length * Mb ν l'.length)) (Filter.Eventually.of_forall fun w => ?_)
        · exact (mP (ν := ν) (β := β) hφ [c] measurable_const measurable_fst).mul
            ((mP hφ l measurable_fst measurable_snd).mul (mP hφ l' measurable_snd measurable_const))
        · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
          refine mul_le_mul ?_ (mul_le_mul (abs_P_le hβ _ _ _) (abs_P_le hβ _ _ _) (abs_nonneg _)
            (Mb_pos _).le) (by positivity) zero_le_one
          rw [abs_of_nonneg (kb_nonneg _ _ _)]; exact kb_le_one hβ _ _ _

/-- The chain run backwards. -/
def rv (l : List V) : List V := (l.map Neg.neg).reverse

theorem rv_ne {l : List V} (h : l ≠ []) : rv l ≠ [] := by simpa [rv] using h

@[simp] theorem length_rv (l : List V) : (rv l).length = l.length := by simp [rv]

theorem P_rv (hβ : 0 ≤ β) (hφ : Measurable φ) {l : List V} (hl : l ≠ []) (x y : X) :
    P ν β φ (rv l) x y = P ν β φ l y x := by
  induction l generalizing y with
  | nil => exact absurd rfl hl
  | cons c l ih =>
    rcases eq_or_ne l [] with rfl | hl2
    · exact kb_neg c x y
    · have : rv (c :: l) = rv l ++ [-c] := by simp [rv]
      rw [this, P_append hβ hφ (rv_ne hl2) (by simp), P_cons hl2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only []
      rw [ih hl2, mul_comm]
      congr 1
      exact kb_neg c z y

theorem tr_nonneg (l : List V) : 0 ≤ tr ν β φ l := integral_nonneg fun _ => P_nonneg _ _ _

theorem tr_le_bound (hβ : 0 ≤ β) (l : List V) :
    tr ν β φ l ≤ Mb ν l.length * ν.real Set.univ :=
  (Real.le_norm_self _).trans (norm_integral_le_of_norm_le_const
    (Filter.Eventually.of_forall fun x => abs_P_le hβ l x x))

/-- The ring may be cut anywhere. -/
theorem tr_comm (hβ : 0 ≤ β) (hφ : Measurable φ) (l l' : List V) :
    tr ν β φ (l ++ l') = tr ν β φ (l' ++ l) := by
  rcases eq_or_ne l [] with rfl | hl
  · simp
  rcases eq_or_ne l' [] with rfl | hl'
  · simp
  unfold tr
  simp_rw [P_append hβ hφ hl hl', P_append hβ hφ hl' hl]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)
  · refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_)
      (Mb ν l.length * Mb ν l'.length) (Filter.Eventually.of_forall fun w => ?_)
    · exact (mP hφ l measurable_fst measurable_snd).mul (mP hφ l' measurable_snd measurable_fst)
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_P_le hβ _ _ _) (abs_P_le hβ _ _ _) (abs_nonneg _) (Mb_pos _).le

/-- The pair of end points as a vector of a Euclidean space. -/
def pr2 (u v : V) : WithLp 2 (V × V) := WithLp.toLp 2 (u, v)

theorem gk_pr2 (u v u' v' : V) :
    gk β (pr2 u v - pr2 u' v') = gk β (u - u') * gk β (v - v') := by
  unfold gk pr2
  rw [← Real.exp_add, WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  change -(β / 2) * (‖u - u'‖ ^ 2 + ‖v - v'‖ ^ 2) = _
  ring

instance : MeasurableSpace (WithLp 2 (V × V)) := borel _
instance : BorelSpace (WithLp 2 (V × V)) := ⟨rfl⟩

theorem measurable_pr2 {Y : Type*} [MeasurableSpace Y] {f g : Y → V} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun y => pr2 (f y) (g y) :=
  (WithLp.prod_continuous_toLp 2 V V).measurable.comp (hf.prodMk hg)

/-- The ring made of a chain and its mirror image, with no shift on the two joining bonds. -/
def dbl (l : List V) : List V := (0 : V) :: l ++ (0 : V) :: rv l

theorem length_dbl (l : List V) : (dbl l).length = 2 * (l.length + 1) := by
  simp [dbl]; ring

theorem tr_four (hβ : 0 ≤ β) (hφ : Measurable φ) {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (c c' : V) : tr ν β φ (c :: a ++ c' :: b) =
      ∫ w : (X × X) × (X × X), P ν β φ a w.1.1 w.1.2 * P ν β φ b w.2.2 w.2.1 *
        (kb β φ c w.2.1 w.1.1 * kb β φ c' w.1.2 w.2.2) ∂((ν.prod ν).prod (ν.prod ν)) := by
  -- w = ((x, y), (u, v)): u -c→ x -a→ y -c'→ v -b→ u
  have bd : ∀ x y u v : X, |P ν β φ a x y * P ν β φ b v u * (kb β φ c u x * kb β φ c' y v)|
      ≤ Mb ν a.length * Mb ν b.length := by
    intro x y u v
    rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (kb_nonneg c u x) (kb_nonneg c' y v))]
    have h1 := mul_le_mul (abs_P_le (ν := ν) (φ := φ) hβ a x y)
      (abs_P_le (ν := ν) (φ := φ) hβ b v u) (abs_nonneg _) (Mb_pos _).le
    have h2 := mul_le_mul (kb_le_one (φ := φ) hβ c u x) (kb_le_one (φ := φ) hβ c' y v)
      (kb_nonneg _ _ _) zero_le_one
    calc _ ≤ (Mb ν a.length * Mb ν b.length) * (1 * 1) :=
          mul_le_mul h1 h2 (mul_nonneg (kb_nonneg _ _ _) (kb_nonneg _ _ _))
            (mul_pos (Mb_pos _) (Mb_pos _)).le
      _ = _ := by ring
  have ms : ∀ {Y : Type _} [MeasurableSpace Y] {f1 f2 f3 f4 : Y → X}, Measurable f1 →
      Measurable f2 → Measurable f3 → Measurable f4 → Measurable fun t =>
        P ν β φ a (f1 t) (f2 t) * P ν β φ b (f4 t) (f3 t) *
          (kb β φ c (f3 t) (f1 t) * kb β φ c' (f2 t) (f4 t)) := by
    intro Y _ f1 f2 f3 f4 h1 h2 h3 h4
    exact ((mP hφ a h1 h2).mul (mP hφ b h4 h3)).mul
      ((mP (ν := ν) (β := β) hφ [c] h3 h1).mul (mP (ν := ν) (β := β) hφ [c'] h2 h4))
  have int : ∀ {Y : Type _} [MeasurableSpace Y] {ρ : Measure Y} [IsFiniteMeasure ρ]
      {f1 f2 f3 f4 : Y → X}, Measurable f1 →
      Measurable f2 → Measurable f3 → Measurable f4 → Integrable (fun t =>
        P ν β φ a (f1 t) (f2 t) * P ν β φ b (f4 t) (f3 t) *
          (kb β φ c (f3 t) (f1 t) * kb β φ c' (f2 t) (f4 t))) ρ := by
    intro Y _ ρ _ f1 f2 f3 f4 h1 h2 h3 h4
    exact Integrable.of_bound (ms h1 h2 h3 h4).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun t => bd _ _ _ _)
  rw [integral_prod_symm _ (int (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))]
  rw [integral_prod _ (Integrable.integral_prod_right
    (int (ρ := (ν.prod ν).prod (ν.prod ν)) (f1 := fun w => w.1.1) (f2 := fun w => w.1.2)
      (f3 := fun w => w.2.1) (f4 := fun w => w.2.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)))]
  unfold tr
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only []
  rw [P_append hβ hφ (by simp) (by simp)]
  -- ∫ y, P (c :: a) u y * P (c' :: b) y u
  have e1 : ∀ y, P ν β φ (c :: a) u y * P ν β φ (c' :: b) y u
      = ∫ v, ∫ x, P ν β φ a x y * P ν β φ b v u * (kb β φ c u x * kb β φ c' y v) ∂ν ∂ν := by
    intro y
    rw [P_cons ha, P_cons hb, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only []
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only []; ring)
  simp_rw [e1]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only []
    rw [integral_prod_symm _ (int (f1 := fun w : X × X => w.1) (f2 := fun w => w.2)
      (f3 := fun _ => u) (f4 := fun _ => v) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop))]
  · have := (int (ρ := (ν.prod ν).prod ν) (f1 := fun w => w.2) (f2 := fun w => w.1.1)
      (f3 := fun _ => u) (f4 := fun w => w.1.2) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).integral_prod_left
    exact this

/-- **Reflection.** Cut the ring at the bonds `c`, `c'` and double each half. -/
theorem tr_sq_le (hβ : 0 ≤ β) (hφ : Measurable φ) {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (c c' : V) : tr ν β φ (c :: a ++ c' :: b) ^ 2 ≤ tr ν β φ (dbl a) * tr ν β φ (dbl b) := by
  have h1 : tr ν β φ (c :: a ++ c' :: b) = gform β (ν.prod ν) (ν.prod ν)
      (fun w => pr2 (φ w.1) (φ w.2)) (fun w => pr2 (φ w.1 - c) (φ w.2 + c'))
      (fun w => P ν β φ a w.1 w.2) (fun w => P ν β φ b w.2 w.1) := by
    rw [tr_four hβ hφ ha hb]
    unfold gform
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [gk_pr2]
    congr 1
    unfold kb
    rw [← gk_neg β (φ w.2.1 - φ w.1.1 - c)]
    congr 2 <;> abel
  have h2 : tr ν β φ (dbl a) = gform β (ν.prod ν) (ν.prod ν)
      (fun w => pr2 (φ w.1) (φ w.2)) (fun w => pr2 (φ w.1) (φ w.2))
      (fun w => P ν β φ a w.1 w.2) (fun w => P ν β φ a w.1 w.2) := by
    unfold dbl
    rw [tr_four hβ hφ ha (rv_ne ha)]
    unfold gform
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [gk_pr2, P_rv hβ hφ ha]
    congr 1
    unfold kb
    rw [← gk_neg β (φ w.2.1 - φ w.1.1 - 0)]
    congr 2 <;> abel
  have h3 : tr ν β φ (dbl b) = gform β (ν.prod ν) (ν.prod ν)
      (fun w => pr2 (φ w.1 - c) (φ w.2 + c')) (fun w => pr2 (φ w.1 - c) (φ w.2 + c'))
      (fun w => P ν β φ b w.2 w.1) (fun w => P ν β φ b w.2 w.1) := by
    unfold dbl
    rw [tr_four hβ hφ hb (rv_ne hb)]
    unfold gform
    -- swap the two end points of each half
    have e : MeasurePreserving (fun w : (X × X) × (X × X) => (w.1.swap, w.2.swap))
        ((ν.prod ν).prod (ν.prod ν)) ((ν.prod ν).prod (ν.prod ν)) :=
      (Measure.measurePreserving_swap).prod (Measure.measurePreserving_swap)
    rw [← (e.integral_comp' (f := MeasurableEquiv.prodCongr MeasurableEquiv.prodComm
      MeasurableEquiv.prodComm))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [gk_pr2, P_rv hβ hφ hb]
    simp only [MeasurableEquiv.prodCongr, MeasurableEquiv.prodComm, MeasurableEquiv.coe_mk,
      Equiv.prodCongr_apply, Prod.map, Equiv.prodComm_apply, Prod.swap]
    rw [mul_comm (gk β _) (gk β _)]
    congr 1
    unfold kb
    rw [← gk_neg β (φ w.2.2 - φ w.1.2 - 0)]
    congr 2 <;> abel
  rw [h1, h2, h3]
  exact gform_sq_le hβ (measurable_pr2 (by fun_prop) (by fun_prop))
    (measurable_pr2 (by fun_prop) (by fun_prop)) (mP hφ a measurable_fst measurable_snd)
    (mP hφ b measurable_snd measurable_fst) (fun w => abs_P_le hβ a _ _)
    (fun w => abs_P_le hβ b _ _)

/-- All shifts zero. -/
def zs (n : ℕ) : List V := List.replicate n 0

theorem rv_zs (n : ℕ) : rv (zs n : List V) = zs n := by simp [rv, zs]

/-- From a run of `r` zeros next to the cut to a longer one. -/
theorem run_step (hβ : 0 ≤ β) (hφ : Measurable φ) {m : ℕ} {M : ℝ}
    (hM : ∀ l : List V, l.length = 2 * (m + 1) → tr ν β φ l ≤ M) (r : ℕ) (hr : r < m)
    (u : List V) (hu : u.length = m - r) :
    ∃ u' : List V, u'.length = m - (r + 1) ∧
      tr ν β φ (dbl (u ++ zs r)) ^ 2 ≤ tr ν β φ (dbl (u' ++ zs (r + 1))) * M := by
  have hu0 : u ≠ [] := by intro h; rw [h] at hu; simp at hu; omega
  obtain ⟨u₀, c, rfl⟩ : ∃ u₀ c, u = u₀ ++ [c] := ⟨u.dropLast, u.getLast hu0,
    (List.dropLast_append_getLast hu0).symm⟩
  have hu₀ : u₀.length = m - r - 1 := by simp at hu; omega
  -- the ring is `0, u₀, c, 0^r, 0, 0^r, -c, rv u₀`; the `m` bonds before `-c`
  let w : List V := u₀ ++ c :: zs r
  have hw : u₀ ++ [c] ++ zs r = w := by simp [w]
  have e : dbl (u₀ ++ [c] ++ zs r) = (0 : V) :: w ++ ((zs (r + 1)) ++ (-c) :: rv u₀) := by
    simp only [dbl, w]
    simp [rv, zs, List.replicate_succ, List.map_append]
  have hwl : w.length = m := by simp [w, zs]; omega
  -- split `w` so that the last part and the zeros have length `m`
  let d := w.drop (r + 1)
  let t := w.take (r + 1)
  have hd : d.length = m - (r + 1) := by simp [d, hwl]
  have ht : t.length = r + 1 := by simp [t, hwl]; omega
  have hwt : t ++ d = w := List.take_append_drop _ _
  -- `0 :: t` starts with some bond `x`, then the rest
  refine ⟨d, hd, ?_⟩
  have ha0 : d ++ zs (r + 1) ≠ ([] : List V) := by simp [zs]
  obtain ⟨x, t', ht'⟩ : ∃ x t', (0 : V) :: t = t' ++ [x] :=
    ⟨((0 : V) :: t).getLast (by simp), ((0 : V) :: t).dropLast,
      (List.dropLast_append_getLast (by simp)).symm⟩
  have ht'l : t'.length = r + 1 := by
    have := congrArg List.length ht'; simp [ht] at this; omega
  have e2 : tr ν β φ (dbl (u₀ ++ [c] ++ zs r))
      = tr ν β φ (x :: (d ++ zs (r + 1)) ++ (-c) :: (rv u₀ ++ t')) := by
    have h1 : dbl (u₀ ++ [c] ++ zs r) = t' ++ (x :: (d ++ zs (r + 1)) ++ (-c) :: rv u₀) := by
      rw [e, ← hwt]
      have : (0 : V) :: (t ++ d) = t' ++ [x] ++ d := by rw [← ht']; simp
      simp [this]
    rw [h1, tr_comm hβ hφ]
    congr 1; simp
  rw [e2]
  have hb0 : rv u₀ ++ t' ≠ ([] : List V) := by
    intro h; have := congrArg List.length h; simp [ht'l] at this
  refine (tr_sq_le hβ hφ ha0 hb0 _ _).trans ?_
  refine mul_le_mul_of_nonneg_left (hM _ ?_) (tr_nonneg _)
  rw [length_dbl]; simp [hu₀, ht'l]; omega

theorem run_all (hβ : 0 ≤ β) (hφ : Measurable φ) {m : ℕ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l : List V, l.length = 2 * (m + 1) → tr ν β φ l ≤ M) (s : ℕ) :
    ∀ r, r + s = m → ∃ e : ℕ, ∀ u : List V, u.length = s →
      tr ν β φ (dbl (u ++ zs r)) ^ (e + 1) ≤ tr ν β φ (zs (2 * (m + 1)) : List V) * M ^ e := by
  induction s with
  | zero =>
    intro r hr
    refine ⟨0, fun u hu => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 hu
    have : dbl ([] ++ zs r) = (zs (2 * (m + 1)) : List V) := by
      have hr' : r = m := by omega
      subst hr'
      simp only [dbl, List.nil_append, rv_zs]
      simp only [zs, ← List.replicate_succ, List.replicate_append_replicate]
      congr 1; ring
    rw [this]; simp
  | succ s ih =>
    intro r hr
    obtain ⟨e, he⟩ := ih (r + 1) (by omega)
    refine ⟨2 * e + 1, fun u hu => ?_⟩
    obtain ⟨u', hu', h⟩ := run_step hβ hφ hM r (by omega) u (by omega)
    have h2 := he u' (by omega)
    calc tr ν β φ (dbl (u ++ zs r)) ^ (2 * e + 1 + 1)
        = (tr ν β φ (dbl (u ++ zs r)) ^ 2) ^ (e + 1) := by rw [← pow_mul]; congr 1
      _ ≤ (tr ν β φ (dbl (u' ++ zs (r + 1))) * M) ^ (e + 1) :=
          pow_le_pow_left₀ (sq_nonneg _) h _
      _ = tr ν β φ (dbl (u' ++ zs (r + 1))) ^ (e + 1) * M ^ (e + 1) := mul_pow _ _ _
      _ ≤ (tr ν β φ (zs (2 * (m + 1)) : List V) * M ^ e) * M ^ (e + 1) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; ring

/-- **Gaussian domination on a ring of even length `2(m+1) ≥ 4`.** -/
theorem tr_le (hβ : 0 ≤ β) (hφ : Measurable φ) {m : ℕ} (hm : 1 ≤ m) (l : List V)
    (hl : l.length = 2 * (m + 1)) : tr ν β φ l ≤ tr ν β φ (zs (2 * (m + 1)) : List V) := by
  let S : Set ℝ := {t | ∃ l : List V, l.length = 2 * (m + 1) ∧ t = tr ν β φ l}
  have hS : BddAbove S := by
    refine ⟨Mb ν (2 * (m + 1)) * ν.real Set.univ, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    rw [← hl]; exact tr_le_bound hβ l
  set M := sSup S with hMdef
  have hM : ∀ l : List V, l.length = 2 * (m + 1) → tr ν β φ l ≤ M := fun l hl =>
    le_csSup hS ⟨l, hl, rfl⟩
  have h0 : tr ν β φ (zs (2 * (m + 1)) : List V) ≤ M := hM _ (by simp [zs])
  have hM0 : 0 ≤ M := (tr_nonneg _).trans h0
  refine (hM l hl).trans ?_
  rcases hM0.eq_or_lt with h | hpos
  · rw [← h]; exact tr_nonneg _
  obtain ⟨e, he⟩ := run_all (ν := ν) (φ := φ) hβ hφ hM0 hM m 0 (by omega)
  -- every ring is controlled by its doubled half
  have h1 : ∀ l : List V, l.length = 2 * (m + 1) →
      tr ν β φ l ^ (2 * (e + 1)) ≤ tr ν β φ (zs (2 * (m + 1)) : List V) * M ^ (2 * e + 1) := by
    intro l hl
    have hc : (l.drop (m + 1)).length = m + 1 := by rw [List.length_drop]; omega
    have hc2 : (l.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
    obtain ⟨c, a, hca⟩ := List.exists_cons_of_length_eq_add_one hc2
    obtain ⟨c', b, hcb⟩ := List.exists_cons_of_length_eq_add_one hc
    have hal : a.length = m := by rw [hca] at hc2; simpa using hc2
    have hbl : b.length = m := by rw [hcb] at hc; simpa using hc
    have hab : l = c :: a ++ c' :: b := by rw [← hca, ← hcb, List.take_append_drop]
    have ha : a ≠ [] := by intro h; rw [h] at hal; simp at hal; try omega
    have hb : b ≠ [] := by intro h; rw [h] at hbl; simp at hbl; try omega
    have h2 : tr ν β φ l ^ 2 ≤ tr ν β φ (dbl a) * M := by
      rw [hab]
      refine (tr_sq_le hβ hφ ha hb c c').trans
        (mul_le_mul_of_nonneg_left (hM _ (by rw [length_dbl, hbl])) (tr_nonneg _))
    have h3 := he a hal
    rw [show a ++ zs 0 = a by simp [zs]] at h3
    calc _ = (tr ν β φ l ^ 2) ^ (e + 1) := by rw [← pow_mul]
      _ ≤ (tr ν β φ (dbl a) * M) ^ (e + 1) := pow_le_pow_left₀ (sq_nonneg _) h2 _
      _ = tr ν β φ (dbl a) ^ (e + 1) * M ^ (e + 1) := mul_pow _ _ _
      _ ≤ (tr ν β φ (zs (2 * (m + 1)) : List V) * M ^ e) * M ^ (e + 1) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2; ring
  -- take the supremum
  set z := tr ν β φ (zs (2 * (m + 1)) : List V)
  have hz : 0 ≤ z * M ^ (2 * e + 1) := mul_nonneg (tr_nonneg _) (by positivity)
  have h2 : M ≤ (z * M ^ (2 * e + 1)) ^ ((2 * (e + 1) : ℕ) : ℝ)⁻¹ := by
    refine csSup_le ⟨_, _, (by simp [zs] : (zs (2 * (m + 1)) : List V).length = _), rfl⟩ ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [Real.le_rpow_inv_iff_of_pos (tr_nonneg _) hz (by positivity), Real.rpow_natCast]
    exact h1 l hl
  rw [Real.le_rpow_inv_iff_of_pos hM0 hz (by positivity), Real.rpow_natCast,
    show 2 * (e + 1) = (2 * e + 1) + 1 by ring, pow_succ, mul_comm] at h2
  exact le_of_mul_le_mul_right h2 (by positivity)

end YangMills.TrackPF
