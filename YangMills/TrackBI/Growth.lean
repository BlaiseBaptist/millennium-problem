import YangMills.TrackBI.Chess

/-!
# Track BI, part 4: a maximal set of plaquettes has positive density

`g A = log (ZA A / Z)`. Let `lam` be the largest value of `g A / |A|`. The reflection inequality shows
that both symmetrizations of a maximizer are maximizers. Repeated reflection produces a maximizer that
contains all translates of one plaquette by even steps in the two directions orthogonal to it and by
all steps in its own two directions, hence at least a quarter of `#sites` plaquettes.
Result (`ZA_chess`): `ZA(A) / Z ≤ (Z((1-s)β) / Z(β)) ^ (4 |A| / #sites)` for every set `A`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open MeasureTheory YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B YangMillsMassGap.R5

noncomputable section

namespace YangMills.TrackBI

variable {d : ℕ} {G : UGroup d} {N : Fin 4 → ℕ} [∀ μ, NeZero (N μ)]

variable (G) in
/-- `log (ZA A / Z)`. -/
def gA (β s : ℝ) (A : Finset (Plaquette (QTorus N))) : ℝ :=
  Real.log (ZA G β s A) - Real.log (ZA G (N := N) β s ∅)

theorem gA_cs (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ} (hN : N μ = 2 * h) (β s : ℝ)
    (A : Finset (Plaquette (QTorus N))) :
    2 * gA G β s A ≤ gA G β s (sym μ m h 1 A) + gA G β s (sym μ m h 2 A) := by
  have h1 := Real.log_le_log (pow_pos (ZA_pos (G := G) β s A) 2) (ZA_cs (G := G) μ m hN β s A)
  rw [Real.log_pow, Real.log_mul (ZA_pos _ _ _).ne' (ZA_pos _ _ _).ne'] at h1
  unfold gA
  push_cast at h1
  linarith

variable (G) in
/-- `A` attains the maximal rate `lam`. -/
def Tight (β s lam : ℝ) (A : Finset (Plaquette (QTorus N))) : Prop := gA G β s A = lam * A.card

theorem exists_rate (β s : ℝ) (p₀ : Plaquette (QTorus N)) : ∃ lam : ℝ,
    (∀ A : Finset (Plaquette (QTorus N)), gA G β s A ≤ lam * A.card) ∧
      ∃ p, ∃ A : Finset (Plaquette (QTorus N)), p ∈ A ∧ Tight G β s lam A := by
  classical
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (Plaquette (QTorus N)))).filter fun A => A.Nonempty)
    (fun A => gA G β s A / A.card) ⟨{p₀}, by simp⟩
  have hne : A.Nonempty := (Finset.mem_filter.1 hA).2
  refine ⟨gA G β s A / A.card, fun B => ?_, ?_⟩
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · simp [gA]
    · have := hmax B (Finset.mem_filter.2 ⟨Finset.mem_univ _, hB⟩)
      rwa [div_le_iff₀ (Nat.cast_pos.2 hB.card_pos)] at this
  · obtain ⟨p, hp⟩ := hne
    refine ⟨p, A, hp, ?_⟩
    have : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨p, hp⟩).ne'
    unfold Tight; field_simp

theorem Tight.sym2 {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) {A : Finset (Plaquette (QTorus N))} (hA : Tight G β s lam A)
    (μ : Fin 4) (m : ZMod (N μ)) {h : ℕ} (hN : N μ = 2 * h) :
    Tight G β s lam (sym μ m h 2 A) := by
  have h1 := gA_cs (G := G) μ m hN β s A
  have h2 := hlam (sym μ m h 1 A)
  have h3 := hlam (sym μ m h 2 A)
  have h4 : ((sym μ m h 1 A).card : ℝ) + (sym μ m h 2 A).card = 2 * A.card := by
    exact_mod_cast card_sym μ m hN A
  unfold Tight at hA ⊢
  rw [hA] at h1
  have h5 : lam * ((sym μ m h 1 A).card : ℝ) + lam * (sym μ m h 2 A).card = 2 * (lam * A.card) := by
    rw [← mul_add, h4]; ring
  linarith

/-! ## Growing a box -/

/-- Step length in direction `ν`: `1` in the plane of the plaquette, `2` across it. -/
def stp (a b ν : Fin 4) : ℕ := if a = ν ∨ b = ν then 1 else 2

/-- The point `y + stp · k`. -/
def bx (a b : Fin 4) (y : QTorus N) (k : Fin 4 → ℕ) : QTorus N :=
  fun ν => y ν + ((stp a b ν * k ν : ℕ) : ZMod (N ν))

/-- `A` contains the box with `r ν` points in direction `ν`. -/
def Has (a b : Fin 4) (hab : a < b) (y : QTorus N) (r : Fin 4 → ℕ)
    (A : Finset (Plaquette (QTorus N))) : Prop :=
  ∀ k : Fin 4 → ℕ, (∀ ν, k ν < r ν) → (⟨bx a b y k, a, b, hab⟩ : Plaquette (QTorus N)) ∈ A

theorem bx_update (a b : Fin 4) (y : QTorus N) (k : Fin 4 → ℕ) (μ : Fin 4) (j : ℕ) :
    bx a b y (Function.update k μ j) =
      Function.update (bx a b y k) μ (y μ + ((stp a b μ * j : ℕ) : ZMod (N μ))) := by
  funext ν
  by_cases h : ν = μ
  · subst h; simp [bx]
  · simp [bx, h]

theorem Has.grow {a b : Fin 4} {hab : a < b} {y : QTorus N} {r : Fin 4 → ℕ}
    {A : Finset (Plaquette (QTorus N))} (hA : Has a b hab y r A) (μ : Fin 4) {h : ℕ}
    (hN : N μ = 2 * h) (hr : 1 ≤ r μ) (hr2 : stp a b μ * r μ ≤ 2 * h) :
    Has a b hab y (Function.update r μ (min (2 * r μ) (2 * h / stp a b μ)))
      (sym μ (y μ + ((stp a b μ * (r μ - 1) + 1 : ℕ) : ZMod (N μ))) h 2 A) := by
  set m : ZMod (N μ) := y μ + ((stp a b μ * (r μ - 1) + 1 : ℕ) : ZMod (N μ)) with hm
  intro k hk
  have hkμ : k μ < min (2 * r μ) (2 * h / stp a b μ) := by simpa using hk μ
  have hko : ∀ ν, ν ≠ μ → k ν < r ν := fun ν hν => by simpa [hν] using hk ν
  have hz : ((2 * h : ℕ) : ZMod (N μ)) = 0 := by rw [← hN]; exact ZMod.natCast_self _
  have hx : (bx a b y k) μ = y μ + ((stp a b μ * k μ : ℕ) : ZMod (N μ)) := rfl
  -- membership of a point of the box with `μ`-label `j < r μ`
  have hin : ∀ j, j < r μ → (⟨Function.update (bx a b y k) μ
      (y μ + ((stp a b μ * j : ℕ) : ZMod (N μ))), a, b, hab⟩ : Plaquette (QTorus N)) ∈ A := by
    intro j hj
    rw [← bx_update]
    refine hA _ fun ν => ?_
    by_cases h : ν = μ
    · subst h; simpa using hj
    · simpa [h] using hko ν h
  have hself : Function.update (bx a b y k) μ (y μ + ((stp a b μ * k μ : ℕ) : ZMod (N μ))) =
      bx a b y k := by rw [← hx]; exact Function.update_eq_self _ _
  have hdv : ∀ v : ℕ, v < 2 * h → (bx a b y k) μ - m = (v : ZMod (N μ)) →
      dist μ m (bx a b y k) = v := fun v hv he => by
    rw [dist, he, ZMod.val_natCast_of_lt (by omega)]
  have hsw : sw 2 = 1 := rfl
  rw [mem_sym, hsw]
  by_cases hs : a = μ ∨ b = μ
  · have hst : stp a b μ = 1 := if_pos hs
    simp only [hst, one_mul, Nat.div_one] at *
    have hrp : ∀ j : ℕ, j < r μ → (2 * m - 1 - bx a b y k μ : ZMod (N μ)) = y μ + (j : ZMod (N μ)) →
        rp μ m ⟨bx a b y k, a, b, hab⟩ ∈ A := fun j hj he => by
      have := hin j hj
      rw [← he] at this
      simp only [rp, rs_pos μ m hs]
      exact this
    have hs1 : sP μ m h ⟨bx a b y k, a, b, hab⟩ =
        if dist μ m (bx a b y k) < h then 1 else 2 := by
      simp only [sP, side]; rw [if_pos hs]
    rw [hs1]
    by_cases hkr : k μ < r μ
    · have hv := hdv (2 * h + k μ - (r μ - 1 + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_add (2 * h), hz]; ring)
      rw [hv]
      split_ifs with h1 h2 h2
      · refine hrp (2 * r μ - 1 - k μ - 2 * h) (by omega) ?_
        rw [hx, hm, Nat.cast_sub (by omega), hz, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
          Nat.cast_add, Nat.cast_sub hr]
        push_cast; ring
      · exact absurd rfl h2
      · exact absurd h2 (by decide)
      · have := hin (k μ) hkr; rwa [hself] at this
    · have hv := hdv (k μ - (r μ - 1 + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega)]; ring)
      rw [hv, if_pos (by omega : k μ - (r μ - 1 + 1) < h), if_pos rfl]
      refine hrp (2 * r μ - 1 - k μ) (by omega) ?_
      rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hr]
      push_cast; ring
  · have hst : stp a b μ = 2 := if_neg hs
    simp only [hst] at *
    have hrp : ∀ j : ℕ, j < r μ → (2 * m - 0 - bx a b y k μ : ZMod (N μ)) =
        y μ + ((2 * j : ℕ) : ZMod (N μ)) → rp μ m ⟨bx a b y k, a, b, hab⟩ ∈ A := fun j hj he => by
      have := hin j hj
      rw [← he] at this
      simp only [rp, rs_neg μ m hs]
      exact this
    have hs1 : sP μ m h ⟨bx a b y k, a, b, hab⟩ =
        if dist μ m (bx a b y k) = 0 ∨ dist μ m (bx a b y k) = h then 0 else
          if dist μ m (bx a b y k) < h then 1 else 2 := by
      simp only [sP, side]; rw [if_neg hs]
    rw [hs1]
    by_cases hkr : k μ < r μ
    · have hv := hdv (2 * h + 2 * k μ - (2 * (r μ - 1) + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega), Nat.cast_add (2 * h), hz]; ring)
      rw [hv]
      have hmem : (⟨bx a b y k, a, b, hab⟩ : Plaquette (QTorus N)) ∈ A := by
        have := hin (k μ) hkr; rwa [hself] at this
      split_ifs with h0 h1 h1 h2 h2
      · exact absurd h1 (by decide)
      · exact hmem
      · refine hrp (2 * r μ - 1 - k μ - h) (by omega) ?_
        rw [hx, hm, show 2 * (2 * r μ - 1 - k μ - h) = 2 * (2 * r μ - 1 - k μ) - 2 * h by omega,
          Nat.cast_sub (by omega), hz, show 2 * (2 * r μ - 1 - k μ) =
          2 * (2 * (r μ - 1) + 1) - 2 * k μ by omega, Nat.cast_sub (by omega)]
        push_cast; ring
      · exact absurd rfl h2
      · exact absurd h2 (by decide)
      · exact hmem
    · have hv := hdv (2 * k μ - (2 * (r μ - 1) + 1)) (by omega) (by
        rw [hx, hm, Nat.cast_sub (by omega)]; ring)
      rw [hv, if_neg (by omega : ¬(2 * k μ - (2 * (r μ - 1) + 1) = 0 ∨
        2 * k μ - (2 * (r μ - 1) + 1) = h)), if_pos (by omega : 2 * k μ - (2 * (r μ - 1) + 1) < h), if_pos rfl]
      refine hrp (2 * r μ - 1 - k μ) (by omega) ?_
      rw [hx, hm, show 2 * (2 * r μ - 1 - k μ) = 2 * (2 * (r μ - 1) + 1) - 2 * k μ by omega,
        Nat.cast_sub (by omega)]
      push_cast; ring

/-- Number of steps that fit in direction `ν`. -/
def cnt (N : Fin 4 → ℕ) (a b ν : Fin 4) : ℕ := N ν / stp a b ν

theorem grow_dir {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) (he : ∀ μ, Even (N μ)) {a b : Fin 4} {hab : a < b} {y : QTorus N}
    (μ : Fin 4) {r : Fin 4 → ℕ} (hr : r μ = 1)
    (hA : ∃ A, Tight G β s lam A ∧ Has a b hab y r A) (j : ℕ) :
    ∃ A, Tight G β s lam A ∧ Has a b hab y (Function.update r μ (min (2 ^ j) (cnt N a b μ))) A := by
  obtain ⟨h, hh⟩ := he μ
  have hN : N μ = 2 * h := by omega
  have hNp : 0 < N μ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hst : stp a b μ = 1 ∨ stp a b μ = 2 := by unfold stp; split_ifs <;> simp
  have hc : 1 ≤ cnt N a b μ := by
    unfold cnt; rcases hst with e | e <;> rw [e] <;> omega
  induction j with
  | zero =>
    obtain ⟨A, h1, h2⟩ := hA
    refine ⟨A, h1, ?_⟩
    have : Function.update r μ (min (2 ^ 0) (cnt N a b μ)) = r := by
      rw [pow_zero, min_eq_left hc, ← hr, Function.update_eq_self]
    rwa [this]
  | succ j ih =>
    obtain ⟨A, h1, h2⟩ := ih
    have h3 := h2.grow μ hN (by
      have := Nat.one_le_two_pow (n := j)
      simp only [Function.update_self]; omega) (by
      simp only [Function.update_self]
      have : min (2 ^ j) (cnt N a b μ) ≤ cnt N a b μ := min_le_right _ _
      refine (Nat.mul_le_mul_left _ this).trans ?_
      rw [← hN]; exact Nat.mul_div_le _ _)
    simp only [Function.update_self, Function.update_idem] at h3
    have e : min (2 * min (2 ^ j) (cnt N a b μ)) (2 * h / stp a b μ) =
        min (2 ^ (j + 1)) (cnt N a b μ) := by
      have : cnt N a b μ = 2 * h / stp a b μ := by rw [cnt, hN]
      rw [← this, pow_succ]; omega
    rw [e] at h3
    exact ⟨_, h1.sym2 hlam μ _ hN, h3⟩

theorem grow_all {β s lam : ℝ} (hlam : ∀ A : Finset (Plaquette (QTorus N)),
    gA G β s A ≤ lam * A.card) (he : ∀ μ, Even (N μ)) {p : Plaquette (QTorus N)}
    {A : Finset (Plaquette (QTorus N))} (hp : p ∈ A) (hA : Tight G β s lam A) :
    ∃ B, Tight G β s lam B ∧ Has p.dir1 p.dir2 p.h_lt p.site (cnt N p.dir1 p.dir2) B := by
  classical
  have key : ∀ S : Finset (Fin 4), ∃ B, Tight G β s lam B ∧ Has p.dir1 p.dir2 p.h_lt p.site
      (fun ν => if ν ∈ S then cnt N p.dir1 p.dir2 ν else 1) B := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨A, hA, fun k hk => ?_⟩
      have : bx p.dir1 p.dir2 p.site k = p.site := by
        funext ν
        have := hk ν
        simp only [Finset.notMem_empty, if_false, Nat.lt_one_iff] at this
        simp [bx, this]
      rw [this]; exact hp
    | insert μ S hμ ih =>
      obtain ⟨B, h1, h2⟩ := grow_dir hlam he μ (by simp [hμ]) ih (cnt N p.dir1 p.dir2 μ)
      refine ⟨B, h1, ?_⟩
      convert h2 using 1
      funext ν
      by_cases h : ν = μ
      · subst h
        rw [Function.update_self, min_eq_right Nat.lt_two_pow_self.le]; simp
      · simp [h]
  obtain ⟨B, h1, h2⟩ := key Finset.univ
  exact ⟨B, h1, by simpa using h2⟩

theorem Has.card {a b : Fin 4} {hab : a < b} {y : QTorus N}
    {A : Finset (Plaquette (QTorus N))} (hA : Has a b hab y (cnt N a b) A)
    (he : ∀ μ, Even (N μ)) : Fintype.card (QTorus N) ≤ 4 * A.card := by
  classical
  have h1 : Fintype.card ((ν : Fin 4) → Fin (cnt N a b ν)) ≤ A.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun k => (⟨bx a b y fun ν => k ν, a, b, hab⟩ : Plaquette (QTorus N)))
      (fun k _ => hA _ fun ν => (k ν).2) fun k _ k' _ h => ?_
    funext ν
    have h2 := congrFun (congrArg Plaquette.site h) ν
    simp only [bx] at h2
    have h3 := congrArg ZMod.val (add_left_cancel h2)
    have hle : stp a b ν * cnt N a b ν ≤ N ν := Nat.mul_div_le _ _
    have hsp : 0 < stp a b ν := by unfold stp; split_ifs <;> norm_num
    have b1 := (Nat.mul_lt_mul_left hsp).2 (k ν).2
    have b2 := (Nat.mul_lt_mul_left hsp).2 (k' ν).2
    rw [ZMod.val_natCast_of_lt (b1.trans_le hle), ZMod.val_natCast_of_lt (b2.trans_le hle)] at h3
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hsp h3)
  have h2 : Fintype.card (QTorus N) = ∏ ν, N ν := by
    rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun ν _ => ZMod.card _
  have h3 : ∏ ν, N ν = (∏ ν, stp a b ν) * ∏ ν, cnt N a b ν := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ν _ => (Nat.mul_div_cancel' ?_).symm
    unfold stp; split_ifs
    · exact one_dvd _
    · exact (he ν).two_dvd
  have h4 : ∏ ν, stp a b ν = 4 := by
    have : ∀ a b : Fin 4, a < b → ∏ ν, stp a b ν = 4 := by decide
    exact this a b hab
  rw [Fintype.card_pi] at h1
  simp only [Fintype.card_fin] at h1
  rw [h2, h3, h4]
  omega

/-- **Chessboard estimate.** Lowering the coupling on any set `A` of plaquettes raises the partition
function by at most the power `4 |A| / #sites` of the effect of lowering it everywhere. -/
theorem ZA_chess (he : ∀ μ, Even (N μ)) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (A : Finset (Plaquette (QTorus N))) :
    Real.log (ZA G β s A) - Real.log (partitionG G (Site := QTorus N) β) ≤
      4 * A.card / Fintype.card (QTorus N) *
        (Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β)) := by
  obtain ⟨lam, hlam, p, B, hp, hB⟩ := exists_rate (G := G) (N := N) β s ⟨0, 0, 1, by decide⟩
  obtain ⟨B', hB', hHas⟩ := grow_all hlam he hp hB
  have hc : (Fintype.card (QTorus N) : ℝ) ≤ 4 * B'.card := by exact_mod_cast hHas.card he
  have hV : (0 : ℝ) < Fintype.card (QTorus N) := Nat.cast_pos.2 Fintype.card_pos
  set D := Real.log (partitionG G (Site := QTorus N) ((1 - s) * β)) -
          Real.log (partitionG G (Site := QTorus N) β) with hD
  have h1 : lam * B'.card ≤ D := by
    rw [← hB', gA, ZA_empty]
    exact sub_le_sub_right (Real.log_le_log (ZA_pos _ _ _) (ZA_le hβ hs B')) _
  have h2 := hlam A
  rw [gA, ZA_empty] at h2
  have hA0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := by
    rw [hD, sub_nonneg]
    refine Real.log_le_log (partition_pos hβ) (integral_mono (integrable_boltz hβ)
      (integrable_boltz (mul_nonneg (by linarith) hβ)) fun U => Real.exp_le_exp.2 ?_)
    unfold wilsonAction
    have : 0 ≤ ∑ p, plaqTerm U p := Finset.sum_nonneg fun p _ => plaqTerm_nonneg U p
    nlinarith [mul_nonneg hs hβ, mul_nonneg (mul_nonneg hs hβ) this]
  have h3 : lam ≤ 4 * D / Fintype.card (QTorus N) := by
    rw [le_div_iff₀ hV]
    rcases le_or_gt lam 0 with hl | hl
    · nlinarith
    · nlinarith
  refine h2.trans ((mul_le_mul_of_nonneg_right h3 hA0).trans (le_of_eq ?_))
  ring

end YangMills.TrackBI
