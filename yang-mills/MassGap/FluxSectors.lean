import MassGap.FluxSectorsDecay

/-! # Magnetic flux sectors for `SO(3) = SU(2)/{±1}`

**The mass gap is not proved.** Of the clauses below, `PowerRare` is proved in `FluxSectorsRare.lean`; the others
are open.

A 3-cube of the lattice is `clean` if its links lift to the covering group so that all six plaquettes
of the lift are near `1` (positive trace for `SU(2)`). A cube that is not clean carries a monopole, or
has a plaquette on the boundary between the two signs. No choice of lift is needed. `lineRule`
forbids connected sets of cubes that are not clean and extend over half a physical unit. Its classes
(`CellRule.cls`) are the flux sectors. `sparse` is the core: few bad cubes in each small window.

* `localDecay_of_fluxSectors`: `LocalDecay` for a group doubly covered by `SU(2)`;
* `massGapStrongFor_of_fluxSectors`: the strong goal for such a group, from the published theorem;
* `localDecay_of_cover`: the same for any covering group;
* `coreRare_of_power`: the clause `CoreRare` from a power bound on insertions and rarity of bad cubes;
* `coreReached_trivial`, `coreRare_univ`: with the rule that allows everything the two new clauses are
  theorems, so they are not contradictory. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.LocalBox
open MeasureTheory Filter Finset Function
open YangMills.Transfer
open scoped Topology

variable {g : GaugeGroup}

/-! ## Monopoles, without a choice of lift -/

/-- An open surjective homomorphism onto the gauge group, and an open set of elements called near `1`. -/
structure Cover (g : GaugeGroup) where
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  π : G →* g.image
  surj : Surjective π
  isOpenMap : IsOpenMap π
  near : Set G
  near_open : IsOpen near
attribute [instance] Cover.group Cover.top Cover.topGroup

section Lattice
variable {l : ℕ+}

/-- The plaquette of a configuration in the covering group. -/
def coverPlaq {G : Type} [Group G] (u : Site l × Axis → G) (p : Site l × Directions) : G :=
  u (p.1, p.2.val.1) * (u (p.1 + Pi.single p.2.val.1 1, p.2.val.2) *
    ((u (p.1 + Pi.single p.2.val.2 1, p.2.val.1))⁻¹ * (u (p.1, p.2.val.2))⁻¹))

/-- The six plaquettes of the 3-cube with lowest corner `c.1`, orthogonal to the axis `c.2`. -/
def faces (c : Site l × Axis) : Set (Site l × Directions) :=
  {p | p.2.val.1 ≠ c.2 ∧ p.2.val.2 ≠ c.2 ∧ (p.1 = c.1 ∨
    ∃ k, k ≠ c.2 ∧ k ≠ p.2.val.1 ∧ k ≠ p.2.val.2 ∧ p.1 = c.1 + Pi.single k 1)}

/-- The configurations without a monopole in the cube `c`. -/
def clean (κ : Cover g) (c : Site l × Axis) : Set (Configuration g l) :=
  {U | ∃ u : Site l × Axis → κ.G, (∀ e, κ.π (u e) = U e) ∧ ∀ p ∈ faces c, coverPlaq u p ∈ κ.near}

theorem isOpen_clean (κ : Cover g) (c : Site l × Axis) : IsOpen (clean κ c) := by
  have h1 : IsOpen {u : Site l × Axis → κ.G | ∀ p ∈ faces c, coverPlaq u p ∈ κ.near} := by
    have : {u : Site l × Axis → κ.G | ∀ p ∈ faces c, coverPlaq u p ∈ κ.near} =
        ⋂ p, ⋂ (_ : p ∈ faces c), (fun u => coverPlaq u p) ⁻¹' κ.near := by ext; simp
    rw [this]
    refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun _ => κ.near_open.preimage ?_
    unfold coverPlaq
    fun_prop
  have h2 : IsOpenMap (Pi.map fun _ : Site l × Axis => (κ.π : κ.G → g.image)) :=
    IsOpenMap.piMap (fun _ => κ.isOpenMap) (Eventually.of_forall fun _ => κ.surj)
  have h3 := h2 _ h1
  have e : clean κ c = Pi.map (fun _ : Site l × Axis => (κ.π : κ.G → g.image)) ''
      {u : Site l × Axis → κ.G | ∀ p ∈ faces c, coverPlaq u p ∈ κ.near} := by
    ext U
    exact ⟨fun ⟨u, h, h'⟩ => ⟨u, h', funext h⟩, fun ⟨u, h', h⟩ => ⟨u, fun e => congrFun h e, h'⟩⟩
  rw [e]; exact h3

/-- `clean` reads only the links of the cube. -/
theorem clean_congr (κ : Cover g) (c : Site l × Axis) {U V : Configuration g l}
    (h : ∀ p ∈ faces c, ∀ e : Site l × Axis, e.1 ∈ corners p → U e = V e) (hU : U ∈ clean κ c) :
    V ∈ clean κ c := by
  classical
  obtain ⟨u, hu, hn⟩ := hU
  choose v hv using fun e => κ.surj (V e)
  let w : Site l × Axis → κ.G := fun e => if U e = V e then u e else v e
  refine ⟨w, fun e => ?_, fun p hp => ?_⟩
  · by_cases he : U e = V e
    · simp only [w, if_pos he, hu e, he]
    · simp only [w, if_neg he, hv e]
  · have hw : ∀ e : Site l × Axis, e.1 ∈ corners p → w e = u e := fun e he => if_pos (h p hp e he)
    have : coverPlaq w p = coverPlaq u p := by
      unfold coverPlaq
      rw [hw (p.1, _) (by simp [corners]), hw (p.1 + _, _) (by simp [corners]),
        hw (p.1 + Pi.single p.2.val.2 1, _) (by simp [corners]), hw (p.1, p.2.val.2) (by simp [corners])]
    rw [this]; exact hn p hp

/-- Two 3-cubes are faces of one 4-cell: a monopole line can go from one to the other. -/
def Touch (c c' : Site l × Axis) : Prop :=
  ∃ z : Site l, (c.1 = z ∨ c.1 = z + Pi.single c.2 1) ∧ (c'.1 = z ∨ c'.1 = z + Pi.single c'.2 1)

end Lattice

section Rules
variable {P D : ℕ+}

/-- The cube reads only the window `b`. -/
def InWindow (b : Site P) (c : Site (P * D) × Axis) : Prop :=
  ∀ p ∈ faces c, ∀ x ∈ corners p, cellOf P D x ∈ window b

/-- `A` is a connected set of 3-cubes in the window `b` that extends over at least `d` lattice steps. -/
def LongIn (d : ℕ) (b : Site P) (A : Finset (Site (P * D) × Axis)) : Prop :=
  (∀ c ∈ A, InWindow b c) ∧
  (∀ c ∈ A, ∀ c' ∈ A, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ Touch x y) c c') ∧
  ∃ c ∈ A, ∃ c' ∈ A, ∃ a, d ≤ cdist (c.1 a) (c'.1 a)

/-- **No monopole line of `d` lattice steps** in any window of `2⁴` cells. For `d ≤ D / 2` this forbids
all longer lines, since a long line contains a piece of that length. -/
def lineRule (κ : Cover g) (P D : ℕ+) (d : ℕ) : CellRule g P D where
  ok b := {U | ∀ A, LongIn d b A → ∃ c ∈ A, U ∈ clean κ c}
  isOpen b := by
    have : {U : Configuration g (P * D) | ∀ A, LongIn d b A → ∃ c ∈ A, U ∈ clean κ c} =
        ⋂ A : Finset (Site (P * D) × Axis), ⋂ (_ : LongIn d b A), ⋃ c ∈ A, clean κ c := by
      ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun A => isOpen_iInter_of_finite fun _ =>
      isOpen_biUnion fun c _ => isOpen_clean κ c
  loc b U V h hU A hA := by
    obtain ⟨c, hc, hUc⟩ := hU A hA
    exact ⟨c, hc, clean_congr κ c (fun p hp e he => h e (hA.1 c hc p hp _ he)) hUc⟩

/-- **The core**: in every cube of `2L + 1` lattice steps at most `L / 100` of the 3-cubes are bad. -/
def sparse (κ : Cover g) (P D : ℕ+) (L : ℕ) : Set (Configuration g (P * D)) :=
  {U | ∀ (x : Site (P * D)) (A : Finset (Site (P * D) × Axis)),
    (∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L) → L < 100 * A.card → ∃ c ∈ A, U ∈ clean κ c}

theorem isOpen_sparse (κ : Cover g) (P D : ℕ+) (L : ℕ) : IsOpen (sparse κ P D L) := by
  have : sparse κ P D L = ⋂ (x : Site (P * D)) (A : Finset (Site (P * D) × Axis)),
      ⋂ (_ : ∀ c ∈ A, ∀ a, cdist (c.1 a) (x a) ≤ L), ⋂ (_ : L < 100 * A.card),
        ⋃ c ∈ A, clean κ c := by ext; simp [sparse]
  rw [this]
  exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun A =>
    isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_biUnion fun c _ => isOpen_clean κ c

/-- The rule that allows everything. -/
def freeRule (g : GaugeGroup) (P D : ℕ+) : CellRule g P D where
  ok _ := Set.univ
  isOpen _ := isOpen_univ
  loc _ _ _ _ _ := trivial

end Rules

/-! ## The criterion for a rule -/

section Reached
variable {C : WilsonFamily g}

/-- **OPEN. About configurations only**, no measure. There are finitely many reference configurations, in
different classes, equal on the cube of a quarter period around the origin; every configuration of the
core is joined to one of them through allowed configurations, by at most `K * P ^ K` changes of one
cell, at all small spacings. For `SO(3)` the references are meant to be the 64 classes of 't Hooft flux
in the six planes, with the twist half a period away. -/
def RuleReached (C : WilsonFamily g) (R : ∀ N p, CellRule g (C.period p) (C.denominator N))
    (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∃ n K : ℕ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∃ ref : Fin n → Configuration g (side C N p),
    (∀ i j e, linkCell (C.period p) (C.denominator N) e ∈ ball 0 ((C.period p : ℕ) / 4) →
      ref i e = ref j e) ∧
    (∀ i j, Quot.mk (R N p).Step (ref i) = Quot.mk (R N p).Step (ref j) → i = j) ∧
    ∀ U ∈ G N p, ∃ i, Linked (linkCell (C.period p) (C.denominator N)) (R N p).good
      (K * (C.period p : ℕ) ^ K) U (ref i)

theorem density_pos_iff {N p : ℕ} (R : CellRule g (C.period p) (C.denominator N))
    (G : Set (Configuration g (side C N p))) (j : (R.sectors G).J) (U : Configuration g (side C N p)) :
    0 < ((R.sectors G).sector j).density U ↔ U ∈ R.cls j.1 := by
  classical
  show 0 < (R.cls j.1).indicator (fun _ => (1 : ℝ)) U * Real.exp _ ↔ _
  by_cases h : U ∈ R.cls j.1
  · simp [h, Real.exp_pos]
  · simp [h]

theorem coreReached_of_rule {R : ∀ N p, CellRule g (C.period p) (C.denominator N)}
    {G : ∀ N p, Set (Configuration g (side C N p))} (h : RuleReached C R G) :
    CoreReached C (fun N p => (R N p).sectors (G N p)) G := by
  obtain ⟨n, K, h⟩ := h
  refine ⟨n, K, ?_⟩
  filter_upwards [h, C.periodStrict.tendsto_atTop.eventually_ge_atTop 4] with p h h4
  filter_upwards [h] with N ⟨ref, hq, inj, link⟩
  have h4 : 4 ≤ (C.period p : ℕ) := h4
  have go : ∀ U ∈ G N p, ∀ q, U ∈ (R N p).cls q → ∃ i, ref i ∈ (R N p).cls q ∧
      Linked (linkCell (C.period p) (C.denominator N)) ((R N p).cls q)
        (K * (C.period p : ℕ) ^ K) U (ref i) := fun U hU q hq => by
    obtain ⟨i, hi⟩ := link U hU
    exact ⟨i, (R N p).linked_cls h4 hi hq⟩
  have pick : ∀ j : ((R N p).sectors (G N p)).J, ∃ i, ref i ∈ (R N p).cls j.1 := fun j => by
    obtain ⟨U, hU, hUq⟩ := j.2.2.1
    exact (go U hU _ hUq).imp fun _ h => h.1
  choose k hk using pick
  have kinj : Injective k := fun i j hij => Subtype.ext ((hk i).2.symm.trans (hij ▸ (hk j).2))
  have fin : Finite {q : Quot (R N p).Step // ∃ U ∈ G N p, U ∈ (R N p).cls q} := by
    choose i hi using fun q : {q : Quot (R N p).Step // ∃ U ∈ G N p, U ∈ (R N p).cls q} =>
      (show ∃ i, ref i ∈ (R N p).cls q.1 by
        obtain ⟨U, hU, hUq⟩ := q.2
        exact (go U hU _ hUq).imp fun _ h => h.1)
    exact Finite.of_injective i fun a b hab => Subtype.ext ((hi a).2.symm.trans (hab ▸ (hi b).2))
  refine ⟨(Fintype.card_le_of_injective k kinj).trans_eq (Fintype.card_fin n), fun j => ref (k j),
    fun i j e he => hq _ _ e he, fun U hU => ?_, fun j U hU hUj => ?_⟩
  · obtain ⟨i, path, p0, -, pg, -⟩ := link U hU
    have hUg : U ∈ (R N p).good := p0 ▸ pg 0
    exact ⟨⟨Quot.mk _ U, h4, ⟨U, hU, hUg, rfl⟩, fin⟩, (density_pos_iff _ _ _ _).2 ⟨hUg, rfl⟩⟩
  · have hUq := (density_pos_iff _ _ _ _).1 hUj
    obtain ⟨i, hi, hl⟩ := go U hU _ hUq
    have : i = k j := inj _ _ (hi.2.trans (hk j).2.symm)
    subst this
    obtain ⟨path, p0, pM, pw, pj⟩ := hl
    exact ⟨path, p0, pM, fun m => (density_pos_iff _ _ _ _).2 (pw m), pj⟩

/-! ### The two new clauses hold for the free rule -/

theorem coreReached_trivial (C : WilsonFamily g) :
    RuleReached C (fun N p => freeRule g (C.period p) (C.denominator N)) fun _ _ => Set.univ := by
  refine ⟨1, 4, Eventually.of_forall fun p => Eventually.of_forall fun N => ⟨fun _ _ => 1,
    fun _ _ _ _ => rfl, fun _ _ _ => Subsingleton.elim _ _, fun U _ => ⟨0, ?_⟩⟩⟩
  classical
  let n := Fintype.card (Site (C.period p))
  let en := Fintype.equivFin (Site (C.period p))
  have hn : n ≤ 4 * (C.period p : ℕ) ^ 4 := by
    have h : n = (C.period p : ℕ) ^ 4 := by
      have := card_site (C.period p); exact_mod_cast this
    rw [h]; omega
  refine ⟨fun j e => if (en (linkCell _ _ e) : ℕ) < j then 1 else U e, ?_, ?_, fun j b => trivial,
    fun j => ?_⟩
  · funext e; simp
  · funext e; exact if_pos ((en (linkCell _ _ e)).2.trans_le hn)
  · by_cases hj : j < n
    · refine ⟨en.symm ⟨j, hj⟩, fun e he => ?_⟩
      have h1 : (en (linkCell _ _ e) : ℕ) ≠ j := fun h => he (by
        rw [Equiv.eq_symm_apply]; exact Fin.ext h)
      have h2 : (en (linkCell _ _ e) : ℕ) < j + 1 ↔ (en (linkCell _ _ e) : ℕ) < j := by omega
      simp only [h2]
    · refine ⟨0, fun e _ => ?_⟩
      have h1 : (en (linkCell _ _ e) : ℕ) < j := (en (linkCell _ _ e)).2.trans_le (not_lt.1 hj)
      simp only [if_pos h1, if_pos (Nat.lt_succ_of_lt h1)]

theorem coreRare_univ {C : WilsonFamily g} (reg : WilsonRegularity C) :
    CoreRare C fun _ _ => Set.univ := fun n v f _ K => Eventually.of_forall fun p η hη =>
  Eventually.of_forall fun N => by
    obtain ⟨-, b, hb⟩ := mem_bounded_of_continuous (continuous_word (N := N) (p := p) reg v f)
    refine ⟨max b 1, le_max_right _ _, fun U => (hb U).trans (le_max_left _ _), ?_⟩
    have : offCore C N p Set.univ = 0 := by simp [offCore, Weight.gap]
    rw [this, mul_zero]; exact hη.le

/-! ### The clause `CoreRare` in two parts -/

/-- **OPEN for the published insertions.** Sup norms are bounded by a power of the inverse spacing. No clause
of the published statement says this (`FluxSectors.md`). -/
def PowerInsertions (C : WilsonFamily g) : Prop :=
  ∀ v : C.Token, ∃ (A : ℝ) (k : ℕ), ∀ᶠ N : ℕ in atTop, ∀ p x U,
    ‖C.insertion N p v x U‖ ≤ A * ((C.denominator N : ℕ) : ℝ) ^ k

/-- Proved for the flux core in `FluxSectorsRare.lean`. At fixed period the probability of leaving `G` vanishes faster than every power of the
spacing. No insertions appear. -/
def PowerRare (C : WilsonFamily g) (G : ∀ N p, Set (Configuration g (side C N p))) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ k : ℕ,
    Tendsto (fun N => ((C.denominator N : ℕ) : ℝ) ^ k * offCore C N p (G N p)) atTop (𝓝 0)

theorem coreRare_of_power {C : WilsonFamily g} (ins : PowerInsertions C)
    {G : ∀ N p, Set (Configuration g (side C N p))} (rare : PowerRare C G) : CoreRare C G := by
  intro n v f _ K
  choose A k hA using fun i => ins (v i)
  obtain ⟨F, hF⟩ := f.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    f.continuous.continuousOn
  have hF' : ∀ z, ‖f z‖ ≤ |F| := fun z => by
    by_cases hz : z ∈ tsupport f
    · exact (hF z hz).trans (le_abs_self _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact abs_nonneg _
  filter_upwards [rare] with p rare η hη
  set P : ℝ := ((C.period p : ℕ) : ℝ) with hP
  set c : ℝ := 1 + (P ^ 4) ^ n * |F| * ∏ i, |A i| with hc
  have hc1 : 1 ≤ c := by rw [hc]; have : 0 ≤ (P ^ 4) ^ n * |F| * ∏ i, |A i| := by positivity
                         linarith
  set k' := ∑ i, k i with hk'
  have lim := (rare (k' * K)).const_mul (c ^ K)
  rw [mul_zero] at lim
  filter_upwards [lim.eventually_le_const hη, eventually_all.2 hA] with N h1 h2
  set D : ℝ := ((C.denominator N : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := by rw [hD]; exact_mod_cast (C.denominator N).pos
  have hD0 : 0 < D := by linarith
  refine ⟨c * D ^ k', one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hD1), fun U => ?_, ?_⟩
  · have t : ∀ x : Fin n → Site (side C N p),
        ‖f (pts C N p x) * ∏ i, C.insertion N p (v i) (x i) U‖ ≤ |F| * ((∏ i, |A i|) * D ^ k') :=
      fun x => by
        rw [norm_mul, norm_prod]
        refine mul_le_mul (hF' _) ?_ (prod_nonneg fun _ _ => norm_nonneg _) (abs_nonneg _)
        rw [hk', ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => (h2 i p (x i) U).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have card : (Fintype.card (Fin n → Site (side C N p)) : ℝ) = ((P * D) ^ 4) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, card_site]
      congr 2
      show (((C.period p * C.denominator N : ℕ+) : ℕ) : ℝ) = _
      rw [PNat.mul_coe]; push_cast; rfl
    have hmesh : ‖(C.mesh N : ℂ) ^ (4 * n)‖ = (D⁻¹) ^ (4 * n) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (C.mesh_pos N).le]; rfl
    unfold word
    rw [norm_mul, hmesh]
    calc _ ≤ (D⁻¹) ^ (4 * n) * (((P * D) ^ 4) ^ n * (|F| * ((∏ i, |A i|) * D ^ k'))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => t x).trans_eq ?_)
          rw [sum_const, card_univ, nsmul_eq_mul, card]
      _ = ((P ^ 4) ^ n * |F| * ∏ i, |A i|) * D ^ k' := by
          rw [mul_pow, mul_pow, inv_pow, ← pow_mul D 4 n]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hc]; linarith) (by positivity)
  · calc _ = c ^ K * (D ^ (k' * K) * offCore C N p (G N p)) := by rw [mul_pow, pow_mul]; ring
      _ ≤ η := h1

end Reached

/-! ## Flux sectors -/

section Flux
variable (C : WilsonFamily g) (κ : Cover g)

/-- No monopole line of half a physical unit. -/
def fluxRule (N p : ℕ) : CellRule g (C.period p) (C.denominator N) :=
  lineRule κ _ _ ((C.denominator N : ℕ) / 2)

/-- The core of the flux sectors; the window has `(log₂ (1/a))²` lattice steps. -/
def fluxCore (N p : ℕ) : Set (Configuration g (side C N p)) :=
  sparse κ (C.period p) (C.denominator N) (Nat.log 2 (C.denominator N) ^ 2)

/-- **The magnetic flux sectors.** -/
def fluxSectors (N p : ℕ) : LocalSectors C N p := (fluxRule C κ N p).sectors (fluxCore C κ N p)

variable {C κ}

/-- **`LocalDecay` from flux sectors, any covering group.** All four clauses are **open**; none of them
is `SectorsInvisible`. -/
theorem localDecay_of_cover (real : Upstream.Realizes C) (box : CoreBox C (fluxSectors C κ))
    (smooth : CoreSmooth C (fluxSectors C κ))
    (reached : RuleReached C (fluxRule C κ) (fluxCore C κ)) (rare : CoreRare C (fluxCore C κ)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_core real (fun N p => haveI := borel_configuration (g := g) (side C N p)
    (isOpen_sparse κ _ _ _).measurableSet) box smooth (coreReached_of_rule reached) rare

end Flux

/-! ## `SO(3)` -/

/-- `g` is `SU(2)/{±1}`: a continuous homomorphism of `SU(2)` onto `g` with kernel `{1, -1}`. -/
structure DoubleCover (g : GaugeGroup) where
  π : Sanity.SU2.image →* g.image
  continuous : Continuous π
  surj : Surjective π
  kernel : ∀ x, π x = 1 ↔ x.val.val = 1 ∨ x.val.val = -1

/-- Near `1` means positive trace: of the two lifts of an element of `SO(3)` exactly one is near `1`, unless
it is a rotation by `π`. -/
def DoubleCover.toCover (d : DoubleCover g) : Cover g where
  G := Sanity.SU2.image
  π := d.π
  surj := d.surj
  isOpenMap := by
    haveI := compactSpace_image Sanity.SU2
    have hq : IsOpenQuotientMap d.π := MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (d.continuous.isClosedMap.isQuotientMap d.continuous d.surj)
    exact hq.isOpenMap
  near := {x | 0 < x.val.val.trace.re}
  near_open := isOpen_lt continuous_const (Complex.continuous_re.comp
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_trace))

/-- **`LocalDecay` for `SO(3)`.** Open: `box` and `smooth` (finite boxes, also open for `SU(2)`), `reached`
(configurations only, no measure), `insertions` and `rare` (ultraviolet, fixed period). -/
theorem localDecay_of_fluxSectors {C : WilsonFamily g} (d : DoubleCover g)
    (real : Upstream.Realizes C) (box : CoreBox C (fluxSectors C d.toCover))
    (smooth : CoreSmooth C (fluxSectors C d.toCover))
    (reached : RuleReached C (fluxRule C d.toCover) (fluxCore C d.toCover))
    (insertions : PowerInsertions C) (rare : PowerRare C (fluxCore C d.toCover)) :
    ∃ m : ℝ, 0 < m ∧ C.LocalDecay m :=
  localDecay_of_cover real box smooth reached (coreRare_of_power insertions rare)

/-- **The strong goal for `SO(3)`.** `published` is the published existence theorem, not verified here; `opens`
is **open**. -/
theorem massGapStrongFor_of_fluxSectors (published : UpstreamFullExistence) (hg : g.IsSimple)
    (d : DoubleCover g)
    (opens : ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      CoreBox C (fluxSectors C d.toCover) ∧ CoreSmooth C (fluxSectors C d.toCover) ∧
      RuleReached C (fluxRule C d.toCover) (fluxCore C d.toCover) ∧ PowerInsertions C ∧
      PowerRare C (fluxCore C d.toCover)) : YangMillsMassGapStrongFor g := by
  obtain ⟨B, C, hC⟩ := published g hg
  obtain ⟨h1, h2, h3, h4, h5⟩ := opens B C hC
  exact ⟨B, C, hC.withMassGap (localDecay_of_fluxSectors d hC.upstream h1 h2 h3 h4 h5)⟩

end YangMills.LocalBox

#print axioms YangMills.LocalBox.localDecay_of_core
#print axioms YangMills.LocalBox.coreReached_trivial
#print axioms YangMills.LocalBox.coreRare_univ
#print axioms YangMills.LocalBox.coreRare_of_power
#print axioms YangMills.LocalBox.localDecay_of_cover
#print axioms YangMills.LocalBox.localDecay_of_fluxSectors
#print axioms YangMills.LocalBox.massGapStrongFor_of_fluxSectors
