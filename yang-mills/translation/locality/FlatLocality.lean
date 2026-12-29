import GasLocality
import DetLocality
import YM.PhysicalNext.RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP.Cadre.Toll
import YM.Further.ROOTED_INTERACTING_REMAINDER.Station
import YM.SectorNext.VACUUM_NORMALIZATION.Factors

/-! # Locality of the published vacuum constant at the flat field

One step of the published construction, evaluated at the trivial coarse field `V = 1`: the integral
`S.push R.beta R.eval 1` is an explicit volume factor, times the determinant, times the gas of unflagged
polymers (`push_flat`, `cost_flat`). On a torus and on a cover of it, with the same patch, kernel, coupling
and vacuum constant, its logarithm per site differs by the sum of the determinant error (`det_local`,
proved) and the gas error (`gas_local`), the latter given the exact copy of the polymers below the period
(`flat_cost_local`). The copy is the only hypothesis that the source does not provide in full. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix
open YM.Push YM.Push.AbsoluteSums YM.Precision YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas YM.Next.Fluctuations.Sector
open YM.Further.PhysicalPeriodLimitF933.Shingle YM.Further.PhysicalPeriodLimitF933
open YM.Further.PhysicalPeriodLimitF933.Macrame YM.ConnectedActivityE6.Matter
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck
open YM.Wilson YM.ConnectedActivityE6.Shell YM.Next.Fluctuations YM.Push.SectorMeasure
open scoped Classical

variable {G : Gauge} {P : Teller G} {c f : Side} {S : StepData c f} {T : Tube G S}
variable {a α W μ C δ e : ℝ} {R : RG.Rep G f} {L : Side} {j : ℕ}
variable {Q : YM.ConnectedActivityE6.Target G P} {o : ConnectedActivityE6.Target.Order G W}

/-- The trivial field has no large plaquettes. -/
theorem flags_flat (c : Side) (α : ℝ) : RG.flags (Pressure.temp α) (1 : Config G c) = ∅ := by
  ext v
  simp only [notMem_empty, iff_false]
  intro h
  obtain ⟨p, -, hk⟩ := (flags_spec ..).mp h
  unfold faceValue at hk
  rw [SliceRows.trivial, G.chord_one] at hk
  exact hk.not_ge (YM.Push.SectorMeasure.temp_nonneg α)

/-- **The step at the flat field**: prefactors and determinant, times the gas of unflagged polymers. -/
theorem push_flat (H : Cash W α μ L Q o C T R) (χ : Chi) (p : Cash.Renewed j a δ e H)
    (O : Forest S.ratio) : S.push R.beta R.eval (1 : Config G c) =
      overhead (prism T α χ o.K 1 O) R Q.table * H.homesteadPool χ 1 := by
  have h := H.rampartPool χ 1 p O
  have h1 : ∀ A : Finset H.ThickP, A ≠ ∅ → H.siegePool χ 1 A = 0 := by
    intro A hA
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hA
    obtain ⟨v, hv⟩ := i.2.2
    have h2 : H.inventory A ≠ RG.flags (Pressure.temp α) (1 : Config G c) := by
      rw [flags_flat]
      exact ne_empty_of_mem (mem_biUnion.2 ⟨i, hi, hv⟩)
    unfold Cash.siegePool Cash.bankedPool
    rw [if_neg h2, zero_mul, zero_mul]
  have h2 : H.siegePool χ 1 ∅ = H.homesteadPool χ 1 := by
    have h3 : H.inventory ∅ = RG.flags (Pressure.temp α) (1 : Config G c) := by
      rw [flags_flat]; rfl
    have h4 : H.tall ∅ = ∅ := rfl
    unfold Cash.siegePool Cash.bankedPool Cash.lossesPool
    rw [if_pos h3, h4]
    simp [Gas.value, Gas.missing, separated]
  have h3 := h.unique (hasSum_single ∅ fun A hA => by rw [h1 A hA, mul_zero])
  rw [h3, h2]

/-- The volume part of the vacuum constant: everything that depends only on the coupling, the incoming
vacuum constant and the patch. -/
def volumePart (S : StepData c f) (R : RG.Rep G f) (Ñ : ChartRatio G) : ℝ :=
  (S.patch.L.val : ℝ) ^ 4 * R.v - 4 * Real.log (S.penaltyZ R.beta G) +
    (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Real.log (measure_g Ñ R.beta)

theorem card_fine (S : StepData c f) :
    (Fintype.card (Site f) : ℝ) = (S.patch.L.val : ℝ) ^ 4 * Fintype.card (Site c) := by
  simp only [site_card, S.sizes, Nat.cast_pow, Nat.cast_mul]; ring

/-- **The new vacuum constant at the flat field**, exactly. -/
theorem cost_flat (H : Cash W α μ L Q o C T R) (χ : Chi) (p : Cash.Renewed j a δ e H)
    (O : Forest S.ratio) (b : BudgetPoint) (hb : b.threshold = Pressure.temp α) :
    Real.log (S.push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) =
      volumePart S R Q.table
        - Real.log (prism T α χ o.K 1 O).blank.plate.det / (Fintype.card (Site c) : ℝ) / 2
        + Real.log (H.homesteadPool χ 1) / (Fintype.card (Site c) : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  have hs : Raw.stone T R.beta α (1 : Config G c) = 1 := by
    rw [Raw.stone_full T R.beta 1 b hb]
    have h := Further.RootedInteractingRemainder.girder_flat (n := c) T.down T.low b
    unfold Further.RootedInteractingRemainder.girder at h
    refine (congrArg (fun x => Real.exp (-R.beta * x)) h).trans ?_
    simp
  have hg : 0 < measure_g Q.table R.beta := by
    have h1 := Q.table_exists.scale
    have h2 := H.laws.intake.positive
    unfold measure_g gStep; positivity
  have hz := S.penaltyZ_pos (G := G) R.beta
  have hh : 0 < H.homesteadPool χ 1 := (H.threshold_logPool χ 1 p).2 ▸ Real.exp_pos _
  have hf : (Fintype.card O.Free : ℝ) =
      (3 * (S.patch.L.val : ℝ) ^ 4 + 1) * Fintype.card (Site c) := by
    have h := SectorNext.Vacuum.bonds_nt O
    unfold SectorNext.Vacuum.nt at h
    rw [h]; push_cast; rw [card_fine S]; ring
  have hB : (Fintype.card (Bond c) : ℝ) = 4 * Fintype.card (Site c) := by
    simp only [Axis, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; push_cast; ring
  rw [push_flat H χ p O, Real.log_mul (overhead_pos _ H).ne' hh.ne', add_div]
  congr 1
  unfold overhead levy deducted
  change Real.log (prefactor S G R.beta * Real.exp (R.v * Fintype.card (Site f)) *
    Raw.stone T R.beta α (1 : Config G c) * (measure_g Q.table R.beta ^ Fintype.card O.Free *
      Real.exp (-Real.log (prism T α χ o.K 1 O).blank.plate.det / 2))) / _ = _
  have hp := prefactor_pos (S := S) (G := G) R.beta
  rw [hs, mul_one, Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_pow]
  unfold prefactor volumePart
  rw [Real.log_pow, Real.log_inv, hB, hf, card_fine S]
  field_simp
  ring

/-- For a lawful output that represents the integral, this is its vacuum constant `v`. -/
theorem vacuum_eq {I : RG.Rep G c} {σ C₀ Λ x w : ℝ} (hI : I.Lawful σ C₀ Λ x w)
    (hstep : I.eval 1 = S.push R.beta R.eval (1 : Config G c)) :
    I.v = Real.log (S.push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) := by
  have hc : (0 : ℝ) < Fintype.card (Site c) := by exact_mod_cast Fintype.card_pos
  rw [← hstep, SectorNext.Vacuum.flat_density I hI, Real.log_exp, eq_div_iff hc.ne']
  rfl

/-- The gas of unflagged polymers has a local logarithm, given the copy of its polymers. Any coarse field. -/
theorem pool_local {c' f' : Side} {S' : StepData c' f'} {T' : Tube G S'} {R' : RG.Rep G f'} {C' : ℝ}
    (H : Cash W α μ L Q o C T R) (H' : Cash W α μ L Q o C' T' R') (χ : Chi)
    (p : Cash.Renewed j a δ e H) (p' : Cash.Renewed j a δ e H') (V : Config G c) (V' : Config G c')
    {r : ℕ} (copy : ∀ x y, Nonempty
      (Copy H.smallAt (H.entriesPool χ V) H'.smallAt (H'.entriesPool χ V') r x y)) :
    |Real.log (H.homesteadPool χ V) / (Fintype.card (Site c) : ℝ) -
      Real.log (H'.homesteadPool χ V') / (Fintype.card (Site c') : ℝ)| ≤
      2 * (Q.overture L μ α j * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a + e) * (((r : ℝ) - 2 * radiusB α) / (4 * radiusB α + 2)))) :=
  gas_local (fun i => i.2.1) (fun i => i.2.1) (add_nonneg p.full p.post.le) (H.first_logsPool χ V p)
    (H'.first_logsPool χ V' p') copy

section Covers
variable {F' : Side} {D : Side} {P₀ : RG.Patch} {M : ℕ} {h : f.val = c.val * P₀.L.val}
  {h' : F'.val = D.val * P₀.L.val} {k : KernelChoices}
variable {T : Tube G (stepped k h)} {T' : Tube G (stepped k h')} {R : RG.Rep G f} {R' : RG.Rep G F'}

/-- **`cost_local` at the flat field.** On a torus and on a cover, with the same patch, kernel, coupling and
vacuum constant, the new vacuum constants differ by the determinant error, exponentially small in
`N ~ period / log²`, plus the gas error, exponentially small in `r / log²`. All constants are those of the
source and know neither torus. The one hypothesis that the source does not supply is `copy`. -/
theorem flat_cost_local (hC : D.val = c.val * M) (he : 2 ≤ c.val) (hT : T' = re T)
    (hβ : R'.beta = R.beta) (hv : R'.v = R.v) {C' : ℝ}
    (H : Cash W α μ L Q o C T R) (H' : Cash W α μ L Q o C' T' R') (χ : Chi)
    (p : Cash.Renewed j a δ e H) (p' : Cash.Renewed j a δ e H') (b : BudgetPoint)
    (hb : b.threshold = Pressure.temp α) {N r : ℕ} (hN : 10 * (N + 1) * radiusB α + 10 < c.val)
    (copy : ∀ x y, Nonempty
      (Copy H.smallAt (H.entriesPool χ 1) H'.smallAt (H'.entriesPool χ 1) r x y)) :
    |Real.log ((stepped k h).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((stepped k h').push R'.beta R'.eval (1 : Config G D)) /
        (Fintype.card (Site D) : ℝ)| ≤
      bonds P₀ G * ((1 - o.gap / o.ample) ^ (N + 1) / (o.gap / o.ample)) +
      2 * (Q.overture L μ α j * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a + e) * (((r : ℝ) - 2 * radiusB α) / (4 * radiusB α + 2)))) := by
  letI : Nonempty (Forest (stepped k h).ratio) := Tree.select (stepped k h).ratio P₀.odd_side
  let O : Forest (stepped k h).ratio := Classical.arbitrary _
  let O' : Forest (stepped k h').ratio := (Lace.project (h := h) (H := h') hC he).repeater O
  let X := prism T α χ o.K (1 : Config G c) O
  let X' : Coat T' O' := (prism T' α χ o.K (1 : Config G D) O').taggedL
    ((Lace.project (h := h) (H := h') hC he).pullTag k X.k)
  have e1 : 4 * (N + 1) * radiusB α = 4 * ((N + 1) * radiusB α) := by ring
  have e2 : 10 * (N + 1) * radiusB α = 10 * ((N + 1) * radiusB α) := by ring
  have e3 : radiusB α ≤ (N + 1) * radiusB α := Nat.le_mul_of_pos_left _ N.succ_pos
  have A : Stellar hC he P α X X' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl⟩, rfl,
    H.laws.data.room, H'.laws.data.room, hT, by omega⟩
  have hm : X.manifest := (flags_flat c α).symm
  have hm' : X'.manifest := (flags_flat D α).symm
  have d := det_local A H H' hm hm' rfl (N := N) (by omega)
  have g := pool_local H H' χ p p' 1 1 copy
  have hdet : X'.blank.plate.det = (prism T' α χ o.K (1 : Config G D) O').blank.plate.det :=
    TreeColor.unafraid X' _ rfl H'.laws.intake.ready
  rw [hdet] at d
  have hvol : volumePart (stepped k h') R' Q.table = volumePart (stepped k h) R Q.table := by
    unfold volumePart; rw [hβ, hv]; rfl
  rw [cost_flat H χ p O b hb, cost_flat H' χ p' O' b hb, hvol]
  rw [abs_le] at d g ⊢
  constructor <;> linarith [d.1, d.2, g.1, g.2]

/-- The same for the vacuum constants of any two lawful outputs of the step. -/
theorem flat_vacuum_local (hC : D.val = c.val * M) (he : 2 ≤ c.val) (hT : T' = re T)
    (hβ : R'.beta = R.beta) (hv : R'.v = R.v) {C' : ℝ}
    (H : Cash W α μ L Q o C T R) (H' : Cash W α μ L Q o C' T' R') (χ : Chi)
    (p : Cash.Renewed j a δ e H) (p' : Cash.Renewed j a δ e H') (b : BudgetPoint)
    (hb : b.threshold = Pressure.temp α) {N r : ℕ} (hN : 10 * (N + 1) * radiusB α + 10 < c.val)
    (copy : ∀ x y, Nonempty
      (Copy H.smallAt (H.entriesPool χ 1) H'.smallAt (H'.entriesPool χ 1) r x y))
    {I : RG.Rep G c} {I' : RG.Rep G D} {σ C₀ Λ x w σ' C₀' Λ' x' w' : ℝ}
    (hI : I.Lawful σ C₀ Λ x w) (hI' : I'.Lawful σ' C₀' Λ' x' w')
    (hs : I.eval 1 = (stepped k h).push R.beta R.eval (1 : Config G c))
    (hs' : I'.eval 1 = (stepped k h').push R'.beta R'.eval (1 : Config G D)) :
    |I.v - I'.v| ≤ bonds P₀ G * ((1 - o.gap / o.ample) ^ (N + 1) / (o.gap / o.ample)) +
      2 * (Q.overture L μ α j * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a + e) * (((r : ℝ) - 2 * radiusB α) / (4 * radiusB α + 2)))) := by
  rw [vacuum_eq hI hs, vacuum_eq hI' hs']
  exact flat_cost_local hC he hT hβ hv H H' χ p p' b hb hN copy

end Covers

end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.det_local
#print axioms YangMills.Locality.Source.pool_local
#print axioms YangMills.Locality.Source.flat_cost_local
#print axioms YangMills.Locality.Source.flat_vacuum_local
