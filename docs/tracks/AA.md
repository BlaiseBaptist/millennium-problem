# Track AA: SU(2) as SO(3) coupled to ℤ₂ gauge variables

Status: decomposition and one comparison proved. The comparison bounds centre-charged observables
only; it gives nothing for the defect. Files: `YangMills/TrackAA/{Z2,Decomp,Wilson}.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound` only. No `sorry`.

## Proved

Notation: `Γ = Link X → ℤˣ`, `χP p σ` = product of `σ` around plaquette `p`,
`kap β U p = β (1/d) Re tr U_p`, `wt χ K σ = exp (∑ p, K p χ_p(σ))`, `Zs = ∑ σ, wt`,
`num χ K ψ = ∑ σ, ψ(σ) wt`, `ev = num / Zs`. `G` is any `UGroup d` with `-1 ∈ G`; `X` any finite
lattice.

ℤ₂ models with couplings of any sign (`Z2.lean`, abstract finite group and sign characters):

- `abs_num_le` (139): `|J p| ≤ K p` for all `p` gives `|num J ψ| ≤ num K ψ`. Griffiths I is
  `num_nonneg`; `Zs_le`: `Zs J ≤ Zs K`.
- `ginibre` (191): `|J| ≤ K` gives `|num J ψ| * Zs K ≤ num K ψ * Zs J`.
- `abs_ev_le` (199): `|J| ≤ K` gives `|ev J ψ| ≤ ev K ψ`. Contains Griffiths II monotonicity.
- `num_twist`, `abs_ev_unfrustrated` (245): if `J p = A p * χ_p(η)` with `A ≥ 0`, then
  `|ev J ψ| = ev A ψ`. The signs of `tr U_p` cost something only through their class modulo
  coboundaries, i.e. through ℤ₂ monopoles and thin vortex flux.

Decomposition (`Decomp.lean`), no condition on `β`:

- `act_map` (196): Haar measure is invariant under `U_ℓ ↦ σ_ℓ U_ℓ`.
- `boltz_act` (176): `boltz β (σU) = exp (-β|P|) * wt χP (kap β U) σ`.
- `master` (235): `∫ F e^{-S} = exp (-β|P|) |Γ|⁻¹ ∫ ∑ σ, F (σU) wt χP (kap β U) σ dU`.
- `partition_decomp` (252), `ZqG_su2_decomp` (265):
  `ZqG su2 β N = exp (-β|P|) |Γ|⁻¹ ∫ Zs χP (kap β U) dU` for every box with positive sides.

Comparison (`Wilson.lean`), `β ≥ 0`:

- `odd_eq` (81): for `F` of ℤ₂ charge `ψ`, `|F| ≤ 1`, and integrable centre-blind `ρ`:
  `∫ F ρ e^{-S} = c₀ ∫ num χP (kap β U) ψ * (F ρ) dU`.
- `odd_comparison` (115): additionally `ρ ≥ 0`:
  `|∫ F ρ e^{-S}| ≤ ev χP (fun _ => β) ψ * ∫ ρ e^{-S}`.
- `wilson_le_Z2` (183), `su2_wilson_le_Z2` (194): for every path `w` (list of oriented links),
  `|∫ wl U w ∂ymMeasureG su2 β| ≤ ev χP (fun _ => β) (loopChar w)`: the SU(2) loop is bounded by
  the loop of the pure ℤ₂ gauge theory at the same `β` on the same box. In our normalization
  (`β ∑ (1 − ½ tr U_p)`) the ℤ₂ coupling is `β`, not `2β`.
- `wilson_eq_signed` (202): `⟨W_w⟩ = ∫ N_w(K(U)) W_w(U) dU / ∫ Zs(K(U)) dU`.
- `AbsDisorder` (221), `absDisorder_self` (228), `wilson_of_absDisorder` (241): see below.

## Assumes

Nothing for the theorems above. `wilson_of_absDisorder` assumes `AbsDisorder G X β κ c`:
`∫ |N_w(K(U))| dU ≤ e^{c|w|} ⟨σ_w⟩_{ℤ₂,κ} ∫ Zs(K(U)) dU` for every path `w`. Proved only for
`κ = β`, `c = 0`.

## Range

- Wilson loops: the bound holds for every `β ≥ 0`. It is an area law only where the 4D ℤ₂ gauge
  theory at coupling `β` has one, at most `β < ½ log(1+√2) ≈ 0.4407`. The ℤ₂ area law itself is
  NOT in Lean (it needs a surface count), so in Lean confinement is conditional on it. This is
  beyond the Lean Dobrushin range `β ≤ 1/100` but below the paper range `β ≤ 0.6246` quoted in
  SEED_CHALLENGE §5. It does not extend the best known range.
- Defect: no range. Nothing is gained.

## Defect versus electric sectors

`odd_comparison` holds with the same right-hand side for every centre-blind reweighting `ρ` of the
measure. The neutral dynamics can be changed at will without changing the bound, so the bound
carries no information on the neutral part `D_0`. At `ψ = 1` it reads `1 ≤ 1` (`ev_one`). For `Z`
itself the comparison gives only `exp(-β|P|) |Γ|⁻¹ ∫ Zs ≤ exp(-β|P|) Zs(β)/|Γ|` (`Zs_le`), a
volume-order one-sided bound. It does not bound `p_el` either: that needs lower bounds on twisted
partition functions (Track H), and for signed couplings `Zs(sK)/Zs(K)` has no monotone
comparison. What is controlled is expectations of centre-charged observables.

## Failed, and the attack on item 4

`AbsDisorder` with `κ` below the ℤ₂ transition is probably FALSE at large `β` (paper argument, not
formalized). By `odd_abs_le` it would bound every odd `F`, e.g. `F = ∏_{p ∈ S} sgn tr U_p` for a
surface `S` spanning `w`. That expectation decays in the area at a rate of order
`P(tr U_p < 0) ~ e^{-cβ}`, while the ℤ₂ rate at `κ` is `-log tanh κ`. So `κ` must grow linearly in
`β`. The reason: at large `β` the couplings `|K_p| ≈ β` freeze the ℤ₂ variables given `U`
(`abs_ev_unfrustrated` is the exact unfrustrated case), and monopoles are exponentially rare. The
area law must come from sign cancellations over the SO(3) variables (thick vortices) in the
numerator of `wilson_eq_signed`; taking absolute values inside the `U` integral discards them.

So the missing statement at large `β` is the signed one:
`|∫ N_w(K(U)) W_w(U) dU| ≤ e^{c|w|} ⟨σ_w⟩_κ ∫ Zs(K(U)) dU` with `κ` below the ℤ₂ transition,
uniformly in the box. By `wilson_eq_signed` this is the area law itself. The decomposition
reduces nothing there. It would imply confinement of fundamental charges, not the seed.

## Next lemma

A ℤ₂ area law in Lean: `ev χP (fun _ => β) (loopChar w) ≤ (C tanh β)^{area}` for rectangular
loops on `QTorus N`, uniformly in `N`. That would make confinement for small `β` unconditional.

## Credit

Mack–Petkova (comparison with ℤ₂), Ginibre (duplicate variables), Griffiths. `neg_one_mem_su2`
is the proof from Track H.
