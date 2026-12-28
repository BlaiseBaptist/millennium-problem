import YangMills.Target

/-!
# Track E: the Wilson partition function of a finite gauge group as `β → ∞`

For a finite gauge group the partition function is a finite average, and as `β → ∞` it tends to
the fraction of configurations with all plaquettes trivial (`tendsto_partition`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackE

open MeasureTheory Filter Topology YangMillsMassGap YangMillsMassGap.G5A YangMillsMassGap.G5B

variable {d : ℕ} {G : UGroup d} [Finite G.carrier]

theorem haar_singleton (u : G.carrier) :
    (haarG G).real {u} = (Nat.card G.carrier : ℝ)⁻¹ := by
  haveI := Fintype.ofFinite G.carrier
  have h1 : ∀ v : G.carrier, (haarG G).real {v} = (haarG G).real {u} := fun v => by
    have h := measure_preimage_mul (haarG G) (u * v⁻¹) {u}
    have hs : (fun x : G.carrier => u * v⁻¹ * x) ⁻¹' {u} = {v} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        have : u * (v⁻¹ * x) = u * 1 := by rw [← mul_assoc, hx, mul_one]
        exact (inv_mul_eq_one.1 (mul_left_cancel this)).symm
      · rintro rfl; group
    rw [hs] at h
    simp only [Measure.real, h]
  have h2 : ∑ v : G.carrier, (haarG G).real {v} = 1 := by
    rw [sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h2
  rw [Nat.card_eq_fintype_card]
  exact eq_inv_of_mul_eq_one_right h2

variable {Site : Type*} [Lattice4D Site] [Fintype Site]

theorem partition_eq_sum [Fintype (GaugeConfig G Site)] (β : ℝ) :
    partitionG G (Site := Site) β =
      ((Nat.card G.carrier : ℝ) ^ (4 * Fintype.card Site))⁻¹ *
        ∑ U : GaugeConfig G Site, boltz β U := by
  haveI := Fintype.ofFinite G.carrier
  have hs : ∀ U : GaugeConfig G Site, (haarConfigG G (Site := Site)).real {U} =
      ((Nat.card G.carrier : ℝ) ^ (4 * Fintype.card Site))⁻¹ := fun U => by
    have : (haarConfigG G (Site := Site)).real {U} = ∏ ℓ, (haarG G).real {U ℓ} := by
      simp only [Measure.real, haarConfigG, ← Set.univ_pi_singleton U, Measure.pi_pi,
        ENNReal.toReal_prod]
    rw [this, Finset.prod_congr rfl fun ℓ _ => haar_singleton (U ℓ), Finset.prod_const,
      Finset.card_univ, card_link, inv_pow]
  rw [partitionG, integral_fintype (Integrable.of_finite), Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by rw [hs, smul_eq_mul]

/-- **Zero-temperature limit** for a finite gauge group: the fraction of configurations whose
plaquette terms all vanish. -/
theorem tendsto_partition :
    Tendsto (fun β => partitionG G (Site := Site) β) atTop
      (𝓝 ((Nat.card {U : GaugeConfig G Site // ∀ p, plaqTerm U p = 0} : ℝ) /
        (Nat.card G.carrier : ℝ) ^ (4 * Fintype.card Site))) := by
  classical
  haveI := Fintype.ofFinite G.carrier
  haveI : Fintype (GaugeConfig G Site) := Fintype.ofFinite _
  simp_rw [partition_eq_sum, div_eq_inv_mul]
  refine Tendsto.const_mul _ ?_
  have hc : (Nat.card {U : GaugeConfig G Site // ∀ p, plaqTerm U p = 0} : ℝ) =
      ∑ U : GaugeConfig G Site, if ∀ p, plaqTerm U p = 0 then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hc]
  refine tendsto_finsetSum _ fun U _ => ?_
  split_ifs with h
  · have : (fun β => boltz β U) = fun _ => (1 : ℝ) := by
      funext β; simp [boltz, wilsonAction, h]
    rw [this]; exact tendsto_const_nhds
  · push Not at h
    obtain ⟨p, hp⟩ := h
    have hpos : 0 < ∑ p, plaqTerm U p :=
      Finset.sum_pos' (fun q _ => plaqTerm_nonneg U q)
        ⟨p, Finset.mem_univ _, lt_of_le_of_ne (plaqTerm_nonneg U p) (Ne.symm hp)⟩
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hpos)

end YangMills.TrackE
