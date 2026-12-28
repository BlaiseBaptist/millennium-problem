import MassGap.FluxCoverSUSimple

/-! # Every quotient of `SU(N)` by central elements satisfies the assumptions of `FluxCover`

`IsSUQuotient g`: some `SU(N)`, `N ≥ 2`, maps continuously onto `g` and only scalar matrices go to `1`. The matrix form of `g` is arbitrary. For such a group
`quotientCover` gives a `FluxCover` and assumes nothing. `SO3_isSUQuotient` and `PSU_isSUQuotient` are examples; `FluxCoverSUZd.lean` has `SU(N)/Z_d`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.FluxCover.SUn
open Function Set Matrix

variable {m : ℕ} {g : GaugeGroup}

/-- Some `SU(N)` maps continuously onto `g`, with scalar matrices as kernel. -/
def IsSUQuotient (g : GaugeGroup) : Prop := ∃ (m : ℕ) (π : (SU m).image →* g.image), Continuous π ∧ Surjective π ∧
  ∀ u, π u = 1 → ∃ c : ℂ, vl u = c • 1

/-- A scalar matrix in `SU(N)` is one of the central elements. -/
theorem exists_cen {u : (SU m).image} {c : ℂ} (h : vl u = c • 1) : ∃ z, cen m z = u := by
  refine ((PSU.fluxCover m).kernel u).1 (Subtype.ext (Subtype.ext ?_))
  change kr (vl u) (cj (vl u)) = 1
  refine act_inj fun X => ?_
  have h1 := G_mul_star (mem_G u)
  rw [act_kr, cj_transpose, ← kr_one, act_kr, transpose_one, one_mul, mul_one]
  rw [h, smul_mul_assoc, one_mul] at h1
  rw [h, smul_mul_assoc, one_mul, smul_mul_assoc, ← mul_smul_comm, h1, mul_one]

theorem cen_comm (z : ZMod (m + 2)) (u : (SU m).image) : cen m z * u = u * cen m z := (PSU.fluxCover m).central z u

/-- **A quotient of `SU(N)` by central elements has a `FluxCover`.** Nothing is assumed about the covering. -/
def quotientOf (π : (SU m).image →* g.image) (hc : Continuous π) (hs : Surjective π) (hk : ∀ u, π u = 1 → ∃ c : ℂ, vl u = c • 1) :
    YangMills.FluxCover g :=
  have hz : ∀ u : π.ker, ∃ z, cen m z = u.1 := fun u => (hk u.1 u.2).elim fun _ h => exists_cen h
  have hfin : Finite π.ker := Finite.of_injective (fun u => (hz u).choose) fun u v h => Subtype.ext <| by
    rw [← (hz u).choose_spec, ← (hz v).choose_spec]; exact congrArg (cen m) h
  { H := SU m
    π := π
    continuous := hc
    surj := hs
    Z := Additive π.ker
    addCommGroup := { (inferInstance : AddGroup (Additive π.ker)) with
      add_comm := fun u v => Subtype.ext (by
        change u.toMul.1 * v.toMul.1 = v.toMul.1 * u.toMul.1
        obtain ⟨z, h⟩ := hz u.toMul
        rw [← h, cen_comm]) }
    fintype := haveI : Finite (Additive π.ker) := hfin; Fintype.ofFinite _
    ι := fun u => u.toMul.1
    ι_add := fun _ _ => rfl
    ι_inj := fun _ _ h => Subtype.ext h
    central := fun u v => by obtain ⟨z, h⟩ := hz u.toMul; rw [← h, cen_comm]
    kernel := fun u => ⟨fun h => ⟨Additive.ofMul ⟨u, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.toMul.2⟩
    rank := 1
    torus := (PSU.fluxCover m).torus
    torus_add := (PSU.fluxCover m).torus_add
    torus_continuous := (PSU.fluxCover m).torus_continuous
    torus_mem := fun u => by obtain ⟨z, h⟩ := hz u.toMul; rw [← h]; exact (PSU.fluxCover m).torus_mem z
    ext := cubeExt_SU m }

/-- The cover of a quotient of `SU(N)`. -/
def quotientCover (h : IsSUQuotient g) : YangMills.FluxCover g :=
  quotientOf h.choose_spec.choose h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2

theorem PSU_isSUQuotient (m : ℕ) : IsSUQuotient (PSU m) :=
  ⟨m, proj m, (PSU.fluxCover m).continuous, (PSU.fluxCover m).surj, fun u h => by
    obtain ⟨z, rfl⟩ := ((PSU.fluxCover m).kernel u).1 h; exact ⟨_, cen_val z⟩⟩

/-! ## `SO(3)` -/

theorem mem_SU2 (u : (SU 0).image) : u.1 ∈ Sanity.SU2.image := (Sanity.mem_SU2_iff u.1).2 u.2

/-- A group doubly covered by `SU(2)` is a quotient. -/
theorem isSUQuotient_of_double (d : LocalBox.DoubleCover g) : IsSUQuotient g := by
  let j : (SU 0).image →* Sanity.SU2.image := (SU 0).image.subtype.codRestrict _ mem_SU2
  have hj : Surjective j := fun v => ⟨⟨v.1, (Sanity.mem_SU2_iff v.1).1 v.2⟩, rfl⟩
  refine ⟨0, d.π.comp j, d.continuous.comp (continuous_subtype_val.subtype_mk _), d.surj.comp hj, fun u h => ?_⟩
  rcases (d.kernel (j u)).1 h with h | h
  · exact ⟨1, (h : vl u = 1).trans (one_smul _ _).symm⟩
  · exact ⟨-1, (h : vl u = -1).trans (neg_one_smul ℂ (1 : Mat 2)).symm⟩

theorem SO3_isSUQuotient : IsSUQuotient LocalBox.SO3.group := isSUQuotient_of_double LocalBox.SO3.cover

end YangMills.FluxCover.SUn

#print axioms YangMills.FluxCover.SUn.quotientCover
#print axioms YangMills.FluxCover.SUn.SO3_isSUQuotient
#print axioms YangMills.FluxCover.SUn.PSU_isSUQuotient
