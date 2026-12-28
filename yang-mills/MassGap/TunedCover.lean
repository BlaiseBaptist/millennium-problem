import MassGap.TunedAlongGroups
import MassGap.CoverSeedMain

/-! # The tuned step for groups that are not simply connected

**The mass gap is not proved.** `TunedStepCover` and `TunedStepAlongG` are **open**.

`yangMillsMassGapStrong_of_tunedStepAlong` asks the tuned step of simply connected groups only, and leaves a second open hypothesis, `LocalDecay`, for the others. Here that second
hypothesis is replaced by the tuned step on the simply connected cover, so one kind of inequality is left for all groups.

The periodic torus of the group itself is not used: it sums over magnetic fluxes and should have `|A|³` nearly equal states. The first weight is not a weight on the cover either. It
is the flux class zero of the given family (`famZ`), whose defect contains `3 log |A|`. All later weights are tuned weights on the cover.

* `seed_of_tunedStepCover`: the inequality gives `ClassSeed`;
* `yangMillsMassGapStrong_of_tunedSteps`: the strong goal for all connected simple groups, from the published theorem and the tuned steps. -/

set_option autoImplicit false
noncomputable section
open YangMillsMassGap
namespace YangMills
open Filter TrackF TrackME TrackTD TunedAlong CoverSeed GradedAll LocalBox

namespace TunedCover
variable {g : GaugeGroup}

/-- The defect of the flux class zero on the torus `2L × (4L)³`: `3 log |A| + 2 log Z₀(2L; 4L) - log Z₀(4L; 4L)`. -/
def classDefect (κ : FiniteCover g) (C : WilsonFamily g) (N p L : ℕ) : ℝ := Syl.A4 (zeroClass (famZ κ C N p)) L (2 * L) (2 * L) (2 * L)

/-- The coupling on the cover: `ρ β + c`. `ρ` is the ratio of the two metrics near `1`. `c` is the bounded shift between two lattice actions at equal physical length. -/
def coverCoupling (C : WilsonFamily g) (ρ c : ℝ) (N p : ℕ) : ℝ := ρ * C.beta N p + c

/-- The tuned weights on the cover. -/
def coverOrbit (κ : FiniteCover g) (C : WilsonFamily g) (ρ c lam R : ℝ) (k₀ k₁ : ℕ) (M : ℝ) (L₀ N p : ℕ) : ℕ → (BoxBridge.toUGroup κ.H).carrier → ℝ :=
  orbitG (BoxBridge.toUGroup κ.H) R (fun n => lam * width k₀ (C.scaleSteps k₁ N) M (coverCoupling C ρ c N p / lam) (endWidthG R L₀ / lam) n) (coverCoupling C ρ c N p)

/-- **OPEN.** The tuned step for a group with a cover. `first`: the class zero of the family against the first tuned weight on the cover. `later`: the inequality of `TunedStepAlongG`, for
the simply connected group `κ.H`. -/
def TunedStepCover (κ : FiniteCover g) (C : WilsonFamily g) (ρ c lam R : ℝ) (k₀ k₁ : ℕ) (M δ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
    (∀ m : ℕ, m + 1 ≤ k₀ + C.scaleSteps k₁ N →
      classDefect κ C N p (2 ^ m * L₀) ≤ max (defectW (BoxBridge.toUGroup κ.H) (coverOrbit κ C ρ c lam R k₀ k₁ M L₀ N p 1) (2 ^ m * L₀)) δ) ∧
    ∀ n m : ℕ, 1 ≤ n → n + m + 1 ≤ k₀ + C.scaleSteps k₁ N →
      defectW (BoxBridge.toUGroup κ.H) (coverOrbit κ C ρ c lam R k₀ k₁ M L₀ N p n) (2 * (2 ^ m * L₀)) ≤
        max (defectW (BoxBridge.toUGroup κ.H) (coverOrbit κ C ρ c lam R k₀ k₁ M L₀ N p (n + 1)) (2 ^ m * L₀)) δ

/-- **`ClassSeed` from the tuned step on the cover.** -/
theorem seed_of_tunedStepCover {κ : FiniteCover g} {C : WilsonFamily g} (reg : WilsonRegularity C) {ρ c lam R M δ : ℝ} {k₀ k₁ L₀ : ℕ} (hρ : 0 < ρ) (hlam : 0 < lam) (hR : 0 < R)
    (hM : 0 < M) (hL₀ : 2 ≤ L₀) (hδ : δ ≤ 0.05) (h : TunedStepCover κ C ρ c lam R k₀ k₁ M δ L₀) : ClassSeed κ C := by
  refine ⟨2 ^ k₀ * 2 ^ (k₁ + 1) * L₀, h.mono fun p hp => (hp.and_eventually ((reg.tendsto_beta ((endWidthG R L₀ - c) / ρ)).and
    (C.denominatorStrict.tendsto_atTop.eventually_ge_atTop 256))).mono ?_⟩
  rintro N ⟨⟨first, later⟩, hβ, hD⟩
  have hD' : 256 ≤ (C.denominator N : ℕ) := hD
  obtain ⟨T, hT⟩ : ∃ T, T = k₀ + C.scaleSteps k₁ N := ⟨_, rfl⟩
  have hm : 0 < C.scaleSteps k₁ N := Nat.add_pos_left (Nat.clog_pos (by norm_num) (by omega)) _
  have he := endWidthG_pos hR L₀
  have hb : endWidthG R L₀ ≤ coverCoupling C ρ c N p := by
    have := (div_le_iff₀ hρ).1 (hβ p)
    unfold coverCoupling; linarith
  have hw : lam * width k₀ (C.scaleSteps k₁ N) M (coverCoupling C ρ c N p / lam) (endWidthG R L₀ / lam) (k₀ + C.scaleSteps k₁ N) = endWidthG R L₀ := by
    rw [width_end hM (div_pos he hlam) (div_le_div_of_nonneg_right hb hlam.le) hm, mul_div_cancel₀ _ hlam.ne']
  have hend : defectW (BoxBridge.toUGroup κ.H) (coverOrbit κ C ρ c lam R k₀ k₁ M L₀ N p T) L₀ ≤ 0.0385 := by
    rw [hT]; exact orbitG_end hR (by omega) hw
  rw [← hT] at first later
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  -- the later steps, from the first tuned weight to the last one
  have t := WilsonFamily.telescope_eq (W := fun n L => defectW (BoxBridge.toUGroup κ.H) (coverOrbit κ C ρ c lam R k₀ k₁ M L₀ N p (n + 1)) L) (δ := δ) (L₀ := L₀) (N := S)
    (fun n m hnm => by
      have := later (n + 1) m (by omega) (by omega)
      rwa [show 2 * (2 ^ m * L₀) = 2 ^ (m + 1) * L₀ by ring] at this) S 0 (by omega)
  have d1 := den_le (C := C) k₁ N
  have d2 := WilsonFamily.two_pow_le_den (C := C) k₁ (N := N) (by omega)
  have e : 2 * (2 ^ S * L₀) = 2 ^ k₀ * 2 ^ C.scaleSteps k₁ N * L₀ := by rw [← pow_add, ← hT]; ring
  have lo : (C.denominator N : ℕ) ≤ 2 ^ S * L₀ := by
    have a : 2 ^ C.scaleSteps k₁ N ≤ 2 ^ (S + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have b : 2 ^ (S + 1) ≤ 2 ^ S * L₀ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hL₀
    exact d1.trans (a.trans b)
  refine ⟨2 ^ S * L₀, by omega, lo, ?_, ?_⟩
  · calc 2 ^ S * L₀ ≤ 2 * (2 ^ S * L₀) := by omega
      _ = 2 ^ k₀ * 2 ^ C.scaleSteps k₁ N * L₀ := e
      _ ≤ 2 ^ k₀ * (2 ^ (k₁ + 1) * (C.denominator N : ℕ)) * L₀ := by gcongr
      _ = _ := by ring
  · exact (first S le_rfl).trans (max_le (t.trans (max_le (hend.trans (by norm_num)) hδ)) hδ)
where
  den_le {C : WilsonFamily g} (k₁ N : ℕ) : (C.denominator N : ℕ) ≤ 2 ^ C.scaleSteps k₁ N := WilsonFamily.den_le_two_pow k₁ N

end TunedCover

open TunedCover

/-- **The strong goal for all connected simple groups, from the tuned step alone.** `published` is the published theorem. `step` (simply connected groups) and `cover` (the others) are
**open**. They ask the same inequality, on simply connected groups only; `cover` has one more first step. -/
theorem yangMillsMassGapStrong_of_tunedSteps (published : PublishedWithPowers)
    (step : ∀ g : GaugeGroup, g.IsSimple → SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g), Strong.Realizes B C →
      ∃ (k₀ k₁ L₀ : ℕ) (R M δ : ℝ), 0 < R ∧ 0 < M ∧ 2 ≤ L₀ ∧ δ ≤ 0.058 ∧ C.TunedStepAlongG (WilsonFamily.couplingScale B.frame) R k₀ k₁ M δ L₀)
    (cover : ∀ (g : GaugeGroup) (hg : g.IsSimple) (hc : g.IsConnected), ¬ SimplyConnectedSpace g.image → ∀ (B : Strong.Maxwell.Reference g) (C : WilsonFamily g),
      Strong.Realizes B C → PowerInsertions C → ∃ (k₀ k₁ L₀ : ℕ) (ρ c lam R M δ : ℝ), 0 < ρ ∧ 0 < lam ∧ 0 < R ∧ 0 < M ∧ 2 ≤ L₀ ∧ δ ≤ 0.05 ∧
        TunedStepCover (univCover hg hc) C ρ c lam R k₀ k₁ M δ L₀) : YangMillsMassGapStrong := by
  intro g hg hc
  obtain ⟨B, C, real, ins⟩ := published g hg
  by_cases hs : SimplyConnectedSpace g.image
  · obtain ⟨k₀, k₁, L₀, R, M, δ, hR, hM, hL₀, hδ, h⟩ := step g hg hs B C real
    obtain ⟨-, lattice, -⟩ := id real
    have hpos : 0 < WilsonFamily.couplingScale B.frame := mul_pos c₀_pos (mul_pos two_pos lattice.toLatticeData.positive)
    exact ⟨B, C, real.withMassGap (real.localDecay_of_seed
      (WilsonFamily.seedAlong_of_tunedStepAlongG lattice.toLatticeData.regular hpos hR hM hL₀ hδ h))⟩
  · obtain ⟨k₀, k₁, L₀, ρ, c, lam, R, M, δ, hρ, hlam, hR, hM, hL₀, hδ, h⟩ := cover g hg hc hs B C real ins
    exact massGapStrongFor_of_box real ins (univCover hg hc) (seed_of_tunedStepCover real.upstream.construction.1 hρ hlam hR hM hL₀ hδ h)

end YangMills

#print axioms YangMills.TunedCover.seed_of_tunedStepCover
#print axioms YangMills.yangMillsMassGapStrong_of_tunedSteps
