import CopyStores

/-! # Covariance, mean and condensation on a cover, with records

The quadratic form of a coat, its regularized inverse, its mean and its condensation energy depend on the records
through the active bonds and the selected rows. For a `Paired` pair of coats they agree with the coat below at
corresponding places. The form itself is reduced to the published case without records
(`form_bare`); the later steps are stated for two matrices that agree near the diagonal. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census
open YM.PhysicalNext.Repeat.Deck.Mint
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

/-- `(a-1)(1+s(a-1))⁻¹` commutes with a change of index. -/
lemma resolvent_submatrix {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    (a : Matrix J J ℝ) (s : ℝ) : (a.submatrix e e - 1) * (1 + s • (a.submatrix e e - 1))⁻¹ =
      ((a - 1) * (1 + s • (a - 1))⁻¹).submatrix e e := by
  have h1 : a.submatrix e e - 1 = (a - 1).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  have h2 : 1 + s • (a - 1).submatrix e e = (1 + s • (a - 1)).submatrix e e := by
    ext i j; simp [Matrix.one_apply]
  rw [h1, h2, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv]

lemma principal_sub {I : Type} [Fintype I] [DecidableEq I] (W : Finset I) (a : Matrix I I ℝ) :
    Batch.principal W (a - 1) = Batch.principal W a - 1 := by
  ext i j; simp [Batch.principal, Matrix.one_apply]

lemma principal_glide {I : Type} [Fintype I] [DecidableEq I] (W : Finset I) (a : Matrix I I ℝ) (s : ℝ) :
    Batch.principal W (glide a s) = 1 + s • (Batch.principal W a - 1) := by
  ext i j; simp [Batch.principal, glide, Matrix.one_apply]

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
  {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio}
  {X : Coat T E} {X' : Coat T' E'}

/-- The form with records is the form without them, cut to selected rows and active bonds. -/
lemma form_bare {c f : Side} {S₀ : StepData c f} {T₀ : Tube G S₀} {F₀ : Forest S₀.ratio} (Z : Coat T₀ F₀)
    (hf : K.Funds S₀ T₀) (i : Coat.Target c f G) (j : Tubular f G) :
    Z.form i j = if Z.selected i.1.1 (spot S₀ i.1.2) ∧ Z.Hot j.1 then
      Coat.form (T := T₀) { Z with seeds := ⟨∅, ∅, ∅⟩ } i j else 0 := by
  obtain ⟨a, b, hb, -⟩ := hf.feeds
  by_cases hj : Z.Hot j.1
  swap; · rw [Z.cold j hj hb, if_neg (fun h => hj h.2)]
  have hz : Coat.lens Z (sing j) = Coat.lens (T := T₀) { Z with seeds := ⟨∅, ∅, ∅⟩ } (sing j) := by
    funext b
    unfold Coat.lens
    by_cases hbj : b = j.1
    · subst hbj
      rw [if_pos hj, if_pos]
      exact ⟨hj.1, by simp [Shell.frozen, Pressure.Stores.dome, Pressure.Stores.place, halo]⟩
    · rw [show sing j b = (0 : G.Color) from Pi.single_eq_of_ne hbj _]; simp
  by_cases hs : Z.selected i.1.1 (spot S₀ i.1.2)
  swap
  · rw [if_neg (fun h => hs h.1)]
    unfold Coat.form; rw [of_apply]; unfold stand Coat.motion; rw [if_neg hs]
    change scale * (0 : ℝ) = 0; ring
  rw [if_pos ⟨hs, hj⟩]
  unfold Coat.form; rw [of_apply, of_apply]; unfold stand Coat.motion
  rw [if_pos hs, if_pos (by simp [Coat.selected, Shell.Inside, Pressure.Stores.dome, Pressure.Stores.place, halo]),
    hz]

namespace Paired
variable (A : Paired hC he K p X X')
include A

/-- The form is the same on the cover for a row and a bond that are close, and vanishes otherwise. -/
lemma form : Nary (divides hC) (Stellar.target (L)) (seed (L)) (aim (Y)) (along (Y)) (aim (S)) (along (S))
    X'.form X.form (radiusB p / 4) := by
  have N := A.bare.radiant
  have f' := form_bare X' A.wall.accepted
  have f₀ := form_bare X A.old.accepted
  refine ⟨N.warps, N.wefts, N.fits, fun i j hij => ?_, fun i j hij => N.old i j ?_, fun i j hij => N.new i j ?_⟩
  · rw [f', f₀]
    refine if_congr (and_congr ?_ (A.hot j.1)) (N.pays i j hij) rfl
    rw [A.selected]; exact iff_of_eq (congr_arg _ (spot_cut i.1.2).symm)
  · intro h0; rw [f'] at hij; exact hij (by split <;> [exact h0; rfl])
  · intro h0; rw [f₀] at hij; exact hij (by split <;> [exact h0; rfl])

/-- The form at any distance below half the period. -/
lemma form_wide {m : ℕ} (hm : 2 * m < c.val) (i : Coat.Target C F G) (j : Tubular F G)
    (hs : separation (aim (Y) i) (along (Y) j) ≤ m) :
    X'.form i j = X.form (Stellar.target (L) i) (seed (L) j) := by
  have N := A.form
  by_cases hn : separation (aim (Y) i) (along (Y) j) ≤ radiusB p / 4
  · exact N.pays i j hn
  rw [not_ne_iff.mp (mt (N.old i j) hn), not_ne_iff.mp (mt (N.new _ _) _)]
  rw [← N.warps.footing, ← N.wefts.footing, ← teaches (divides hC) _ _ (by omega)]; exact hn

/-- The completed quadratic form near the diagonal. -/
lemma plate {D : ℕ} (hD : 2 * (D + radiusB p) < c.val) (i j : Tubular F G)
    (hs : separation (along (Y) i) (along (Y) j) ≤ D) :
    X'.plate i j = X.plate (seed (L) i) (seed (L) j) := by
  have N := A.form
  unfold Coat.plate
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  refine congr_arg₂ (· + ·) ?_ ?_
  · simp only [Matrix.transpose_apply]
    refine N.warps.all (radiusB p / 4) (along (Y) i) N.fits _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
    · rw [not_ne_iff.mp (mt (N.old k i) (by rwa [separation_comm])), zero_mul]
    · rw [N.wefts.footing] at hk
      rw [not_ne_iff.mp (mt (N.new k _) (by rwa [separation_comm])), zero_mul]
    · have h2 := separation_triangle (aim (Y) k) (along (Y) i) (along (Y) j)
      rw [separation_comm] at hk
      rw [N.pays k i hk, A.form_wide (m := D + radiusB p) hD k j (by omega)]
  · unfold Coat.sleepy
    by_cases hij : i = j
    · subst hij
      rw [diagonal_apply_eq, diagonal_apply_eq]
      exact if_congr (A.hot i.1) rfl rfl
    · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ fun h0 => hij ?_]
      exact N.wefts.point (k := D) (by omega) (along (Y) i) i j (by rw [separation_self]; omega) hs h0

lemma bill (i : Tubular F G) : X'.linearBill i = X.linearBill (seed (L) i) := by
  have N := A.form
  unfold Coat.linearBill Matrix.mulVec dotProduct
  simp only [Matrix.transpose_apply]
  refine N.warps.all (radiusB p / 4) (along (Y) i) N.fits _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · rw [not_ne_iff.mp (mt (N.old k i) (by rwa [separation_comm])), zero_mul]
  · rw [N.wefts.footing] at hk
    rw [not_ne_iff.mp (mt (N.new k _) (by rwa [separation_comm])), zero_mul]
  · rw [N.pays k i (by rwa [separation_comm])]
    refine congr_arg _ ?_
    unfold stand; rw [A.priced]; rfl

/-- Matrices that agree near the diagonal have the same window at corresponding places. -/
lemma window {W' : Itinerary.Mat F G} {W : Itinerary.Mat f G}
    (hW : ∀ i j, separation (along (Y) i) (along (Y) j) ≤ 2 * (radiusB p + 2) → W' i j = W (seed (L) i) (seed (L) j))
    (j : Tubular F G) : ∃ e : ↥(X'.shutter.take j) ≃ ↥(X.shutter.take (seed (L) j)),
      (∀ i, (e i).val = seed (L) i.val) ∧
      Batch.principal (X'.shutter.take j) W' = (Batch.principal (X.shutter.take (seed (L) j)) W).submatrix e e := by
  obtain ⟨e, hv⟩ := A.bare.derby j
  refine ⟨e, hv, ?_⟩
  ext a b
  change W' a.val b.val = W (e a).val (e b).val
  rw [show (e a).val = _ from hv a, show (e b).val = _ from hv b]
  refine hW _ _ ((separation_triangle _ (along (Y) j) _).trans ?_)
  have ha := A.bare.loyal a.val j a.2
  have hb := A.bare.loyal b.val j b.2
  rw [separation_comm (along (Y) j)]; omega

/-- The regularized inverse at corresponding places. -/
lemma pad {W' : Itinerary.Mat F G} {W : Itinerary.Mat f G}
    (hW : ∀ i j, separation (along (Y) i) (along (Y) j) ≤ 2 * (radiusB p + 2) → W' i j = W (seed (L) i) (seed (L) j))
    {D : ℕ} (hD : 2 * D < c.val) (i j : Tubular F G) (hs : separation (along (Y) i) (along (Y) j) ≤ D) :
    X'.shutter.pad W' i j = X.shutter.pad W (seed (L) i) (seed (L) j) := by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  have hiff : i ∈ X'.shutter.take j ↔ seed (L) i ∈ X.shutter.take (seed (L) j) := by
    by_cases hc : separation (along (Y) i) (along (Y) j) ≤ radiusB p + 2
    · exact A.bare.grades i j hc
    refine iff_of_false (fun h0 => hc (A.bare.loyal i j h0)) fun h0 => hc ?_
    have h1 := X.shutter.high _ _ h0
    rw [A.D.2, ← hn.footing, ← hn.footing, ← teaches (divides hC) _ _ (by omega)] at h1
    exact h1
  by_cases hi : i ∈ X'.shutter.take j
  swap; · rw [X'.shutter.outside _ _ _ hi, X.shutter.outside _ _ _ (hiff.not.1 hi)]
  obtain ⟨e, hv, hp⟩ := A.window hW j
  have e1 := X'.shutter.inside W' j ⟨i, hi⟩
  have e2 := X.shutter.inside W (seed (L) j) (e ⟨i, hi⟩)
  rw [show (e ⟨i, hi⟩).val = seed (L) i from hv _] at e2
  refine e1.trans (Eq.trans ?_ e2.symm)
  change (Batch.principal (X'.shutter.take j) W')⁻¹ _ _ = (Batch.principal (X.shutter.take (seed (L) j)) W)⁻¹ _ _
  rw [hp, Matrix.inv_submatrix_equiv, Matrix.submatrix_apply]
  exact congr_arg _ (Subtype.ext (hv _))

/-- The logarithm of the local determinant at corresponding places. -/
lemma joint {W' : Itinerary.Mat F G} {W : Itinerary.Mat f G}
    (hW : ∀ i j, separation (along (Y) i) (along (Y) j) ≤ 2 * (radiusB p + 2) → W' i j = W (seed (L) i) (seed (L) j))
    (b : Bond F) : Batch.joint W' X'.shutter b = Batch.joint W X.shutter (curr (L).high.cut b) := by
  unfold Batch.joint Pulse.localBase
  refine sum_congr rfl fun q _ => intervalIntegral.integral_congr fun s _ => ?_
  obtain ⟨e, hv, hp⟩ := A.window hW (b, q)
  change intensity _ _ s 0 (b, q) (b, q) = intensity _ _ s 0 (seed (L) (b, q)) (seed (L) (b, q))
  rw [Batch.perWindow W' X'.shutter (b, q) s rfl (X'.shutter.here _),
    Batch.perWindow W X.shutter (seed (L) (b, q)) s rfl (X.shutter.here _)]
  rw [principal_sub, principal_sub, principal_glide, principal_glide, hp, resolvent_submatrix,
    Matrix.submatrix_apply]
  rw [show e ⟨(b, q), X'.shutter.here _⟩ = ⟨seed (L) (b, q), X.shutter.here _⟩ from Subtype.ext (hv _)]

lemma plate_near (i j : Tubular F G) (hs : separation (along (Y) i) (along (Y) j) ≤ 2 * (radiusB p + 2)) :
    X'.plate i j = X.plate (seed (L) i) (seed (L) j) :=
  A.plate (by have := A.news; omega) i j hs

lemma relating {D : ℕ} (hD : 2 * D < c.val) (i j : Tubular F G)
    (hs : separation (along (Y) i) (along (Y) j) ≤ D) :
    X'.relating i j = X.relating (seed (L) i) (seed (L) j) := by
  unfold Coat.relating frameMean
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [A.pad A.plate_near hD i j hs, A.pad A.plate_near hD j i (by rwa [separation_comm])]

lemma drift (i : Tubular F G) : X'.driftM i = X.driftM (seed (L) i) := by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  unfold Coat.driftM Coat.kernelA
  simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  congr 1
  refine hn.all (radiusB p + 2) (along (Y) i) A.bare.length _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · rw [X'.shutter.thin _ _ _ (by rw [A.D.1, separation_comm]; exact lt_of_not_ge hk), zero_mul]
  · rw [hn.footing] at hk
    rw [X.shutter.thin _ _ _ (by rw [A.D.2, separation_comm]; exact lt_of_not_ge hk), zero_mul]
  · rw [A.pad A.plate_near A.bare.length k i (by rwa [separation_comm]), A.bill]

/-- The mean of the Gaussian field. -/
lemma mean : X'.μ = Deck.light (L).high.cut X.μ := by
  ext x i; exact A.drift (x, i)

/-- The same pair with the coarse field and the records removed. -/
lemma blank : Stellar hC he K p X.blank X'.blank := A.bare.white

lemma condensation (b : Bond F) : X'.condensation b = X.condensation (curr (L).high.cut b) := by
  unfold Coat.condensation
  rw [A.joint A.plate_near, A.joint (W' := X'.blank.plate) (W := X.blank.plate)]
  intro i j hs
  have hn := A.news
  exact A.blank.plank (2 * (radiusB p + 2)) (by omega) (by omega) i j hs

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Paired.relating
#print axioms YangMills.Locality.Source.Paired.mean
#print axioms YangMills.Locality.Source.Paired.condensation
