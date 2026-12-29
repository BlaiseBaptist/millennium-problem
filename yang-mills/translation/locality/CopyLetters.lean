import CopyPool

/-! # The logarithmic letters on a cover

For every kind of label: its image below, the image of its support, and equality of its factor (`SameVertex`) when
its support lies in a ball that the cover does not wrap. This file has the letters of the action (regular inputs,
path letters of any length, pairs of paths) and the inputs `K`. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter Footprint
open YM.PhysicalNext.Repeat.Deck.Mint
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

section rolls
variable {G : Gauge} {c C : Side} {M : ℕ} (hC : C.val = c.val * M)
local notation "π" => splitter (divides hC)
local notation "W" => normal (divides hC) hC

/-- The images of a pair letter. -/
def pairDown {c C : Side} (g : Site C → Site c) (i : Raw.Pairs C) : Raw.Pairs c := (i.1, i.2.1, g i.2.2.1, i.2.2.2)

lemma signed_image (s : Signed) (J : Support C) :
    (J.image π).image (affine s 0) = (J.image (affine s 0)).image π := by
  rw [image_image, image_image]
  refine image_congr fun j _ => ?_
  simp only [Function.comp_apply, Lattice.affine, add_zero]
  exact usual (divides hC) s j

lemma bundle_cut {d : ℕ} (x : Site C) (A : Fin d → Slot) :
    Paths.bundle (π x) A = (Paths.bundle x A).image π := by
  unfold Paths.bundle
  rw [image_insert, biUnion_image]
  refine congr_arg _ (biUnion_congr rfl fun i _ => ?_)
  change ((A i).stencil.image _) = ((A i).stencil.image _).image _
  rw [image_image]
  exact image_congr fun v _ => ((W).rooted x v).symm

lemma pairFoot_cut (B : ℕ) (T : PathData G) (x : Cell C) (i : ℕ × ℕ) :
    Raw.pairFoot B T (curr π x) i = (Raw.pairFoot B T x i).image π := by
  unfold Raw.pairFoot
  rw [image_union, ← bundle_cut hC, ← ringed hC, image_singleton]; rfl

/-- A pair of path letters has the same value on the cover. -/
lemma pairTail_cut (T : PathData G) (a : Clip) (r d : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : Cell C) (U : Config G c)
    (i : ℕ × ℕ) : Raw.pairTail T a r d t x ((W).links U) i = Raw.pairTail T a r d t (curr π x) U i := by
  have h1 : PathData.kept a t x.1 ((W).links U) ↔ PathData.kept a t (π x.1) U := shot (divides hC) hC U a ht x.1
  have h2 : ∀ j, T.ellTerms x j ((W).links U) = T.ellTerms (curr π x) j U := fun j => by
    unfold PathData.ellTerms Slot.atSite; rw [(W).expansion]; rfl
  unfold Raw.pairTail
  rw [h2, h2]
  exact if_congr (and_congr Iff.rfl h1) rfl rfl

lemma pairValue_cut (T : PathData G) (a : Clip) (r d : ℕ) {t : ℝ} (ht : 0 ≤ t) (b : ℝ) (U : Config G c)
    (i : Raw.Pairs C) : Raw.pairValue T a t r d b ((W).links U) i = Raw.pairValue T a t r d b U (pairDown π i) := by
  unfold Raw.pairValue
  rw [constellation hC i.1 U, pairTail_cut hC T a r d ht]; rfl

lemma translate_cut (hc : 4 < c.val) {D : ℕ} (g : BudgetPoint) (A : ℕ → Atom G D) (b : ℝ) (U : Config G c)
    (i : Raw.Trans C) :
    Raw.translateValue g A b ((W).links U) i = Raw.translateValue g A b U (i.1, π i.2.1, i.2.2) := by
  unfold Raw.translateValue
  rw [constellation hC i.1 U]
  exact congr_arg _ (acts_c hC _ i.2.1 _ hc _ _)

/-- A function cut to the fields without large plaquettes on a set. -/
lemma masked_cut (hc : 4 < c.val) {t : ℝ} {J : Support C} {f' : Config G C → ℝ} {f : Config G c → ℝ} (U : Config G c)
    (hv : f' ((W).links U) = f U) : masked t J f' ((W).links U) = masked t (J.image π) f U := by
  have hq := vigor hC U hc t J
  by_cases h0 : Healthy t J ((W).links U)
  · rw [masked_eq _ _ _ _ h0, masked_eq _ _ _ _ (hq.1 h0), hv]
  · rw [masked_ne _ _ _ _ h0, masked_ne _ _ _ _ fun h1 => h0 (hq.2 h1)]

end rolls

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

/-- The regular input `i'` on the cover is a lift of the regular input `i`. -/
structure RegularLift (V : Lace h H M) (R : RG.Rep G f) (R' : RG.Rep G F) (i' i : ℕ) : Prop where
  support : (R.activities.reg i).support = (R'.activities.reg i').support.image V.high.cut
  value : ∀ U : Config G f, R'.activities.E i' (V.high.links U) = R.activities.E i U

/-- The images of the letters of the action. -/
def rawDown (V : Lace h H M) (ke : ℕ → ℕ) : Raw.LogLetter C F → Raw.LogLetter c f :=
  Sum.map ke (Sum.map (turn_down V) (Sum.map (turn_down V) (Sum.map (turn_down V)
    (Sum.map (pairDown V.high.cut) (pairDown V.low.cut)))))

lemma enlargement_cut (l B : ℕ) (J : Support F) :
    enlargement (decreed h) l B (J.image (L).high.cut) = (enlargement (decreed H) l B J).image (L).low.cut := by
  unfold enlargement
  rw [image_image, show (J.image ((decreed h).parent ∘ (L).high.cut)) = (J.image (decreed H).parent).image (L).low.cut by
    rw [image_image]; exact image_congr fun j _ => (L).position j]
  exact ringed hC _ _

lemma inspected_cut (hf : 4 < f.val) (J : Support F) :
    RG.inspected (J.image (L).high.cut) = (RG.inspected J).image (L).high.cut := voyages (fineP h H hC) hf J

lemma forcedFoot_cut (hf : 4 < f.val) {R : RG.Rep G f} {R' : RG.Rep G F} {i i' : ℕ} (hK : ForcedLift (L) R R' i' i)
    (l B : ℕ) : Raw.forcedFoot (decreed h) l B R i = (Raw.forcedFoot (decreed H) l B R' i').image (L).low.cut := by
  unfold Raw.forcedFoot
  rw [hK.support, inspected_cut hf, enlargement_cut]

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}

/-- The support of the image of a letter is the image of its support. -/
lemma space_cut (hf : 4 < f.val) {R : RG.Rep G f} {R' : RG.Rep G F} (hr : R'.path = R.path) (hT : T' = re T)
    {ke : ℕ → ℕ} (l B : ℕ) (i : Raw.LogLetter C F)
    (hE : ∀ k, i = .inl k → RegularLift (L) R R' k (ke k)) :
    Raw.space T l B R (rawDown (L) ke i) = (Raw.space T' l B R' i).image (L).low.cut := by
  subst hT
  rcases i with i | i | i | i | i | i
  · change Raw.regularFoot (decreed h) l B R (ke i) = (Raw.regularFoot (decreed H) l B R' i).image _
    unfold Raw.regularFoot
    rw [(hE i rfl).support, inspected_cut hf, enlargement_cut]
  · change Raw.atomFoot (decreed h) l B R.path.cubic _ = (Raw.atomFoot (decreed H) l B R'.path.cubic i).image _
    rw [hr]; exact projectionA (h := h) (H := H) hC he l B _ i hf
  · change Raw.atomFoot (decreed h) l B R.path.quartic _ = (Raw.atomFoot (decreed H) l B R'.path.quartic i).image _
    rw [hr]; exact projectionA (h := h) (H := H) hC he l B _ i hf
  · change Raw.atomFoot (decreed h) l B R.path.loop _ = (Raw.atomFoot (decreed H) l B R'.path.loop i).image _
    rw [hr]; exact projectionA (h := h) (H := H) hC he l B _ i hf
  · change (enlargement (decreed h) l B (Raw.pairFoot B R.path (curr (L).high.cut (i.2.2.1, i.2.1)) i.2.2.2)).image _ =
      ((enlargement (decreed H) l B (Raw.pairFoot B R'.path (i.2.2.1, i.2.1) i.2.2.2)).image _).image _
    rw [hr, show Raw.pairFoot B R.path (curr (L).high.cut (i.2.2.1, i.2.1)) i.2.2.2 = _ from
      pairFoot_cut (fineP h H hC) B R.path (i.2.2.1, i.2.1) i.2.2.2]
    rw [show enlargement (decreed h) l B ((Raw.pairFoot B R.path (i.2.2.1, i.2.1) i.2.2.2).image
      (splitter (divides (fineP h H hC)))) = _ from enlargement_cut (hC := hC) (he := he) l B _]
    exact signed_image hC i.1 _
  · change (enlargement (Raw.atOne c) l B (Raw.pairFoot B T.down (curr (L).low.cut (i.2.2.1, i.2.1)) i.2.2.2)).image _ =
      ((enlargement (Raw.atOne C) l B (Raw.pairFoot B T.down (i.2.2.1, i.2.1) i.2.2.2)).image _).image _
    have key : ∀ {c : Side} (J : Support c), enlargement (Raw.atOne c) l B J = halo (l * B) J := fun J => by
      unfold enlargement; rw [show J.image (Raw.atOne _).parent = J by
        ext z; rw [mem_image]; simp [Raw.parent_one]]
    rw [key, key, show Raw.pairFoot B T.down (curr (L).low.cut (i.2.2.1, i.2.1)) i.2.2.2 = _ from
      pairFoot_cut hC B T.down (i.2.2.1, i.2.1) i.2.2.2]
    rw [show halo (l * B) ((Raw.pairFoot B T.down (i.2.2.1, i.2.1) i.2.2.2).image (splitter (divides hC))) = _ from
      ringed hC _ _]
    exact signed_image hC i.1 _

variable {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E} {X' : Coat T' E'}
variable {R : RG.Rep G f} {R' : RG.Rep G F}

/-- The exponent of a letter is the same on the cover. -/
lemma expo_cut (hf : 4 < f.val) (hr : R'.path = R.path) (hp : R'.p = R.p) (hb : R'.beta = R.beta)
    (hw : R'.clip = R.clip) (hθ : 0 ≤ R.p.threshold) (hτ : 0 ≤ Pressure.temp p) (hT : T' = re T) {ke : ℕ → ℕ}
    (U : Config G f) (V : Config G c) (i : Raw.LogLetter C F)
    (hE : ∀ k, i = .inl k → RegularLift (L) R R' k (ke k)) :
    Raw.expo T' p R' ((L).high.links U) ((L).low.links V) i = Raw.expo T p R U V (rawDown (L) ke i) := by
  subst hT
  rcases i with i | i | i | i | i | i
  · change -R'.activities.regularOccurrence R'.p i _ = -R.activities.regularOccurrence R.p (ke i) U
    unfold Activities.regularOccurrence
    rw [hp, (hE i rfl).support]
    exact congr_arg _ (masked_cut (fineP h H hC) hf U ((hE i rfl).value U))
  · change Raw.translateValue R'.p R'.path.cubic (-Raw.orientation * R'.beta) _ i = _
    rw [hr, hp, hb]; exact translate_cut (fineP h H hC) hf _ _ _ U i
  · change Raw.translateValue R'.p R'.path.quartic (-Raw.orientation * R'.beta) _ i = _
    rw [hr, hp, hb]; exact translate_cut (fineP h H hC) hf _ _ _ U i
  · change Raw.translateValue R'.p R'.path.loop (-Raw.orientation) _ i = _
    rw [hr, hp]; exact translate_cut (fineP h H hC) hf _ _ _ U i
  · change Raw.pairValue R'.path R'.clip R'.p.threshold _ 1 (-Raw.orientation * R'.beta) _ i = _
    rw [hr, hp, hb, hw]; exact pairValue_cut (fineP h H hC) _ _ _ _ hθ _ U i
  · change Raw.pairValue T.down T.low (Pressure.temp p) (Pressure.Stores.till p) P.L.val
      (-(-Raw.orientation * R'.beta)) _ i = _
    rw [hb]; exact pairValue_cut hC _ _ _ _ hτ _ V i

lemma enlargement_mono {c f : Side} (q : Ratio c f) {l l' : ℕ} (hl : l ≤ l') (B : ℕ) (J : Support f) :
    enlargement q l B J ⊆ enlargement q l' B J :=
  Lattice.Corona.halo_mono (Nat.mul_le_mul_right B hl) (Finset.Subset.refl _)

lemma space_mono {c f : Side} {S₀ : StepData c f} (T₀ : Tube G S₀) {l l' : ℕ} (hl : l ≤ l') (B : ℕ) (R₀ : RG.Rep G f)
    (i : Raw.LogLetter c f) : Raw.space T₀ l B R₀ i ⊆ Raw.space T₀ l' B R₀ i := by
  rcases i with i | i | i | i | i | i
  · exact enlargement_mono _ hl B _
  all_goals exact image_subset_image (enlargement_mono _ hl B _)

namespace Paired
variable (A : Paired hC he K p X X') {n : ℕ} {x : Site C}
include A

/-- **The letters of the action have the same factor on the cover**, for paths of any length. -/
theorem inhale_lift (hr : R'.path = R.path) (hp : R'.p = R.p) (hb : R'.beta = R.beta)
    (hw : R'.clip = R.clip) (hθ : 0 ≤ R.p.threshold) (hτ : 0 ≤ Pressure.temp p) {ke : ℕ → ℕ} {l : ℕ} (i : Raw.LogLetter C F)
    (hE : ∀ k, i = .inl k → RegularLift (L) R R' k (ke k)) (hW : Raw.space T' l (radiusB p) R' i ⊆ neighbors n x)
    (hn : 2 * (n + 1) < c.val) (a : ℝ) (u : Directions G f) :
    X'.inhale R' a (Deck.light (L).high.cut u) i = X.inhale R a u (rawDown (L) ke i) := by
  unfold Coat.inhale
  rw [(A.glass u).2.2, A.views, A.reached, A.equal, A.D.1, A.D.2,
    expo_cut A.fine4 hr hp hb hw hθ hτ A.tall _ _ i hE, space_cut A.fine4 hr A.tall 0 _ i hE,
    A.enforce ((space_mono T' (Nat.zero_le l) _ R' i).trans hW) hn]

/-- **The input `K` has the same factor on the cover.** -/
theorem bag_same {i i' : ℕ} (hK : ForcedLift (L) R R' i' i) {l : ℕ}
    (hW : Raw.forcedFoot (decreed H) l (radiusB p) R' i' ⊆ neighbors n x) (hn : 2 * (n + 1) < c.val) (a : ℝ)
    (u : Directions G f) : X'.bag R' a (Deck.light (L).high.cut u) i' = X.bag R a u i := by
  unfold Coat.bag
  rw [(A.glass u).2.2, hK.value, A.D.1, A.D.2]
  refine congr_arg _ ((A.enforce ((enlargement_mono _ (Nat.zero_le l) _ _).trans hW) hn (2 * a) u).trans ?_)
  exact congr_arg (fun D => X.enforce (2 * a) u (X.plaza D)) (forcedFoot_cut A.fine4 hK 0 (radiusB p)).symm

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Paired.inhale_lift
#print axioms YangMills.Locality.Source.Paired.bag_same
