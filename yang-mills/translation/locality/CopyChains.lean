import CopyLetters

/-! # The letters of the fluctuation integral on a cover

The remaining logarithmic letters: rows, one-bond terms, and the chains of bonds that come from the expansion of
the determinant and of the Gaussian average, of any length. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality.Source
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Finset Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.ConnectedActivityE6.Channel YM.ConnectedActivityE6.Shell
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.SliceRows
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Pulse Shell Census Matter Footprint
open YM.PhysicalNext.Repeat.Deck.Mint Itinerary
open YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open MeasureTheory
open scoped Classical

/-- The image of a chain of bonds. -/
def pathDown {f F : Side} (g : Bond F → Bond f) : {n : ℕ} → Itinerary F n → Itinerary f n
  | 0, _ => ()
  | _ + 1, l => bank (g (next l)) (pathDown g (after l))

lemma arrive_down {f F : Side} (g : Bond F → Bond f) : ∀ {n : ℕ} (i : Bond F) (l : Itinerary F n),
    arrive (g i) (pathDown g l) = g (arrive i l)
  | 0, _, _ => rfl
  | _ + 1, _, l => arrive_down g (next l) (after l)

variable {G : Gauge} {c f C F : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

/-! ## Supports -/

lemma town_cut (B l : ℕ) (b : Bond F) :
    town (S) B l (curr (L).high.cut b) = (town (Y) B l b).image (L).low.cut := by
  unfold town; rw [finish_point (hC := hC) (he := he) (Q := Q) b]; exact ringed hC _ _

lemma visited_cut (B l : ℕ) : ∀ {n : ℕ} (i : Bond F) (k : Itinerary F n),
    visited (S) B l (curr (L).high.cut i) (pathDown (curr (L).high.cut) k) =
      (visited (Y) B l i k).image (L).low.cut
  | 0, i, _ => town_cut B l i
  | _ + 1, i, k => by
    change town (S) B l _ ∪ visited (S) B l (curr (L).high.cut (next k)) (pathDown _ (after k)) =
      (town (Y) B l i ∪ visited (Y) B l (next k) (after k)).image _
    rw [image_union, town_cut, visited_cut B l (next k) (after k)]

lemma sleeve_cut (B l : ℕ) (t : Miniature C F) :
    Coat.sleeve (S) B l (minnow (L) t) = (Coat.sleeve (Y) B l t).image (L).low.cut := by
  rcases t with t | t | t
  · change neighbors (l * B) (rowSite (S) _) = (neighbors (l * B) (rowSite (Y) t)).image _
    have h0 := (swans (Q := Q) (hC := hC) (H := H) (h := h) (he := he)).footing (.inl t)
    rw [show rowSite (S) (Prod.map id (Deck.spo (L)) t) = (L).low.cut (rowSite (Y) t) from h0.symm]
    exact inclined hC _ _
  · exact town_cut B l t
  · exact town_cut B l t

/-- The images of the chains. -/
def ledgerDown {f F : Side} (g : Bond F → Bond f) {u : ℕ} (k : Ledger F u) : Ledger f u :=
  ⟨k.1, g k.2.1, pathDown g k.2.2⟩

def chainDown {f F : Side} (g : Bond F → Bond f) : ChainIndex F → ChainIndex f :=
  Sum.map (ledgerDown g) (Sum.map (ledgerDown g) (Sum.map (ledgerDown g) (Sum.map g (ledgerDown g))))

lemma basisFoot_cut (B l : ℕ) (k : ChainIndex F) :
    basisFoot (S) B l (chainDown (curr (L).high.cut) k) = (basisFoot (Y) B l k).image (L).low.cut := by
  rcases k with k | k | k | k | k
  · exact visited_cut B l k.2.1 k.2.2
  · exact visited_cut B l k.2.1 k.2.2
  · exact visited_cut B l k.2.1 k.2.2
  · exact town_cut B l k
  · exact visited_cut B l k.2.1 k.2.2

lemma arrive_visited {c f : Side} (S₀ : StepData c f) (B l : ℕ) : ∀ {n : ℕ} (i : Bond f) (k : Itinerary f n),
    atEdge S₀ (arrive i k) ∈ visited S₀ B l i k
  | 0, _, _ => city ..
  | _ + 1, _, k => mem_union_right _ (arrive_visited S₀ B l (next k) (after k))

/-! ## Matrices that agree up to a distance -/

/-- `W'` on the cover and `W` below agree at places closer than `D`. -/
def Same (hC : C.val = c.val * M) (he : 2 ≤ c.val) (Q : KernelChoices) (h : f.val = c.val * P.L.val)
    (H : F.val = C.val * P.L.val) (D : ℕ) (W' : Mat F G) (W : Mat f G) : Prop :=
  ∀ i j, separation (along (stepped Q H) i) (along (stepped Q H) j) ≤ D →
    W' i j = W (seed (Lace.project (h := h) (H := H) hC he) i) (seed (Lace.project (h := h) (H := H) hC he) j)

namespace Same
variable {W' V' : Mat F G} {W V : Mat f G} {D w b : ℕ}

lemma mono (A : Same hC he Q h H D W' W) (hw : w ≤ D) : Same hC he Q h H w W' W := fun i j hs => A i j (hs.trans hw)

lemma one (hD : 2 * D < c.val) : Same hC he Q h H D (1 : Mat F G) (1 : Mat f G) := fun i j hs => by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  rw [Matrix.one_apply, Matrix.one_apply]
  refine if_congr ⟨fun h0 => h0 ▸ rfl, fun h0 => ?_⟩ rfl rfl
  exact hn.point hD (along (Y) i) i j (by rw [separation_self]; omega) hs h0

lemma sub (A : Same hC he Q h H D W' W) (B : Same hC he Q h H D V' V) : Same hC he Q h H D (W' - V') (W - V) :=
  fun i j hs => by rw [Matrix.sub_apply, Matrix.sub_apply, A i j hs, B i j hs]
lemma add (A : Same hC he Q h H D W' W) (B : Same hC he Q h H D V' V) : Same hC he Q h H D (W' + V') (W + V) :=
  fun i j hs => by rw [Matrix.add_apply, Matrix.add_apply, A i j hs, B i j hs]
lemma neg (A : Same hC he Q h H D W' W) : Same hC he Q h H D (-W') (-W) :=
  fun i j hs => by rw [Matrix.neg_apply, Matrix.neg_apply, A i j hs]
lemma smul (A : Same hC he Q h H D W' W) (s : ℝ) : Same hC he Q h H D (s • W') (s • W) :=
  fun i j hs => by rw [Matrix.smul_apply, Matrix.smul_apply, A i j hs]
lemma glide (A : Same hC he Q h H D W' W) (hD : 2 * D < c.val) (s : ℝ) :
    Same hC he Q h H D (Window.glide W' s) (Window.glide W s) := (one hD).add ((A.sub (one hD)).smul s)

/-- A product whose second factor has short range. -/
lemma mul (A : Same hC he Q h H (w + b) W' W) (B : Same hC he Q h H b V' V) (hb : 2 * b < c.val)
    (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) V' b) (t : ConnectedActivityE6.Thin (along (S)) (along (S)) V b) :
    Same hC he Q h H w (W' * V') (W * V) := fun i j hs => by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine hn.all b (along (Y) j) hb _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_)
  · rw [t' k j (by rw [separation_comm]; exact lt_of_not_ge hk), mul_zero]
  · rw [hn.footing] at hk
    rw [t k _ (by rw [separation_comm]; exact lt_of_not_ge hk), mul_zero]
  · have h1 := separation_triangle (along (Y) i) (along (Y) j) (along (Y) k)
    rw [A i k (by omega), B k j (by rwa [separation_comm])]

/-- Matrices of short range that agree near the diagonal agree at every distance below half the period. -/
lemma widen (A : Same hC he Q h H w W' W) (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) W' w)
    (t : ConnectedActivityE6.Thin (along (S)) (along (S)) W w) (hD : 2 * D < c.val) : Same hC he Q h H D W' W := fun i j hs => by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  by_cases h0 : separation (along (Y) i) (along (Y) j) ≤ w
  · exact A i j h0
  rw [t' i j (lt_of_not_ge h0), t _ _ ?_]
  rw [← hn.footing, ← hn.footing, ← teaches (divides hC) _ _ (by omega)]
  exact lt_of_not_ge h0

/-- The block of a chain. -/
lemma combo {P' : ℕ → Mat F G} {P₀ : ℕ → Mat f G} {n : ℕ} {x : Site C} (B l : ℕ) :
    ∀ {m : ℕ} (i : Bond F) (k : Itinerary F m), (∀ j < m, Same hC he Q h H (2 * n) (P' j) (P₀ j)) →
      visited (Y) B l i k ⊆ neighbors n x →
      Itinerary.combo i k P' = Itinerary.combo (curr (L).high.cut i) (pathDown (curr (L).high.cut) k) P₀
  | 0, _, _, _, _ => rfl
  | m + 1, i, k, hP, hW => by
    change restrict (P' 0) i (next k) * Itinerary.combo (next k) (after k) (fun j => P' (j + 1)) =
      restrict (P₀ 0) (curr (L).high.cut i) (curr (L).high.cut (next k)) *
        Itinerary.combo (curr (L).high.cut (next k)) (pathDown _ (after k)) (fun j => P₀ (j + 1))
    have hW' : visited (Y) B l (next k) (after k) ⊆ neighbors n x := (subset_union_right).trans hW
    rw [combo (P' := fun j => P' (j + 1)) (P₀ := fun j => P₀ (j + 1)) B l (next k) (after k)
      (fun j hj => hP (j + 1) (by omega)) hW']
    congr 1
    ext a b
    refine hP 0 (by omega) (i, a) (next k, b) ?_
    have h1 := (neighbors_mem ..).1 (hW (mem_union_left _ (city (Y) l B i)))
    have h2 := (neighbors_mem ..).1 (hW' (cities (Y) l B (next k) (after k)))
    have h3 := separation_triangle (atEdge (Y) i) x (atEdge (Y) (next k))
    have h4 := separation_comm (atEdge (Y) i) x
    change separation (atEdge (Y) i) (atEdge (Y) (next k)) ≤ _
    omega

/-- The trace of a chain. -/
lemma stamp {P' : ℝ → ℕ → Mat F G} {P₀ : ℝ → ℕ → Mat f G} {n m : ℕ} {x : Site C} (hn : 2 * n < c.val) (B l : ℕ)
    (i : Bond F) (k : Itinerary F m) (hP : ∀ s, ∀ j < m, Same hC he Q h H (2 * n) (P' s j) (P₀ s j))
    (hW : visited (Y) B l i k ⊆ neighbors n x) :
    Itinerary.stamp P' i k = Itinerary.stamp P₀ (curr (L).high.cut i) (pathDown (curr (L).high.cut) k) := by
  unfold Itinerary.stamp Itinerary.checkIn
  refine sum_congr rfl fun a _ => intervalIntegral.integral_congr fun s _ => ?_
  change (if _ then _ else _) = (if _ then _ else _)
  rw [combo B l i k (hP s) hW, arrive_down]
  refine if_congr ⟨fun h0 => congr_arg _ h0, fun h0 => ?_⟩ rfl rfl
  exact (bond_nest (Q := Q) (hC := hC) (he := he) (h := h) (H := H)).point hn x _ _
    ((neighbors_mem ..).1 (hW (arrive_visited (Y) B l i k))) ((neighbors_mem ..).1 (hW (cities (Y) l B i k))) h0

end Same

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {p : ℝ}
  {E : Forest (stepped Q h).ratio} {E' : Forest (stepped Q H).ratio} {X : Coat T E} {X' : Coat T' E'}
variable {R : RG.Rep G f} {R' : RG.Rep G F}

lemma thin_le {c : Side} {I J : Type} {a : I → Site c} {b : J → Site c} {W : Matrix I J ℝ} {d d' : ℕ}
    (t : ConnectedActivityE6.Thin a b W d) (hd : d ≤ d') : ConnectedActivityE6.Thin a b W d' :=
  fun i j hij => t i j (hd.trans_lt hij)

/-- A pair without records is a pair in the sense of `Paired`. -/
lemma of_stellar (A : Stellar hC he K p X X') (hY : E'.drape X'.Y = (L).high.links (E.drape X.Y)) :
    Paired hC he K p X X' :=
  ⟨by rw [show X.seeds = _ from A.snow, show X'.seeds = _ from A.dawn]; exact ⟨by simp, by simp, by simp⟩,
    A.equal, A.reached, A.clips, A.wit, A.views, A.tree, A.reach, hY, A.old, A.wall, A.tall, A.news⟩

namespace Paired
variable (A : Paired hC he K p X X')
include A

lemma blank_pair : Paired hC he K p X.blank X'.blank := of_stellar A.blank A.slices

lemma thin' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) X'.plate (radiusB p / 2) :=
  A.D.1 ▸ X'.span (A.reached.symm ▸ A.wall)
lemma thin : ConnectedActivityE6.Thin (along (S)) (along (S)) X.plate (radiusB p / 2) :=
  A.D.2 ▸ X.span (A.equal.symm ▸ A.old)

/-- The quadratic form agrees at every distance below half the period. -/
lemma plate_same {D : ℕ} (hD : 2 * D < c.val) : Same hC he Q h H D X'.plate X.plate :=
  Same.widen (w := radiusB p / 2) (fun i j hs => A.plate_near i j (by omega)) A.thin' A.thin hD

lemma small : 2 * (2 * (radiusB p + 2)) < c.val := by have := A.news; omega

section windows
variable {W' : Mat F G} {W : Mat f G}

lemma pad_same (hW : Same hC he Q h H (2 * (radiusB p + 2)) W' W) {D : ℕ} (hD : 2 * D < c.val) :
    Same hC he Q h H D (X'.shutter.pad W') (X.shutter.pad W) := fun i j hs => A.pad hW hD i j hs

lemma mean_same (hW : Same hC he Q h H (2 * (radiusB p + 2)) W' W) {D : ℕ} (hD : 2 * D < c.val) :
    Same hC he Q h H D (X'.shutter.frameMean W') (X.shutter.frameMean W) := fun i j hs => by
  unfold frameMean
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  rw [A.pad hW hD i j hs, A.pad hW hD j i (by rwa [separation_comm])]

lemma error_same (hW : ∀ {D : ℕ}, 2 * D < c.val → Same hC he Q h H D W' W)
    (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) W' (radiusB p / 2)) (t : ConnectedActivityE6.Thin (along (S)) (along (S)) W (radiusB p / 2))
    {D : ℕ} (hD : 2 * D < c.val) : Same hC he Q h H D (X'.shutter.error W') (X.shutter.error W) := by
  have hn := A.news
  have d1 := A.D.1
  have d2 := A.D.2
  have e' := thin_le (X'.shutter.stencil W' t') (d' := radiusB p / 2 + (radiusB p + 2)) (by omega)
  have e := thin_le (X.shutter.stencil W t) (d' := radiusB p / 2 + (radiusB p + 2)) (by omega)
  refine Same.widen (w := radiusB p / 2 + (radiusB p + 2)) ?_ e' e hD
  unfold Window.error
  refine Same.sub (Same.mul (b := radiusB p + 2) (hW (by omega)) (A.pad_same (hW A.small) (by omega)) (by omega) ?_ ?_)
    (Same.one (by omega))
  · exact thin_le (X'.shutter.thin W') (by omega)
  · exact thin_le (X.shutter.thin W) (by omega)

lemma flawed_same (hW : ∀ {D : ℕ}, 2 * D < c.val → Same hC he Q h H D W' W)
    (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) W' (radiusB p / 2)) (t : ConnectedActivityE6.Thin (along (S)) (along (S)) W (radiusB p / 2))
    {D : ℕ} (hD : 2 * D < c.val) : Same hC he Q h H D (X'.shutter.flawed W') (X.shutter.flawed W) := by
  have hn := A.news
  have d1 := A.D.1
  have d2 := A.D.2
  have e' := thin_le (X'.shutter.height W' t') (d' := radiusB p / 2 + (radiusB p + 2)) (by omega)
  have e := thin_le (X.shutter.height W t) (d' := radiusB p / 2 + (radiusB p + 2)) (by omega)
  refine Same.widen (w := radiusB p / 2 + (radiusB p + 2)) ?_ e' e hD
  unfold flawed
  refine Same.sub (Same.mul (b := radiusB p + 2) (hW (by omega)) (A.mean_same (hW A.small) (by omega)) (by omega) ?_ ?_)
    (Same.one (by omega))
  · exact thin_le (X'.shutter.width W') (by omega)
  · exact thin_le (X.shutter.width W) (by omega)

/-- The chains of the first kind, for any pair of short-range forms that agree. -/
lemma armA (hW : ∀ {D : ℕ}, 2 * D < c.val → Same hC he Q h H D W' W)
    (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) W' (radiusB p / 2)) (t : ConnectedActivityE6.Thin (along (S)) (along (S)) W (radiusB p / 2))
    {n : ℕ} {x : Site C} (hn : 2 * (2 * n) < c.val) (B l : ℕ) (k : Ledger F 3)
    (hk : receipt (Y) B l 3 k ⊆ neighbors n x) :
    ArmA X'.shutter W' k = ArmA X.shutter W (ledgerDown (curr (L).high.cut) k) := by
  unfold ArmA
  refine Same.stamp (by omega) B l k.2.1 k.2.2 (fun s j _ => ?_) hk
  rcases j with _ | _ | j
  · exact (hW hn).sub (Same.one hn)
  · exact A.pad_same ((hW A.small).glide A.small s) hn
  · exact (A.error_same (fun hD => (hW hD).glide hD s) (Window.Thin.glides _ t' s) (Window.Thin.glides _ t s) hn).neg

lemma armS (hW : ∀ {D : ℕ}, 2 * D < c.val → Same hC he Q h H D W' W)
    (t' : ConnectedActivityE6.Thin (along (Y)) (along (Y)) W' (radiusB p / 2)) (t : ConnectedActivityE6.Thin (along (S)) (along (S)) W (radiusB p / 2))
    {n : ℕ} {x : Site C} (hn : 2 * (2 * n) < c.val) (B l : ℕ) (k : Ledger F 1)
    (hk : receipt (Y) B l 1 k ⊆ neighbors n x) :
    ArmS X'.shutter W' k = ArmS X.shutter W (ledgerDown (curr (L).high.cut) k) := by
  unfold ArmS
  refine Same.stamp (by omega) B l k.2.1 k.2.2 (fun s j _ => ?_) hk
  rcases j with _ | j
  · exact A.flawed_same hW t' t hn
  · exact ((A.flawed_same hW t' t hn).smul s).neg
end windows

/-- The field as a function of the Gaussian variable. -/
lemma raise (β : ℝ) (z : Air f G) :
    X'.liftA β (blow (L) z) = Deck.light (L).high.cut (X.liftA β z) := by
  unfold Coat.liftA; rw [A.mean]; rfl

lemma aperture (β : ℝ) (z : Air f G) (a : ℝ) (i : Bond F) :
    X'.aperture β (blow (L) z) a i = X.aperture β z a (curr (L).high.cut i) := by
  unfold Coat.aperture; rw [A.raise, A.cone]
  exact if_congr (A.hot i) rfl rfl

lemma hatted (β : ℝ) (i : Tubular F G) : X'.hatted β i = X.hatted β (seed (L) i) := by
  have hn := tempnest (G := G) (H := H) (h := h) (Q := Q) hC he
  unfold Coat.hatted
  simp only [Pi.smul_apply, Pi.add_apply, neg_smul]
  rw [A.bill]
  congr 3
  simp only [Matrix.mulVec, dotProduct]
  refine hn.all (radiusB p / 2) (along (Y) i) (by have := A.news; omega) _ _ (fun k hk => ?_) (fun k hk => ?_)
    (fun k hk => ?_)
  · rw [A.thin' i k (lt_of_not_ge hk), zero_mul]
  · rw [hn.footing] at hk; rw [A.thin _ k (lt_of_not_ge hk), zero_mul]
  · rw [A.plate_near i k (by omega), A.drift]

lemma qfirst (β : ℝ) (z : Air f G) (a : ℝ) (i : Bond F) :
    X'.qfirst β (blow (L) z) a i = X.qfirst β z a (curr (L).high.cut i) := by
  unfold Coat.qfirst Coat.qlinear
  rw [A.aperture]
  refine congr_arg _ (sum_congr rfl fun j _ => ?_)
  rw [A.hatted]; rfl

lemma chain {n : ℕ} {x : Site C} (hn : 2 * (2 * n) < c.val) (B l : ℕ) (β : ℝ) (z : Air f G) (a : ℝ)
    (k : Ledger F 2) (hk : receipt (Y) B l 2 k ⊆ neighbors n x) :
    X'.chain β (blow (L) z) a k = X.chain β z a (ledgerDown (curr (L).high.cut) k) := by
  unfold Coat.chain Coat.qunique Coat.circle
  rw [A.aperture, A.aperture]
  change _ * _ * _ = X.aperture β z a (curr (L).high.cut k.2.1) *
    X.aperture β z a (arrive (curr (L).high.cut k.2.1) (pathDown (curr (L).high.cut) k.2.2)) * _
  rw [arrive_down]
  congr 1
  dsimp only [ledgerDown]
  rw [arrive_down]
  rw [Same.combo (P₀ := X.finale k.1) B l k.2.1 k.2.2 (fun j _ => ?_) hk]
  · rfl
  · unfold Coat.finale
    split
    · exact (A.flawed_same A.plate_same A.thin' A.thin hn).neg
    · exact A.plate_same hn

/-- **The chains have the same factor on the cover.** -/
theorem fuel_lift {n : ℕ} {x : Site C} (hn : 2 * (2 * n) < c.val) (B l : ℕ) (a β : ℝ) (z : Air f G)
    (k : ChainIndex F) (hk : basisFoot (Y) B l k ⊆ neighbors n x) :
    X'.fuel a β (blow (L) z) k = X.fuel a β z (chainDown (curr (L).high.cut) k) := by
  have b := A.blank_pair
  rcases k with k | k | k | k | k
  · exact congr_arg (fun t => -t / 2) (A.armA A.plate_same A.thin' A.thin hn B l k hk)
  · exact congr_arg (fun t => t / 2) (A.armA b.plate_same b.thin' b.thin hn B l k hk)
  · exact congr_arg (fun t => t / 2) (A.armS A.plate_same A.thin' A.thin hn B l k hk)
  · exact A.qfirst β z a k
  · exact A.chain hn B l β z a k hk

/-! ## Rows and single bonds -/

lemma light_same (u : Directions G f) (s : Signed) (i : Spot C F) :
    X'.light (Deck.light (L).high.cut u) s i = X.light u s (Deck.spo (L) i) := by
  have hz : ∀ V : Config G c, pull s 0 ((L).low.links V) = (L).low.links (pull s 0 V) :=
    fun V => constellation hC s V
  have hf : pull s 0 ((L).high.links (X.input u)) = (L).high.links (pull s 0 (X.input u)) :=
    constellation (fineP h H hC) s _
  have hp := spun (H := H) hC he (X.input u) X.k s (SectorMeasure.funds_branch A.old.accepted)
  rw [hf] at hp
  unfold Coat.light
  rw [A.extracted, (A.glass u).2.2, A.views, A.reach, A.reached, A.equal, hf, hz]
  exact congr_arg₂ (· - ·) (stems hC he A.tall A.old A.wall (pull s 0 X.V) A.bare.rank i (pull s 0 (X.input u)) hp) rfl

/-- A bond is active and touches the neighbourhood of the records. -/
lemma plaza_dome (d : ℕ) (i : Bond F) :
    i ∈ X'.plaza (X'.seeds.dome d) ↔ curr (L).high.cut i ∈ X.plaza (X.seeds.dome d) := by
  unfold Coat.plaza
  simp only [mem_filter, mem_univ, true_and]
  exact and_congr (A.hot i) (A.stores.voyage A.fine4 d i)

/-- **The one-row and one-bond terms have the same factor on the cover.** -/
theorem short_lift (t : Miniature C F) (β a : ℝ) (u : Directions G f) (O : ChartRatio G) :
    X'.Short (Deck.light (L).high.cut u) O β a t = X.Short u O β a (minnow (L) t) := by
  have h0 := (swans (Q := Q) (hC := hC) (H := H) (h := h) (he := he)).footing t
  have hn := A.news
  rcases t with ⟨s, i⟩ | i | i
  · change X'.speck _ β a (s, i) = X.speck u β a (s, Deck.spo (L) i)
    have h1 : rowSite (S) (s, Deck.spo (L) i) = (L).low.cut (rowSite (Y) (s, i)) := h0.symm
    unfold Coat.speck
    refine if_congr ?_ rfl (congr_arg _ (congr_arg₂ (· + ·) (congr_arg₂ (· * ·) ?_ (A.light_same u s i)) ?_))
    · rw [h1]; unfold Shell.Inside; rw [A.D.1, A.D.2]; exact A.stores.dome A.fine4 _ _
    · unfold Coat.booth
      rw [h1, A.D.1, A.D.2, show neighbors (radiusB p) ((L).low.cut (rowSite (Y) (s, i))) = _ from inclined hC _ _]
      exact A.enforce (Finset.Subset.refl _) (by omega) _ u
    · rw [A.mean]; exact A.extracted s X.μ i
  · change X'.undercurrent i = X.undercurrent (curr (L).high.cut i)
    unfold Coat.undercurrent
    rw [A.D.1, A.D.2, A.condensation]
    exact if_congr (A.stores.voyage A.fine4 _ i) rfl rfl
  · change X'.solo _ O a i = X.solo u O a (curr (L).high.cut i)
    unfold Coat.solo
    rw [A.gentry, A.D.1, A.D.2]
    exact if_congr (and_congr (A.plaza_dome _ i).not (A.hot i)) rfl rfl

end Paired
end YangMills.Locality.Source

#print axioms YangMills.Locality.Source.Paired.fuel_lift
#print axioms YangMills.Locality.Source.Paired.short_lift
#print axioms YangMills.Locality.Source.basisFoot_cut
