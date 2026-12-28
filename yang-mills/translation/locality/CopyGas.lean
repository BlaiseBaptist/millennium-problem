import CopyCover
import CopyLabels
import FlatLocality

/-! # The gas of a torus and of its cover, with the copy proved

`near_copy`: for one published step on a torus and a cover, and every coarse field, the polymers of nonzero activity in a
ball are a copy of those in the ball below, given only that the incoming activities have this property (`InputCopy`).
`flagged_copy`: the same for polymers with flags.
`cover_cost_local`: hence the new vacuum constant is local, without the hypothesis `copy` of `flat_cost_local`.
`common_cost_local`: the same for two periods that need not divide each other.
`first_cost_local`: with no incoming activities there is no hypothesis left on the inputs. -/

set_option autoImplicit false
noncomputable section
namespace YangMills.Locality
namespace Source
open Finset
open YM Function Filter YM.Lattice YM.RG YM.Pressure YM.Tree Matrix YM.Wilson
open YM.Push YM.Push.AbsoluteSums YM.ConnectedActivityE6 YM.ConnectedActivityE6.Coat
open YM.Push.AbsoluteSums.Ursell YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Gas
open YM.Push.AbsoluteSums.Animals YM.ConnectedActivityE6.Matter YM.ConnectedActivityE6.Shell
open YM.Push.SectorMeasure YM.ConnectedActivityE6.Pond YM.Next.Fluctuations.Sector YM.Further.PhysicalPeriodLimitF933 YM.Further.PhysicalPeriodLimitF933.Macrame
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Greenbelt YM.PhysicalNext.Repeat.Deck YM.PhysicalNext.Repeat.Deck.Stellar
open scoped Classical

/-- The average over a cover of a function of the base. -/
lemma cut_average {c C : Side} (hd : c.val ∣ C.val) (g : Site c → ℝ) :
    (∑ x : Site C, g (splitter hd x)) / (Fintype.card (Site C) : ℝ) = (∑ y, g y) / (Fintype.card (Site c) : ℝ) := by
  have h0 : (Fintype.card (Site C) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (Fintype.card (Site c) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : ∀ y : Site c, ∑ x : Site C, g (splitter hd x + y) = ∑ x : Site C, g (splitter hd x) := fun y => by
    obtain ⟨z, rfl⟩ := Macrame.seeds hd y
    simp_rw [← map_add]
    exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => rfl
  have h3 : ∀ x : Site C, ∑ y : Site c, g (splitter hd x + y) = ∑ y, g y := fun x =>
    Fintype.sum_equiv (Equiv.addLeft (splitter hd x)) _ _ fun _ => rfl
  have h4 := Finset.sum_comm (s := (univ : Finset (Site c))) (t := (univ : Finset (Site C)))
    (f := fun y x => g (splitter hd x + y))
  simp_rw [h2, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h4
  rw [div_eq_div_iff h0 h1]; linarith

/-! ## Polymers of nonzero weight -/

section alive
variable {G : Gauge} {c f L₀ : Side} {K : Teller G} {S : StepData c f} {T : Tube G S} {R : RG.Rep G f}
variable {p a W K₀ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}

/-- A polymer of nonzero weight contains no input that vanishes. -/
lemma spawn_alive (H : Cash W p a L₀ J o K₀ T R) (χ : Chi) (V : Config G c) {q : Molecule S}
    (h : H.spawn χ V q ≠ 0) : ∀ i ∈ q, Alive R i := by
  have key : ∀ i ∈ q, (∀ (E : Forest S.ratio) (X : Coat T E) (l : Finset ℕ) (m : ℕ) (z : Air f G),
      X.vertex R J.table W o.a l m z i = 0) → False := by
    intro i hi h0
    apply h
    have h1 : ∀ (E : Forest S.ratio) (X : Coat T E) (l : Finset ℕ) (m : ℕ),
        X.attains R J.table W o.a l m q = 0 := fun E X l m => by
      unfold Coat.attains
      refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)).trans
        (MeasureTheory.integral_zero _ _)
      exact Finset.prod_eq_zero hi (h0 E _ l m s.2)
    unfold Cash.spawn poolA proceedsA amountP Coat.levelMean likely
    simp [h1]
  refine fun i hi => ⟨fun j hj h0 => key i hi fun E X l m z => ?_, fun j hj h0 => key i hi fun E X l m z => ?_⟩
  · subst hj
    change X.bag R o.a (X.liftA R.beta z) j = 0
    unfold Coat.bag
    rw [h0]; exact zero_mul _
  · subst hj
    change Real.exp (X.inhale R o.a (X.liftA R.beta z) (.inl j)) - 1 = 0
    unfold Coat.inhale
    have h1 : Raw.expo T X.x R (X.input (X.liftA R.beta z)) X.V (.inl j) = 0 := by
      change -R.activities.regularOccurrence R.p j _ = 0
      unfold RG.Activities.regularOccurrence RG.masked
      rw [h0]; simp
    rw [h1]; simp
end alive

/-! ## The copy -/

variable {G : Gauge} {c f C F L₀ : Side} {P : Patch} {M : ℕ} {K : Teller G}
variable {h : f.val = c.val * P.L.val} {H : F.val = C.val * P.L.val} {Q : KernelChoices}
variable {hC : C.val = c.val * M} {he : 2 ≤ c.val}

local notation "L" => Lace.project (h := h) (H := H) hC he
local notation "S" => stepped Q h
local notation "Y" => stepped Q H

variable {T : Tube G (stepped Q h)} {T' : Tube G (stepped Q H)} {R : RG.Rep G f} {R' : RG.Rep G F}
variable {p a W K₀ K₁ : ℝ} {J : ConnectedActivityE6.Target G K} {o : ConnectedActivityE6.Target.Order G W}
variable {n : ℕ} {x : Site C} {ke kd : ℕ → ℕ}

/-- A polymer in the ball about `x` without vanishing inputs, and its image below. -/
lemma polymer_down (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (N : InputCopy (L) R R' n x ke kd) {q : Molecule (Y)} (hq : C'.unionP q ⊆ neighbors n x)
    (hal : ∀ i ∈ q, Alive R' i) (χ : Chi) (V : Config G c) :
    C'.spawn χ ((L).low.links V) q = c'.spawn χ V (q.image (heads Q (L) kd (labels (L) ke))) ∧
      c'.unionP (q.image (heads Q (L) kd (labels (L) ke))) = (C'.unionP q).image (L).low.cut := by
  have hs : ∀ i ∈ q, areas R' T' J.halo (radiusB p) i ⊆ neighbors n x := fun i hi =>
    (subset_biUnion_of_mem C'.supportP hi).trans hq
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  have hl : Lifted (L) R R' ke kd q := by
    constructor
    · intro j hj
      exact N.regular j ((hal _ hj).regular j rfl) (regular_root (S₀ := Y) (hs _ hj))
    · intro j hj
      exact N.forced j ((hal _ hj).forced j rfl) (forced_root (S₀ := Y) (hs _ hj))
  refine ⟨entry_lift C' c' I hT hc hn hq (fun i hi j hj hij => labels_inj N (by omega) J.halo (radiusB p) (hs i hi)
    (hs j hj) (hal i hi) (hal j hj) hij) hl χ V, ?_⟩
  unfold Cash.unionP
  rw [image_biUnion, biUnion_image]
  exact biUnion_congr rfl fun i hi => areas_down hf4 I hT J.halo (radiusB p) i
    (fun j hj => hl.regular j (hj ▸ hi)) fun j hj => hl.forced j (hj ▸ hi)

/-- The polymers of a kind `Φ`, such as those without flags or those with flags. -/
abbrev Kind {c f : Side} {S₀ : StepData c f} {T : Tube G S₀} {R : RG.Rep G f} {b : ℝ} (H : Cash W p a L₀ J o b T R)
    (Φ : Molecule S₀ → Prop) := {q : Molecule S₀ // (H.unionP q).Nonempty ∧ Φ q}

lemma flags_down (q : Molecule (Y)) :
    (roster (q.image (heads Q (L) kd (labels (L) ke)))).flags = (roster q).flags.image (L).low.cut := by
  rw [show roster (q.image (heads Q (L) kd (labels (L) ke))) = drop (L) (roster q) from roster_heads ..]; rfl

/-- **The copy.** For one step of the published construction on a torus and on a cover, at every coarse field: the
polymers of nonzero activity in the ball about `x` are a copy of those in the ball about its image. The only hypothesis
on the inputs is that the incoming activities have the same property. -/
theorem kind_copy (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) {Φ' : Molecule (Y) → Prop} {Φ : Molecule (S) → Prop}
    (hΦ : ∀ q, Φ (q.image (heads Q (L) kd (labels (L) ke))) ↔ Φ' q) :
    Nonempty (Copy (fun i : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x =>
        C'.unionP i.1.1) (fun i => C'.spawn χ ((L).low.links V) i.1.1)
      (fun i : Near (fun i : Kind c' Φ => c'.unionP i.1) (fun i => c'.spawn χ V i.1) n ((L).low.cut x) =>
        c'.unionP i.1.1) (fun i => c'.spawn χ V i.1.1) n x ((L).low.cut x)) := by
  have hf4 : 4 < f.val := by
    have hm := P.L.property
    have hh : c.val ≤ f.val := h ▸ Nat.le_mul_of_pos_right _ hm
    omega
  have hB : 0 < radiusB p := lt_of_lt_of_le (by norm_num) c'.laws.data.room.sight.1
  let φ := heads Q (L) kd (labels (L) ke)
  have hmap : ∀ z ∈ neighbors n x, (L).low.cut z ∈ neighbors n ((L).low.cut x) := fun z hz => by
    have h1 := mem_image_of_mem (L).low.cut hz
    rwa [show (neighbors n x).image (L).low.cut = neighbors n ((L).low.cut x) from (inclined hC n x).symm] at h1
  have down := fun (q : Molecule (Y)) (hq : C'.unionP q ⊆ neighbors n x) (hal : ∀ i ∈ q, Alive R' i) =>
    polymer_down C' c' I hT hc hn N hq hal χ V
  have live : ∀ i : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x, ∀ k ∈ i.1.1, Alive R' k := fun i =>
    spawn_alive C' χ _ i.2.1
  refine ⟨{ site := (L).low.cut, root := rfl, maps := hmap
            inj := fun z hz z' hz' h0 => ball_inj (hC := hC) (he := he) (h := h) (H := H) (by omega) hz hz' h0
            label := fun i => ⟨⟨i.1.1.image φ, ?_, ?_⟩, ?_, ?_⟩
            support := fun i _ => (down i.1.1 i.2.2 (live i)).2
            value := fun i _ => (down i.1.1 i.2.2 (live i)).1.symm
            label_inj := fun i _ j _ hij => ?_
            onto := fun j _ => ?_ }⟩
  · rw [(down i.1.1 i.2.2 (live i)).2]; exact i.1.2.1.image _
  · exact (hΦ _).2 i.1.2.2
  · exact fun h0 => i.2.1 ((down i.1.1 i.2.2 (live i)).1.trans h0)
  · change c'.unionP (i.1.1.image φ) ⊆ _
    rw [(down i.1.1 i.2.2 (live i)).2]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    exact hmap y (i.2.2 hy)
  · have h1 : i.1.1.image φ = j.1.1.image φ := congr_arg (fun t => t.1.1) hij
    have near : ∀ (i : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x) (k), k ∈ i.1.1 →
        areas R' T' J.halo (radiusB p) k ⊆ neighbors n x := fun i k hk =>
      (subset_biUnion_of_mem C'.supportP hk).trans i.2.2
    have sub : ∀ (i j : Near (fun i : Kind C' Φ' => C'.unionP i.1) (fun i => C'.spawn χ ((L).low.links V) i.1) n x),
        i.1.1.image φ = j.1.1.image φ → i.1.1 ⊆ j.1.1 := fun i j h1 k hk => by
      obtain ⟨k', hk', h2⟩ := mem_image.mp (h1 ▸ mem_image_of_mem φ hk)
      exact labels_inj N (by omega) J.halo (radiusB p) (near j k' hk') (near i k hk) (live j k' hk') (live i k hk) h2 ▸ hk'
    exact Subtype.ext (Subtype.ext (Finset.Subset.antisymm (sub i j h1) (sub j i h1.symm)))
  · have al := spawn_alive c' χ V j.2.1
    choose g hg h1 h2 using fun k : {k // k ∈ j.1.1} => labels_onto N I hT hf4 (l := J.halo) hB hbig k.1
      ((subset_biUnion_of_mem c'.supportP k.2).trans j.2.2) (al k.1 k.2)
    let q : Molecule (Y) := univ.image g
    have e : q.image φ = j.1.1 := by
      rw [image_image, show φ ∘ g = Subtype.val from funext hg]
      ext k; simp
    have hq : C'.unionP q ⊆ neighbors n x := by
      refine biUnion_subset.mpr fun k hk => ?_
      obtain ⟨k', -, rfl⟩ := mem_image.mp hk
      exact h1 k'
    have hal : ∀ k ∈ q, Alive R' k := fun k hk => by
      obtain ⟨k', -, rfl⟩ := mem_image.mp hk; exact h2 k'
    obtain ⟨d1, d2⟩ := down q hq hal
    change _ = c'.spawn χ V (q.image φ) at d1
    change c'.unionP (q.image φ) = _ at d2
    rw [e] at d1 d2
    refine ⟨⟨⟨q, ?_, ?_⟩, ?_, hq⟩, hq, Subtype.ext (Subtype.ext e)⟩
    · have := j.1.2.1; rw [d2] at this; exact image_nonempty.1 this
    · refine (hΦ q).1 ?_
      rw [show q.image (heads Q (L) kd (labels (L) ke)) = j.1.1 from e]; exact j.1.2.2
    · change C'.spawn χ ((L).low.links V) q ≠ 0
      rw [d1]; exact j.2.1

/-- The copy for polymers without flags: the gas of the step. -/
theorem near_copy (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) :
    Nonempty (Copy (fun i : Near C'.smallAt (C'.entriesPool χ ((L).low.links V)) n x => C'.smallAt i.1)
      (fun i => C'.entriesPool χ ((L).low.links V) i.1)
      (fun i : Near c'.smallAt (c'.entriesPool χ V) n ((L).low.cut x) => c'.smallAt i.1)
      (fun i => c'.entriesPool χ V i.1) n x ((L).low.cut x)) :=
  kind_copy C' c' I hT hc hn hbig N χ V fun q => by rw [flags_down, image_eq_empty]

/-- The copy for polymers with flags: the large fields of the output. -/
theorem flagged_copy (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) :
    Nonempty (Copy (fun i : Near C'.largeAt (C'.depositsPool χ ((L).low.links V)) n x => C'.largeAt i.1)
      (fun i => C'.depositsPool χ ((L).low.links V) i.1)
      (fun i : Near c'.largeAt (c'.depositsPool χ V) n ((L).low.cut x) => c'.largeAt i.1)
      (fun i => c'.depositsPool χ V i.1) n x ((L).low.cut x)) :=
  kind_copy C' c' I hT hc hn hbig N χ V fun q => by rw [flags_down, image_nonempty]

variable {j₀ : ℕ} {δ e a₀ : ℝ}

/-- **The gas of unflagged polymers is local on covers**, at every coarse field and its pull-back. -/
theorem cover_pool_local (C' : Cash W p a L₀ J o K₀ T' R') (c' : Cash W p a L₀ J o K₁ T R) (I : SameInput R R')
    (hT : T' = re T) (hc : 10 * radiusB p + 10 < c.val) (hn : 2 * (2 * n) < c.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) (N : ∀ x, InputCopy (L) R R' n x ke kd) (χ : Chi)
    (V : Config G c) (q' : Cash.Renewed j₀ a₀ δ e C') (q : Cash.Renewed j₀ a₀ δ e c') :
    |Real.log (C'.homesteadPool χ ((L).low.links V)) / (Fintype.card (Site C) : ℝ) -
      Real.log (c'.homesteadPool χ V) / (Fintype.card (Site c) : ℝ)| ≤
      2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a₀ + e) * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2)))) :=
  cover_local (fun i => i.2.1) (fun i => i.2.1) (add_nonneg q.full q.post.le) (C'.first_logsPool χ _ q')
    (c'.first_logsPool χ V q) (L).low.cut (cut_average (divides hC))
    fun x => near_copy C' c' I hT hc hn hbig (N x) χ V

/-- **`cost_local` on covers at the flat field, with no copy assumed.** The hypothesis on the inputs is that the
incoming activities match near every site. -/
theorem cover_cost_local (I : SameInput R R') (hT : T' = re T) (hv : R'.v = R.v)
    (c' : Cash W p a L₀ J o K₁ T R) (C' : Cash W p a L₀ J o K₀ T' R') (χ : Chi)
    (q : Cash.Renewed j₀ a₀ δ e c') (q' : Cash.Renewed j₀ a₀ δ e C') (b : BudgetPoint)
    (hb : b.threshold = Pressure.temp p) {k : ℕ} (hk : 10 * (k + 1) * radiusB p + 10 < c.val)
    (hn : 2 * (2 * n) < c.val) (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val)
    (N : ∀ x, InputCopy (L) R R' n x ke kd) :
    |Real.log ((S).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((Y).push R'.beta R'.eval (1 : Config G C)) / (Fintype.card (Site C) : ℝ)| ≤
      bonds P G * ((1 - o.gap / o.ample) ^ (k + 1) / (o.gap / o.ample)) +
      2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a₀ + e) * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2)))) := by
  letI : Nonempty (Forest (S).ratio) := Tree.select (S).ratio P.odd_side
  let O : Forest (S).ratio := Classical.arbitrary _
  let O' : Forest (Y).ratio := (L).repeater O
  let X := prism T p χ o.K (1 : Config G c) O
  let X' : Coat T' O' := (prism T' p χ o.K (1 : Config G C) O').taggedL ((L).pullTag Q X.k)
  have e1 : 4 * (k + 1) * radiusB p = 4 * ((k + 1) * radiusB p) := by ring
  have e2 : 10 * (k + 1) * radiusB p = 10 * ((k + 1) * radiusB p) := by ring
  have e3 : radiusB p ≤ (k + 1) * radiusB p := Nat.le_mul_of_pos_left _ k.succ_pos
  have A : Deck.Stellar hC he K p X X' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨fun _ => rfl⟩, rfl,
    c'.laws.data.room, C'.laws.data.room, hT, by omega⟩
  have hm : X.manifest := (flags_flat c p).symm
  have hm' : X'.manifest := (flags_flat C p).symm
  have d := det_local A c' C' hm hm' rfl (N := k) (by omega)
  have g := cover_pool_local C' c' I hT (by omega) hn hbig N χ 1 q' q
  rw [show (L).low.links (1 : Config G c) = 1 from rfl, abs_sub_comm] at g
  have hdet : X'.blank.plate.det = (prism T' p χ o.K (1 : Config G C) O').blank.plate.det :=
    TreeColor.unafraid X' _ rfl C'.laws.intake.ready
  rw [hdet] at d
  have hvol : volumePart (Y) R' J.table = volumePart (S) R J.table := by
    unfold volumePart; rw [I.beta, hv]; rfl
  rw [cost_flat c' χ q O b hb, cost_flat C' χ q' O' b hb, hvol]
  rw [abs_le] at d g ⊢
  constructor <;> linarith [d.1, d.2, g.1, g.2]

/-- **A complete special case.** With no incoming activities, as in the first step from the Wilson action, nothing is
assumed about the inputs beyond the same couplings, budget and paths. -/
theorem first_cost_local (I : SameInput R R') (hT : T' = re T) (hv : R'.v = R.v)
    (h1 : R.activities.K = 0) (h2 : R.activities.E = 0) (h3 : R'.activities.K = 0) (h4 : R'.activities.E = 0)
    (hC : C.val = c.val * M) (he : 2 ≤ c.val)
    (c' : Cash W p a L₀ J o K₁ T R) (C' : Cash W p a L₀ J o K₀ T' R') (χ : Chi)
    (q : Cash.Renewed j₀ a₀ δ e c') (q' : Cash.Renewed j₀ a₀ δ e C') (b : BudgetPoint)
    (hb : b.threshold = Pressure.temp p) {k : ℕ} (hk : 10 * (k + 1) * radiusB p + 10 < c.val)
    (hn : 2 * (2 * n) < c.val) (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < c.val) :
    |Real.log ((S).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((Y).push R'.beta R'.eval (1 : Config G C)) / (Fintype.card (Site C) : ℝ)| ≤
      bonds P G * ((1 - o.gap / o.ample) ^ (k + 1) / (o.gap / o.ample)) +
      2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a₀ + e) * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2)))) :=
  cover_cost_local (hC := hC) (he := he) (ke := id) (kd := id) I hT hv c' C' χ q q' b hb hk hn hbig fun x =>
    InputCopy.of_zero _ h1 h2 h3 h4 n x

/-- **Two periods that need not divide each other.** Both are compared with a common cover `C`. -/
theorem common_cost_local {c₂ f₂ : Side} {M₂ : ℕ} {h₂ : f₂.val = c₂.val * P.L.val} {T₂ : Tube G (stepped Q h₂)}
    {R₂ : RG.Rep G f₂} {K₂ : ℝ} {ke₂ kd₂ : ℕ → ℕ} (hC : C.val = c.val * M) (he : 2 ≤ c.val)
    (hC₂ : C.val = c₂.val * M₂) (he₂ : 2 ≤ c₂.val) (I : SameInput R R') (I₂ : SameInput R₂ R')
    (hT : T' = re T) (hT₂ : T' = re T₂) (hv : R'.v = R.v) (hv₂ : R'.v = R₂.v)
    (c' : Cash W p a L₀ J o K₁ T R) (d' : Cash W p a L₀ J o K₂ T₂ R₂) (C' : Cash W p a L₀ J o K₀ T' R') (χ : Chi)
    (q : Cash.Renewed j₀ a₀ δ e c') (q₂ : Cash.Renewed j₀ a₀ δ e d') (q' : Cash.Renewed j₀ a₀ δ e C')
    (b : BudgetPoint) (hb : b.threshold = Pressure.temp p) {k : ℕ}
    (hk : 10 * (k + 1) * radiusB p + 10 < min c.val c₂.val) (hn : 2 * (2 * n) < min c.val c₂.val)
    (hbig : 2 * (n + J.halo * radiusB p + radiusB p + 5) < min c.val c₂.val)
    (N : ∀ x, InputCopy (Lace.project (h := h) (H := H) hC he) R R' n x ke kd)
    (N₂ : ∀ x, InputCopy (Lace.project (h := h₂) (H := H) hC₂ he₂) R₂ R' n x ke₂ kd₂) :
    |Real.log ((S).push R.beta R.eval (1 : Config G c)) / (Fintype.card (Site c) : ℝ) -
      Real.log ((stepped Q h₂).push R₂.beta R₂.eval (1 : Config G c₂)) / (Fintype.card (Site c₂) : ℝ)| ≤
      2 * (bonds P G * ((1 - o.gap / o.ample) ^ (k + 1) / (o.gap / o.ample)) +
      2 * (J.overture L₀ a p j₀ * (1 - 1 / 2)⁻¹) *
        Real.exp (-((a₀ + e) * (((n : ℝ) - 2 * radiusB p) / (4 * radiusB p + 2))))) := by
  have m1 : min c.val c₂.val ≤ c.val := min_le_left _ _
  have m2 : min c.val c₂.val ≤ c₂.val := min_le_right _ _
  have g1 := cover_cost_local (hC := hC) (he := he) I hT hv c' C' χ q q' b hb (hk.trans_le m1) (hn.trans_le m1)
    (hbig.trans_le m1) N
  have g2 := cover_cost_local (hC := hC₂) (he := he₂) I₂ hT₂ hv₂ d' C' χ q₂ q' b hb (hk.trans_le m2)
    (hn.trans_le m2) (hbig.trans_le m2) N₂
  rw [abs_sub_comm] at g2
  refine (abs_sub_le _ _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  ring

end Source
end YangMills.Locality

#print axioms YangMills.Locality.Source.near_copy
#print axioms YangMills.Locality.Source.flagged_copy
#print axioms YangMills.Locality.Source.cover_cost_local
#print axioms YangMills.Locality.Source.first_cost_local
#print axioms YangMills.Locality.Source.common_cost_local
