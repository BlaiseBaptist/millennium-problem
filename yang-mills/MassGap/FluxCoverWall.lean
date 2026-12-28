import MassGap.FluxCoverFlux
import MassGap.FluxReachCount

/-! # A gauge with small links on the walls of a grid, for any finite central cover

As `FluxReachWall.lean`, for the covering group `H` of a `FluxCover` in place of `SU(2)`. Pairs are measured by their distance `nu` to the
diagonal copies of the central elements, and the extension over boxes is `fill`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace YangMills.FluxCover
open Function Finset
open YangMills.LocalBox
open YangMills.FluxReach (Box Bdry Ix up down up_down down_up up_comm sum_up exists_last last last_eq pt pt_up pt_add box_up box_down sum_box
  Grid)
open YangMills.FluxReach.Grid (one_le_dist)

attribute [local instance] imageMetric

/-- Compactness, for the topology of the distance. -/
theorem compactM (h : GaugeGroup) :
    @CompactSpace h.image (imageMetric h).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := compactSpace_image h

variable {g : GaugeGroup} (κ : YangMills.FluxCover g)

/-! ## Pairs up to a common central element -/

/-- Pairs of elements of the covering group. -/
abbrev W := κ.H.image × κ.H.image

/-- The distance of a pair to the pairs `(z, z)` with `z` central over `1`. -/
def nu (w : W κ) : ℝ := (univ : Finset κ.Z).inf' ⟨0, mem_univ _⟩ fun z => dist w.1 (κ.ι z) + dist w.2 (κ.ι z)

variable {κ}

theorem nu_le' (w : W κ) (z : κ.Z) : nu κ w ≤ dist w.1 (κ.ι z) + dist w.2 (κ.ι z) := inf'_le _ (mem_univ z)

theorem nu_eq (w : W κ) : ∃ z, nu κ w = dist w.1 (κ.ι z) + dist w.2 (κ.ι z) := by
  obtain ⟨z, -, h⟩ := exists_mem_eq_inf' (s := (univ : Finset κ.Z)) ⟨0, mem_univ _⟩ fun z => dist w.1 (κ.ι z) + dist w.2 (κ.ι z)
  exact ⟨z, h⟩

/-- The action on the group. -/
def act (w : W κ) (x : κ.H.image) : κ.H.image := w.1 * x * w.2⁻¹

theorem act_mul (w w' : W κ) (x : κ.H.image) : act (w * w') x = act w (act w' x) := by
  simp only [act, Prod.fst_mul, Prod.snd_mul, mul_inv_rev]; group

theorem act_one (x : κ.H.image) : act 1 x = x := by simp [act]

theorem act_inv (w : W κ) (x : κ.H.image) : act w (act w⁻¹ x) = x := by rw [← act_mul, mul_inv_cancel, act_one]

theorem dist_act (w : W κ) (x y : κ.H.image) : dist (act w x) (act w y) = dist x y := by
  rw [act, act, dist_mul_right, dist_mul_left]

theorem nu_nonneg (w : W κ) : 0 ≤ nu κ w := by obtain ⟨z, h⟩ := nu_eq w; rw [h]; positivity

theorem nu_one : nu κ 1 = 0 := le_antisymm ((nu_le' _ 0).trans (by simp [ι_zero])) (nu_nonneg _)

theorem nu_inv (w : W κ) : nu κ w⁻¹ = nu κ w := by
  have h : ∀ w : W κ, nu κ w⁻¹ ≤ nu κ w := fun w => by
    obtain ⟨z, h⟩ := nu_eq w
    refine (nu_le' _ (-z)).trans (le_of_eq ?_)
    rw [h, ι_neg, Prod.fst_inv, Prod.snd_inv, dist_inv_inv, dist_inv_inv]
  refine le_antisymm (h w) ?_
  have := h w⁻¹; rwa [inv_inv] at this

theorem nu_mul (w w' : W κ) : nu κ (w * w') ≤ nu κ w + nu κ w' := by
  obtain ⟨z, h⟩ := nu_eq w
  obtain ⟨z', h'⟩ := nu_eq w'
  have h1 := dist_mul_le' w.1 w'.1 (κ.ι z) (κ.ι z')
  have h2 := dist_mul_le' w.2 w'.2 (κ.ι z) (κ.ι z')
  refine (nu_le' _ (z + z')).trans ?_
  rw [h, h', κ.ι_add, Prod.fst_mul, Prod.snd_mul]; linarith

theorem dist_conj_ι (a b : κ.H.image) (z : κ.Z) : dist (a * b * a⁻¹) (κ.ι z) = dist b (κ.ι z) := by
  have : κ.ι z = a * κ.ι z * a⁻¹ := by rw [← κ.central, mul_inv_cancel_right]
  conv_lhs => rw [this]
  rw [dist_mul_right, dist_mul_left]

theorem nu_conj (w w' : W κ) : nu κ (w * w' * w⁻¹) = nu κ w' := by
  simp only [nu, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, dist_conj_ι]

theorem dist_act_le (w : W κ) (x : κ.H.image) : dist (act w x) x ≤ nu κ w := by
  obtain ⟨z, h⟩ := nu_eq w
  have h1 : κ.ι z * x * (κ.ι z)⁻¹ = x := by rw [κ.central, mul_inv_cancel_right]
  have h2 := dist_mul_le' (w.1 * x) w.2⁻¹ (κ.ι z * x) (κ.ι z)⁻¹
  rw [h1, dist_mul_right, dist_inv_inv] at h2
  rw [h]; exact h2

theorem dist_act_act (w w' : W κ) (x : κ.H.image) : dist (act w x) (act w' x) ≤ nu κ (w * w'⁻¹) := by
  have : act w x = act (w * w'⁻¹) (act w' x) := by rw [← act_mul, inv_mul_cancel_right]
  rw [this]; exact dist_act_le _ _

/-! ## Transport from the corner of a box -/

section Transport
variable {l : ℕ+}

def trN (w : Site l × Axis → W κ) (z : Site l) : ℕ → Ix → W κ
  | 0, _ => 1
  | n + 1, i => trN w z n (down i (last i)) * w (pt z (down i (last i)), last i)

/-- Transport from the corner `z`: along the axis `0` first, then `1`, `2`, `3`. -/
def tr (w : Site l × Axis → W κ) (z : Site l) (i : Ix) : W κ := trN w z (∑ b, i b) i

variable (w : Site l × Axis → W κ) (z : Site l)

theorem tr_zero : tr w z 0 = 1 := by simp [tr, trN]

theorem tr_up {i : Ix} {a : Axis} (h : ∀ b, a < b → i b = 0) : tr w z (up i a) = tr w z i * w (pt z i, a) := by
  have hl : last (up i a) = a := last_eq (by simp [up]) fun b hb => by simp [up, hb.ne', h b hb]
  rw [tr, sum_up, trN, hl, down_up]; rfl

/-- The plaquettes of a box are small. -/
def GoodBox (η : ℝ) (I : Finset Axis) (s : Ix) : Prop :=
  ∀ i ∈ Box I s, ∀ a b, ∀ hab : a < b, a ∈ I → b ∈ I → i a < s a → i b < s b →
    nu κ (coverPlaq w (pt z i, ⟨(a, b), hab⟩)) ≤ η

variable {w z}

/-- The transport is a gauge in which the links are small. -/
theorem tr_flat {η : ℝ} (hη : 0 ≤ η) {I : Finset Axis} {s : Ix} (hg : GoodBox w z η I s) : ∀ (n : ℕ) (i : Ix) (a : Axis),
    (∑ b ∈ univ.filter (a < ·), i b) ≤ n → i ∈ Box I s → a ∈ I → i a < s a →
      nu κ (tr w z i * w (pt z i, a) * (tr w z (up i a))⁻¹) ≤ n * η := by
  intro n
  induction n with
  | zero =>
    intro i a hn hi ha h
    rw [tr_up w z fun b hb => by simpa using sum_eq_zero_iff.1 (Nat.le_zero.1 hn) b (by simpa using hb),
      mul_inv_cancel, nu_one]; simp
  | succ n ih =>
    intro i a hn hi ha h
    by_cases h0 : ∀ b, a < b → i b = 0
    · rw [tr_up w z h0, mul_inv_cancel, nu_one]; positivity
    push Not at h0
    obtain ⟨c, hac, hc⟩ := h0
    have hi0 : i ≠ 0 := fun h => hc (by rw [h]; rfl)
    obtain ⟨b, hb, hbl⟩ := exists_last hi0
    have hab : a < b := hac.trans_le (not_lt.1 fun h => hc (hbl c h))
    obtain ⟨j, rfl⟩ : ∃ j, i = up j b := ⟨down i b, (up_down hb).symm⟩
    have hbI : b ∈ I := by by_contra h; exact hb ((hi b).2 h)
    have hj : j ∈ Box I s := by simpa [down_up] using box_down hi b
    have hjb : j b < s b := by have := (hi b).1; simp [up] at this; omega
    have hja : j a < s a := by simpa [up, hab.ne] using h
    have hbl' : ∀ c, b < c → j c = 0 := fun c hc => by simpa [up, hc.ne'] using hbl c hc
    have hsum : ∑ c ∈ univ.filter (a < ·), j c ≤ n := by
      have : ∑ c ∈ univ.filter (a < ·), up j b c = ∑ c ∈ univ.filter (a < ·), j c + 1 := by
        rw [up, sum_update_of_mem (by simpa using hab), ← add_sum_erase _ j (by simpa using hab : b ∈ univ.filter (a < ·)),
          sdiff_singleton_eq_erase]; omega
      omega
    have ih' := ih j a hsum hj ha hja
    have e1 : tr w z (up j b) = tr w z j * w (pt z j, b) := tr_up w z hbl'
    have e2 : tr w z (up (up j b) a) = tr w z (up j a) * w (pt z j + Pi.single a 1, b) := by
      rw [up_comm, tr_up w z fun c hc => by simpa [up, (hab.trans hc).ne'] using hbl' c hc, pt_up]
    have hp := hg j hj a b hab ha hbI hja hjb
    have e3 : tr w z (up j b) * w (pt z (up j b), a) * (tr w z (up (up j b) a))⁻¹ =
        (tr w z j * (coverPlaq w (pt z j, ⟨(a, b), hab⟩))⁻¹ * (tr w z j)⁻¹) *
          (tr w z j * w (pt z j, a) * (tr w z (up j a))⁻¹) := by
      rw [e1, e2, pt_up]; simp only [coverPlaq]; group
    rw [e3]
    refine (nu_mul _ _).trans ?_
    rw [nu_conj, nu_inv]; push_cast; linarith

/-- Transport through a corner `j₀` of a face. -/
theorem tr_corner {ε : ℝ} {I : Finset Axis} {s : Ix} (hε : ∀ i ∈ Box I s, ∀ a ∈ I, i a < s a →
      nu κ (tr w z i * w (pt z i, a) * (tr w z (up i a))⁻¹) ≤ ε) (j : Ix) :
    ∀ (n : ℕ) (i : Ix), ∑ b, i b = n → j + i ∈ Box I s →
      nu κ (tr w z (j + i) * (tr w z j * tr w (pt z j) i)⁻¹) ≤ n * ε := by
  intro n
  induction n with
  | zero =>
    intro i hn _
    have : i = 0 := by funext b; simpa using sum_eq_zero_iff.1 hn b (mem_univ b)
    rw [this, add_zero, tr_zero, mul_one, mul_inv_cancel, nu_one]; simp
  | succ n ih =>
    intro i hn hi
    have hi0 : i ≠ 0 := fun h => by rw [h] at hn; simp at hn
    obtain ⟨b, hb, hbl⟩ := exists_last hi0
    obtain ⟨k, rfl⟩ : ∃ k, i = up k b := ⟨down i b, (up_down hb).symm⟩
    have hjk : j + up k b = up (j + k) b := by
      funext c; by_cases h : c = b
      · subst h; simp [up, add_assoc]
      · simp [up, h]
    rw [hjk] at hi ⊢
    have hk : j + k ∈ Box I s := by simpa [down_up] using box_down hi b
    have hbI : b ∈ I := by by_contra h; have := (hi b).2 h; simp [up] at this
    have hkb : (j + k) b < s b := by have := (hi b).1; simp only [up, update_self] at this; omega
    have ih' := ih k (by rw [sum_up] at hn; omega) hk
    have h1 := hε _ hk b hbI hkb
    rw [tr_up w (pt z j) fun c hc => by simpa [up, hc.ne'] using hbl c hc, pt_add]
    have e : tr w z (up (j + k) b) * (tr w z j * (tr w (pt z j) k * w (pt z (j + k), b)))⁻¹ =
        (tr w z (j + k) * w (pt z (j + k), b) * (tr w z (up (j + k) b))⁻¹)⁻¹ *
          (tr w z (j + k) * (tr w z j * tr w (pt z j) k)⁻¹) := by group
    rw [e]
    refine (nu_mul _ _).trans ?_
    rw [nu_inv]; push_cast; linarith

end Transport

/-! ## The grid -/

section Grid
variable {l : ℕ+} {M : ℕ} (gr : Grid l M)

/-- A connection in the gauge of a face. -/
def sec (w : Site l × Axis → W κ) (h : Site l → κ.H.image) (z : Site l) (i : Ix) : κ.H.image := act (tr w z i) (h (pt z i))

/-- The slopes on good faces of dimension at most `k` are at most `L / M`. -/
def Flat (w : Site l × Axis → W κ) (η : ℝ) (k L : ℕ) (h : Site l → κ.H.image) : Prop :=
  ∀ (z : Site l) (I : Finset Axis), (∀ a, gr.cut (z a)) → #I ≤ k → GoodBox w z η I (gr.sides z) →
    ∀ i ∈ Box I (gr.sides z), ∀ j ∈ Box I (gr.sides z), dist ((sec w h z i)) ((sec w h z j)) ≤ L / M * dist i j

/-- On one side of the boundary of a good face. -/
theorem side (hM : 0 < M) {w : Site l × Axis → W κ} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {k L : ℕ} {h : Site l → κ.H.image}
    (hf : Flat gr w η k L h) {z : Site l} {I : Finset Axis} (hz : ∀ a, gr.cut (z a)) (hI : #I ≤ k + 1)
    (hg : GoodBox w z η I (gr.sides z)) {a : Axis} (ha : a ∈ I) {i j : Ix} (hi : i ∈ Box I (gr.sides z))
    (hj : j ∈ Box I (gr.sides z)) (hia : i a = 0 ∨ i a = gr.sides z a) (hij : i a = j a) :
    dist ((sec w h z i)) ((sec w h z j)) ≤ (L + 1) / M * dist i j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  by_cases hne : i = j
  · rw [hne, dist_self, dist_self, mul_zero]
  let j₀ : Ix := Pi.single a (i a)
  have hcut : ∀ b, gr.cut (pt z j₀ b) := fun b => by
    by_cases hb : b = a
    · subst hb
      simp only [pt, j₀, Pi.single_eq_same]
      rcases hia with h | h
      · rw [h]; simpa using hz b
      · rw [h]; exact gr.next _ (hz b)
    · simpa [pt, j₀, hb] using hz b
  have hsd : ∀ b, b ≠ a → gr.sides (pt z j₀) b = gr.sides z b := fun b hb => by simp [Grid.sides, pt, j₀, hb]
  have hsplit : ∀ t ∈ Box I (gr.sides z), t a = i a → ∃ t', t = j₀ + t' ∧ t' ∈ Box (I.erase a) (gr.sides (pt z j₀)) := by
    intro t ht hta
    refine ⟨update t a 0, ?_, fun b => ?_⟩
    · funext b; by_cases hb : b = a
      · subst hb; simp [j₀, hta]
      · simp [j₀, hb]
    · by_cases hb : b = a
      · subst hb; simp
      · rw [update_of_ne hb, hsd b hb]
        exact ⟨(ht b).1, fun h' => (ht b).2 fun h'' => h' (mem_erase.2 ⟨hb, h''⟩)⟩
  have hbox : ∀ t' ∈ Box (I.erase a) (gr.sides (pt z j₀)), j₀ + t' ∈ Box I (gr.sides z) := fun t' ht' b => by
    by_cases hb : b = a
    · subst hb
      have h0 : t' b = 0 := (ht' b).2 (notMem_erase _ _)
      simp only [Pi.add_apply, j₀, Pi.single_eq_same, h0, add_zero]
      exact hi b
    · simp only [Pi.add_apply, j₀, Pi.single_eq_of_ne hb, zero_add]
      have := ht' b; rw [hsd b hb] at this
      exact ⟨this.1, fun h' => this.2 fun h'' => h' (mem_of_mem_erase h'')⟩
  have hgood : GoodBox w (pt z j₀) η (I.erase a) (gr.sides (pt z j₀)) := fun t' ht' b c hbc hb hc h1 h2 => by
    have eb := mem_erase.1 hb; have ec := mem_erase.1 hc
    rw [pt_add]
    refine hg _ (hbox t' ht') b c hbc eb.2 ec.2 ?_ ?_
    · rw [hsd b eb.1] at h1; simpa [j₀, eb.1] using h1
    · rw [hsd c ec.1] at h2; simpa [j₀, ec.1] using h2
  have hflat := hf (pt z j₀) (I.erase a) hcut (by rw [card_erase_of_mem ha]; omega) hgood
  have hs : ∀ b, gr.sides z b ≤ 2 * M := fun b => gr.len_le _
  have hε : ∀ i ∈ Box I (gr.sides z), ∀ b ∈ I, i b < gr.sides z b →
      nu κ (tr w z i * w (pt z i, b) * (tr w z (up i b))⁻¹) ≤ (8 * M : ℕ) * η := fun i hi b hb h =>
    tr_flat hη hg _ i b (sum_box hs hi _) hi hb h
  have near : ∀ t' ∈ Box (I.erase a) (gr.sides (pt z j₀)),
      dist ((sec w h z (j₀ + t'))) ((act (tr w z j₀) (sec w h (pt z j₀) t'))) ≤ 64 * M ^ 2 * η := by
    intro t' ht'
    have h1 := tr_corner hε j₀ _ t' rfl (hbox t' ht')
    have h2 : ∑ b, t' b ≤ 8 * M := sum_box (fun b => gr.len_le _) ht' univ
    rw [sec, sec, ← act_mul, pt_add]
    refine (dist_act_act _ _ _).trans (h1.trans ?_)
    have h3 : ((∑ b, t' b : ℕ) : ℝ) ≤ ((8 * M : ℕ) : ℝ) := by exact_mod_cast h2
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    push_cast; ring
  obtain ⟨i', hi', hi''⟩ := hsplit i hi rfl
  obtain ⟨j', hj', hj''⟩ := hsplit j hj hij.symm
  have hd : dist i' j' = dist i j := by
    rw [hi', hj']
    refine le_antisymm ?_ ?_ <;> refine (dist_pi_le_iff dist_nonneg).2 fun b => ?_
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ b)
      simp [Nat.dist_eq]
    · refine le_trans (le_of_eq ?_) (dist_le_pi_dist _ _ b)
      simp [Nat.dist_eq]
  have h1 := near i' hi''
  have h2 := near j' hj''
  have h3 := hflat i' hi'' j' hj''
  rw [← hi'] at h1; rw [← hj'] at h2
  rw [hd] at h3
  have h4 := one_le_dist hne
  have h5 := dist_triangle4 ((sec w h z i)) ((act (tr w z j₀) (sec w h (pt z j₀) i')))
    ((act (tr w z j₀) (sec w h (pt z j₀) j'))) ((sec w h z j))
  rw [dist_act] at h5
  rw [dist_comm] at h2
  have h6 : 128 * M ^ 2 * η ≤ 1 / M * dist i j := by
    have : 128 * M ^ 2 * η ≤ 1 / M := by
      rw [le_div_iff₀ hM']; calc _ = 128 * (M : ℝ) ^ 3 * η := by ring
        _ ≤ 1 := hη'
    exact this.trans (le_mul_of_one_le_right (by positivity) h4)
  rw [add_div, add_mul]; linarith

/-- On the whole boundary of a good face. -/
theorem boundary {m : ℕ} (hm : ∀ x y : κ.H.image, dist x y ≤ m) (hM : 0 < M) {w : Site l × Axis → W κ} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {k L : ℕ} {h : Site l → κ.H.image}
    (hf : Flat gr w η k L h) {z : Site l} {I : Finset Axis} (hz : ∀ a, gr.cut (z a)) (hI : #I ≤ k + 1)
    (hg : GoodBox w z η I (gr.sides z)) {i j : Ix} (hi : i ∈ Bdry I (gr.sides z)) (hj : j ∈ Bdry I (gr.sides z)) :
    dist ((sec w h z i)) ((sec w h z j)) ≤ ((2 * L + 2 + m : ℕ) : ℝ) / M * dist i j := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hi, a, ha, hia⟩ := hi
  obtain ⟨hj, b, hb, hjb⟩ := hj
  have hcast : ((2 * L + 2 + m : ℕ) : ℝ) / M = (L + 1) / M + (L + 1) / M + m / M := by push_cast; ring
  have hpos' : 0 ≤ (m : ℝ) / M * dist i j := by positivity
  have hpos : 0 ≤ ((L : ℝ) + 1) / M * dist i j := by positivity
  rw [hcast, add_mul, add_mul]
  by_cases hij : i a = j a
  · linarith [side gr hM hη hη' hf hz hI hg ha hi hj hia hij]
  by_cases hab : a = b
  · subst hab
    -- opposite sides
    have h1 : (M : ℝ) ≤ dist i j := by
      refine le_trans ?_ (dist_le_pi_dist i j a)
      have hl := gr.le_len _ (hz a)
      have hl' : M ≤ gr.sides z a := hl
      rw [Nat.dist_eq]
      rcases hia with h1 | h1 <;> rcases hjb with h2 | h2 <;> rw [h1, h2] at hij ⊢
      · exact absurd rfl hij
      · rw [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hl'
      · rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hl'
      · exact absurd rfl hij
    have h2 := hm (sec w h z i) (sec w h z j)
    have h3 : (m : ℝ) ≤ m / M * dist i j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM']
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith
  · -- through a common edge
    let q : Ix := update i b (j b)
    have hq : q ∈ Box I (gr.sides z) := fun c => by
      by_cases hc : c = b
      · subst hc; simpa [q] using hj c
      · simpa [q, hc] using hi c
    have h1 := side gr hM hη hη' hf hz hI hg ha hi hq hia (by simp [q, hab])
    have h2 := side gr hM hη hη' hf hz hI hg hb hj hq hjb (by simp [q])
    have d1 : dist i q ≤ dist i j := (dist_pi_le_iff dist_nonneg).2 fun c => by
      by_cases hc : c = b
      · subst hc; simpa [q] using dist_le_pi_dist i j c
      · simp [q, hc]
    have d2 : dist j q ≤ dist i j := (dist_pi_le_iff dist_nonneg).2 fun c => by
      by_cases hc : c = b
      · subst hc; simp [q]
      · simpa [q, hc, dist_comm] using dist_le_pi_dist i j c
    have hc0 : 0 ≤ ((L : ℝ) + 1) / M := by positivity
    rw [dist_comm ((sec w h z j))] at h2
    linarith [dist_triangle ((sec w h z i)) ((sec w h z q)) ((sec w h z j)),
      mul_le_mul_of_nonneg_left d1 hc0, mul_le_mul_of_nonneg_left d2 hc0]

/-- **One more dimension.** -/
theorem step {m : ℕ} (hm : ∀ x y : κ.H.image, dist x y ≤ m) {k L L' : ℕ} (hk : k + 1 ≤ 3) (hLL : L ≤ L')
    (hfill : ∀ (M : ℕ), 0 < M → ∀ (I : Finset Axis), #I ≤ 3 → ∀ s : Axis → ℕ,
      (∀ a ∈ I, M ≤ s a) → (∀ a, s a ≤ 2 * M) → ∀ f : (Axis → ℕ) → κ.H.image,
      (∀ i ∈ Bdry I s, ∀ j ∈ Bdry I s, dist (f i) (f j) ≤ ((2 * L + 2 + m : ℕ) : ℝ) / M * dist i j) →
      ∃ F : (Axis → ℕ) → κ.H.image, (∀ i ∈ Bdry I s, F i = f i) ∧ ∀ i ∈ Box I s, ∀ j ∈ Box I s, dist (F i) (F j) ≤ L' / M * dist i j)
    (hM : 0 < M) {w : Site l × Axis → W κ} {η : ℝ} (hη : 0 ≤ η) (hη' : 128 * M ^ 3 * η ≤ 1) {h : Site l → κ.H.image}
    (hf : Flat gr w η k L h) : ∃ h', Flat gr w η (k + 1) L' h' := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ex : ∀ (z : Site l) (I : Finset Axis), (∀ a, gr.cut (z a)) ∧ #I = k + 1 ∧ GoodBox w z η I (gr.sides z) →
      ∃ F : Ix → κ.H.image, (∀ i ∈ Bdry I (gr.sides z), F i = sec w h z i) ∧
        ∀ i ∈ Box I (gr.sides z), ∀ j ∈ Box I (gr.sides z), dist (F i) (F j) ≤ L' / M * dist i j := by
    rintro z I ⟨hz, hI, hg⟩
    exact hfill M hM I (by omega) (gr.sides z) (fun a _ => gr.le_len _ (hz a)) (fun a => gr.len_le _) (fun i => sec w h z i)
      fun i hi j hj => boundary gr hm hM hη hη' hf hz hI.le hg hi hj
  choose! F hF1 hF2 using ex
  let h' : Site l → κ.H.image := fun x => if #(gr.free x) = k + 1 ∧ GoodBox w (gr.cor x) η (gr.free x) (gr.sides (gr.cor x)) then
    act (tr w (gr.cor x) (gr.co x))⁻¹ (F (gr.cor x) (gr.free x) (gr.co x)) else h x
  refine ⟨h', fun z I hz hI hg => ?_⟩
  have fsub : ∀ i ∈ Box I (gr.sides z), gr.free (pt z i) ⊆ I := fun i hi a ha => by
    by_contra hn
    refine gr.free_of_cut hM (a := a) ?_ ha
    rw [pt, (hi a).2 hn]; simpa using hz a
  rcases Nat.lt_or_ge (#I) (k + 1) with hlt | hge
  · have e : ∀ i ∈ Box I (gr.sides z), sec w h' z i = sec w h z i := fun i hi => by
      have : ¬ (#(gr.free (pt z i)) = k + 1) := by have := card_le_card (fsub i hi); omega
      simp only [sec, h', this, false_and, if_false]
    intro i hi j hj
    rw [e i hi, e j hj]
    refine (hf z I hz (by omega) hg i hi j hj).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hLL) hM'.le
  · have hIk : #I = k + 1 := le_antisymm hI hge
    have hdat := And.intro hz (And.intro hIk hg)
    have e : ∀ i ∈ Box I (gr.sides z), sec w h' z i = F z I i := fun i hi => by
      by_cases hb : i ∈ Bdry I (gr.sides z)
      · obtain ⟨-, a, ha, hia⟩ := hb
        have hcut : gr.cut (pt z i a) := by
          rcases hia with h1 | h1 <;> rw [pt, h1]
          · simpa using hz a
          · exact gr.next _ (hz a)
        have : ¬ (#(gr.free (pt z i)) = k + 1) := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fsub i hi, fun h => gr.free_of_cut hM hcut (h ▸ ha)⟩)
          omega
        rw [hF1 z I hdat i ⟨hi, a, ha, hia⟩]
        simp only [sec, h', this, false_and, if_false]
      · have hin : ∀ a ∈ I, 0 < i a ∧ i a < gr.sides z a := fun a ha => by
          have h1 : ¬ (i a = 0 ∨ i a = gr.sides z a) := fun h => hb ⟨hi, a, ha, h⟩
          push Not at h1
          exact ⟨Nat.pos_of_ne_zero h1.1, lt_of_le_of_ne (hi a).1 h1.2⟩
        have hlt : ∀ a, i a < gr.sides z a := fun a => by
          by_cases ha : a ∈ I
          · exact (hin a ha).2
          · rw [(hi a).2 ha]; exact hM.trans_le (gr.le_len _ (hz a))
        have hc : ∀ a, gr.cor (pt z i) a = z a ∧ gr.co (pt z i) a = i a := fun a =>
          gr.co_eq (hz a) (hlt a) rfl
        have c1 : gr.cor (pt z i) = z := funext fun a => (hc a).1
        have c2 : gr.co (pt z i) = i := funext fun a => (hc a).2
        have c3 : gr.free (pt z i) = I := by
          ext a; simp only [Grid.free, mem_filter, mem_univ, true_and, c2]
          exact ⟨fun h => by by_contra hn; exact h ((hi a).2 hn), fun ha => (hin a ha).1.ne'⟩
        have : h' (pt z i) = act (tr w z i)⁻¹ (F z I i) := by
          simp only [h', c1, c2, c3]; rw [if_pos ⟨hIk, hg⟩]
        rw [sec, this, act_inv]
    intro i hi j hj
    rw [e i hi, e j hj]
    exact hF2 z I hdat i hi j hj

end Grid

/-- **A gauge with small links on all good walls.** -/
theorem exists_section (κ : YangMills.FluxCover g) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, 0 < M ∧ ∃ η : ℝ, 0 < η ∧ ∀ (l : ℕ+) (gr : Grid l M)
    (w : Site l × Axis → W κ), ∃ h : Site l → κ.H.image, ∀ (z : Site l) (I : Finset Axis), (∀ a, gr.cut (z a)) → #I ≤ 3 →
      GoodBox w z η I (gr.sides z) → ∀ i ∈ Box I (gr.sides z), ∀ a ∈ I, i a < gr.sides z a →
        dist ((h (pt z i))) ((act (w (pt z i, a)) (h (pt z (up i a))))) ≤ ε := by
  haveI := compactM κ.H
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ x y : κ.H.image, dist x y ≤ m := by
    obtain ⟨m, hm⟩ := exists_nat_ge (Metric.diam (Set.univ : Set κ.H.image))
    exact ⟨m, fun x y => (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)).trans hm⟩
  have hfill := fill (exists_local κ.H) κ.ext
  obtain ⟨L₁, h₁⟩ := hfill (2 * 0 + 2 + m)
  obtain ⟨L₂, h₂⟩ := hfill (2 * L₁ + 2 + m)
  obtain ⟨L₃', h₃⟩ := hfill (2 * (L₁ + L₂) + 2 + m)
  obtain ⟨L₃, hL₃⟩ : ∃ L, L = L₁ + L₂ + L₃' := ⟨_, rfl⟩
  have mono : ∀ {L L' M : ℕ} {x y : ℝ}, L ≤ L' → 0 ≤ y → x ≤ (L : ℝ) / M * y → x ≤ (L' : ℝ) / M * y :=
    fun h hy hx => hx.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)) hy)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * L₃ / ε)
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
    exact_mod_cast this
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (1 / (128 * (M : ℝ) ^ 3)) (ε / (16 * M)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min (by positivity) (by positivity)
  have hη1 : 128 * M ^ 3 * η ≤ 1 := by
    have : η ≤ 1 / (128 * M ^ 3) := by rw [hη]; exact min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hη2 : 8 * M * η ≤ ε / 2 := by
    have : η ≤ ε / (16 * M) := by rw [hη]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨M, hM0, η, hη0, fun l gr w => ?_⟩
  have f0 : Flat gr w η 0 0 (fun _ => 1) := fun z I _ hI _ i hi j hj => by
    have hI' : I = ∅ := card_eq_zero.1 (Nat.le_zero.1 hI)
    have : i = j := funext fun a => by rw [(hi a).2 (by simp [hI']), (hj a).2 (by simp [hI'])]
    rw [this, dist_self, dist_self, mul_zero]
  obtain ⟨k1, f1⟩ := step gr hm (L' := L₁) (by norm_num) (Nat.zero_le _) h₁ hM0 hη0.le hη1 f0
  obtain ⟨k2, f2⟩ := step gr hm (L' := L₁ + L₂) (by norm_num) (Nat.le_add_right _ _)
    (fun M hM I hI s hs hs' f hf => by
      obtain ⟨F, F1, F2⟩ := h₂ M hM I hI s hs hs' f hf
      exact ⟨F, F1, fun i hi j hj => mono (Nat.le_add_left _ _) dist_nonneg (F2 i hi j hj)⟩) hM0 hη0.le hη1 f1
  obtain ⟨h, f3⟩ := step gr hm (L' := L₃) (by norm_num) (by omega)
    (fun M hM I hI s hs hs' f hf => by
      obtain ⟨F, F1, F2⟩ := h₃ M hM I hI s hs hs' f hf
      exact ⟨F, F1, fun i hi j hj => mono (by omega) dist_nonneg (F2 i hi j hj)⟩) hM0 hη0.le hη1 f2
  refine ⟨h, fun z I hz hI hg i hi a ha hia => ?_⟩
  have hu := box_up hi ha hia
  have h1 := f3 z I hz hI hg i hi _ hu
  have hd : dist i (up i a) ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun b => by
    by_cases hb : b = a
    · subst hb; simp [up, Nat.dist_eq]
    · simp [up, hb]
  have h2 := tr_flat hη0.le hg (8 * M) i a (sum_box (fun b => gr.len_le _) hi _) hi ha hia
  have h3 : (L₃ : ℝ) / M ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hM; rw [div_le_iff₀ hM']; linarith
  have h4 := dist_act_act (tr w z i * w (pt z i, a)) (tr w z (up i a)) (h (pt z (up i a)))
  rw [← dist_act (tr w z i), ← act_mul]
  have h5 := dist_triangle ((act (tr w z i) (h (pt z i)))) ((act (tr w z (up i a)) (h (pt z (up i a)))))
    ((act (tr w z i * w (pt z i, a)) (h (pt z (up i a)))))
  rw [dist_comm ((act (tr w z (up i a)) _))] at h5
  have h6 : (L₃ : ℝ) / M * dist i (up i a) ≤ ε / 2 :=
    (mul_le_of_le_one_right (by positivity) hd).trans h3
  have h7 : ((8 * M : ℕ) : ℝ) * η ≤ ε / 2 := by push_cast; exact hη2
  unfold sec at h1
  linarith


/-! ## Connected sets that avoid the good walls -/

section Walls
open YangMills.FluxReach (co3 cdist_self Cube parts Conn Conn.mem Short Few diam ctr pt_cdist co_le exists_chain chain_short)
variable {l : ℕ+} {M : ℕ} (gr : Grid l M)

/-- The cube lies in a wall whose plaquettes are small. -/
def GoodWall (w : Site l × Axis → W κ) (η : ℝ) (c : Cube l) : Prop :=
  gr.cut (c.1 c.2) ∧ GoodBox w (gr.cor c.1) η (co3 c.2) (gr.sides (gr.cor c.1))

/-- **Connected sets that avoid the good walls are short.** -/
theorem short_walls {c L d : ℕ} (hM : 0 < M) (hL : 4 * (6 * M + 1) + 8 ≤ L) (hc : 8 * (6 * M + 1) + 24 ≤ c)
    (hd : L / 2 ≤ d) (hd' : 2 * M < d) {B : Set (Cube l)} (hB : Few c L B) {w : Site l × Axis → W κ} {η : ℝ}
    (hp : ∀ p : Site l × Directions, ¬ nu κ (coverPlaq w p) ≤ η → ∃ K ∈ parts B, ∀ a, cdist (p.1 a) (ctr K a) ≤ diam K + 1) :
    Short d {e | ¬ GoodWall gr w η e} := by
  classical
  -- the cube is near a bad cube
  let Near : Cube l → Prop := fun e => ∃ K ∈ parts B, ∀ a, cdist (e.1 a) (ctr K a) ≤ diam K + (6 * M + 1)
  -- the cube lies inside the block `z`, all walls of which are good
  let Inn : Site l → Cube l → Prop := fun z e => gr.cor e.1 = z ∧ ¬ gr.cut (e.1 e.2) ∧ (∀ a, gr.cut (z a)) ∧
    ∀ k, ∀ z', (z' = z ∨ z' = pt z (Pi.single k (gr.sides z k))) → GoodBox w z' η (co3 k) (gr.sides z')
  have bad : ∀ (e : Cube l) (z' : Site l) (I : Finset Axis), ¬ GoodBox w z' η I (gr.sides z') →
      (∀ a, cdist (e.1 a) (z' a) ≤ 4 * M) → Near e := by
    intro e z' I h1 h2
    unfold GoodBox at h1
    push Not at h1
    obtain ⟨i, hi, a, b, hab, -, -, -, -, h3⟩ := h1
    obtain ⟨K, hK, hKd⟩ := hp _ (not_le.2 h3)
    refine ⟨K, hK, fun a => ?_⟩
    have e1 := hKd a
    have e2 := h2 a
    have e3 := pt_cdist z' 0 i a
    have e4 : i a ≤ 2 * M := (hi a).1.trans (gr.len_le _)
    have e5 : pt z' 0 a = z' a := by simp [pt]
    rw [e5] at e3
    simp only [Pi.zero_apply] at e3
    have e6 := cdist_triangle (e.1 a) (z' a) (ctr K a)
    have e7 := cdist_triangle (z' a) (pt z' i a) (ctr K a)
    simp only at e1
    omega
  have dcor : ∀ (x : Site l) a, cdist (x a) (gr.cor x a) ≤ 2 * M := fun x a => by
    have := pt_cdist (gr.cor x) (gr.co x) 0 a
    rw [gr.pt_co] at this
    have e5 : pt (gr.cor x) 0 a = gr.cor x a := by simp [pt]
    rw [e5] at this
    simp only [Pi.zero_apply] at this
    have := co_le gr x a; omega
  have dich : ∀ e, ¬ GoodWall gr w η e → Near e ∨ Inn (gr.cor e.1) e := by
    intro e he
    by_cases h1 : gr.cut (e.1 e.2)
    · left
      have : ¬ GoodBox w (gr.cor e.1) η (co3 e.2) (gr.sides (gr.cor e.1)) := fun h => he ⟨h1, h⟩
      exact bad e _ _ this fun a => (dcor e.1 a).trans (by omega)
    · by_cases h2 : ∀ k, ∀ z', (z' = gr.cor e.1 ∨ z' = pt (gr.cor e.1) (Pi.single k (gr.sides (gr.cor e.1) k))) →
          GoodBox w z' η (co3 k) (gr.sides z')
      · exact Or.inr ⟨rfl, h1, gr.cut_cor e.1, h2⟩
      · left
        push Not at h2
        obtain ⟨k, z', hz', h3⟩ := h2
        refine bad e z' _ h3 fun a => ?_
        rcases hz' with rfl | rfl
        · exact (dcor e.1 a).trans (by omega)
        · have e1 := dcor e.1 a
          have e2 := pt_cdist (gr.cor e.1) 0 (Pi.single k (gr.sides (gr.cor e.1) k)) a
          have e5 : pt (gr.cor e.1) 0 a = gr.cor e.1 a := by simp [pt]
          rw [e5] at e2
          have e3 : (Pi.single k (gr.sides (gr.cor e.1) k) : Ix) a ≤ 2 * M := by
            by_cases h : a = k
            · subst h; simp only [Pi.single_eq_same]; exact gr.len_le _
            · simp [h]
          have e4 := cdist_triangle (e.1 a) (gr.cor e.1 a) (pt (gr.cor e.1) (Pi.single k (gr.sides (gr.cor e.1) k)) a)
          simp only [Pi.zero_apply] at e2
          omega
  -- a step from the inside of a good block stays inside
  have stay : ∀ z e e', Inn z e → Touch e e' → ¬ GoodWall gr w η e' → Inn z e' := by
    rintro z e e' ⟨hz, hcut, hzc, hgood⟩ ⟨y, hy, hy'⟩ he'
    obtain ⟨hyc, hyz⟩ : gr.cor y = z ∧ True := by
      refine ⟨?_, trivial⟩
      rcases hy with hy | hy
      · rw [← hy]; exact hz
      · funext a
        have e1 := congrFun (gr.pt_co e.1) a
        rw [hz] at e1
        by_cases ha : a = e.2
        · subst ha
          have h0 : gr.co e.1 e.2 ≠ 0 := fun h => hcut (by
            rw [← e1, pt, h]; simpa using hzc e.2)
          obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hlt := gr.co_lt e.1 e.2
          rw [hz] at hlt
          refine (gr.co_eq (hzc e.2) (by omega : i < gr.len (z e.2)) ?_).1
          have e2 : e.1 e.2 = y e.2 + 1 := by rw [hy]; simp
          rw [pt, hi, e2] at e1
          push_cast at e1
          exact (add_right_cancel (b := (1 : ZMod l.val)) (by rw [← e1]; ring))
        · have e2 : e.1 a = y a := by rw [hy]; simp [ha]
          have hlt := gr.co_lt e.1 a
          rw [hz] at hlt
          exact (gr.co_eq (hzc a) hlt (by rw [← e2]; exact e1.symm)).1
    have yp := gr.pt_co y
    rw [hyc] at yp
    have ylt := fun a => gr.co_lt y a
    rw [hyc] at ylt
    rcases hy' with hy' | hy'
    · by_cases hc' : gr.cut (e'.1 e'.2)
      · exact absurd ⟨hc', by rw [hy', hyc]; exact hgood e'.2 z (Or.inl rfl)⟩ he'
      · exact ⟨by rw [hy', hyc], hc', hzc, hgood⟩
    · obtain ⟨k, hk⟩ : ∃ k, k = e'.2 := ⟨_, rfl⟩
      rw [← hk] at hy'
      have hoth : ∀ a, a ≠ k → e'.1 a = y a := fun a ha => by rw [hy']; simp [ha]
      have hya : ∀ a, y a = z a + (gr.co y a : ZMod l.val) := fun a => (congrFun yp a).symm
      have hkk : e'.1 k = z k + ((gr.co y k + 1 : ℕ) : ZMod l.val) := by
        calc e'.1 k = y k + 1 := by rw [hy']; simp
          _ = z k + (gr.co y k : ZMod l.val) + 1 := congrArg (· + 1) (hya k)
          _ = _ := by push_cast; ring
      rcases Nat.lt_or_ge (gr.co y k + 1) (gr.len (z k)) with h1 | h1
      · have hcc : ¬ gr.cut (e'.1 e'.2) := by rw [← hk, hkk]; exact gr.inner _ (hzc k) _ (Nat.succ_pos _) h1
        refine ⟨funext fun a => ?_, hcc, hzc, hgood⟩
        by_cases ha : a = k
        · subst ha; exact (gr.co_eq (hzc a) h1 hkk).1
        · exact (gr.co_eq (hzc a) (ylt a) ((hoth a ha).trans (hya a))).1
      · have h2 : gr.co y k + 1 = gr.len (z k) := le_antisymm (ylt k) h1
        rw [h2] at hkk
        have hcc : gr.cut (e'.1 e'.2) := by rw [← hk, hkk]; exact gr.next _ (hzc k)
        have hcor : gr.cor e'.1 = pt z (Pi.single k (gr.sides z k)) := funext fun a => by
          by_cases ha : a = k
          · subst ha
            have : e'.1 a = e'.1 a + ((0 : ℕ) : ZMod l.val) := by simp
            have hc2 : gr.cut (e'.1 a) := by rw [hk]; exact hcc
            rw [(gr.co_eq (z := e'.1) hc2 (hM.trans_le (gr.le_len _ hc2)) this).1, hkk]
            simp [pt, Grid.sides]
          · rw [(gr.co_eq (hzc a) (ylt a) ((hoth a ha).trans (hya a))).1]; simp [pt, ha]
        exact absurd ⟨hcc, by rw [hcor, ← hk]; exact hgood k _ (Or.inr rfl)⟩ he'
  intro e e' hcon a
  by_cases he : ¬ GoodWall gr w η e
  swap
  · cases Relation.ReflTransGen.cases_head hcon with
    | inl h => rw [h, cdist_self]; omega
    | inr h => obtain ⟨_, h1, _⟩ := h; exact absurd h1.1 he
  have he' : ¬ GoodWall gr w η e' := hcon.mem he
  by_cases hin : ∃ z, Inn z e
  · obtain ⟨z, hz⟩ := hin
    have hz' : Inn z e' := by
      have key : ∀ b, Conn {e | ¬ GoodWall gr w η e} e b → Inn z b := fun b hb => by
        induction hb with
        | refl => exact hz
        | tail _ h' ih => exact stay z _ _ ih h'.2.2 h'.2.1
      exact key e' hcon
    have h1 := pt_cdist z (gr.co e.1) (gr.co e'.1) a
    have e1 := gr.pt_co e.1
    have e2 := gr.pt_co e'.1
    rw [hz.1] at e1; rw [hz'.1] at e2
    rw [e1, e2] at h1
    have := co_le gr e.1 a; have := co_le gr e'.1 a; omega
  · obtain ⟨m, f, f0, fm, fB, fT⟩ := exists_chain (B := {e | ¬ GoodWall gr w η e}) he hcon
    have hnear : ∀ i ≤ m, Near (f i) := fun i hi => by
      rcases dich _ (fB i hi) with h | h
      · exact h
      · exfalso
        have back : ∀ j ≤ i, Inn (gr.cor (f i).1) (f (i - j)) := fun j => by
          induction j with
          | zero => exact fun _ => h
          | succ j ih =>
            intro hj
            have h1 := fT (i - (j + 1)) (by omega)
            rw [show i - (j + 1) + 1 = i - j by omega] at h1
            obtain ⟨y, y1, y2⟩ := h1
            exact stay _ _ _ (ih (by omega)) ⟨y, y2, y1⟩ (fB _ (by omega))
        have := back i le_rfl
        rw [Nat.sub_self, f0] at this
        exact hin ⟨_, this⟩
    have := chain_short hL hc hB fT hnear a
    rw [fm, f0, cdist_comm] at this
    omega

end Walls

end YangMills.FluxCover

#print axioms YangMills.FluxCover.exists_section
#print axioms YangMills.FluxCover.short_walls
