import YangMills.TrackB.Coupling
import YangMills.TrackB.Upgrade

/-!
# Track U: a contracting exact renormalization group gives the seed, and conversely

An exact block transformation is a map `Φ` on a space `𝒜` of effective actions with partition
functions `Z a n₀ n₁ n₂ n₃` on rectangular tori such that
`Z a (b n) = exp (c a · |n|) · Z (Φ a) n`  (`Exact`).
The rectangular defect ignores volume factors, so the defect of `a` at scale `b L` is the defect of
`Φ a` at scale `L` (`effDefect_block`).

* `seedAt_of_rg`: if the Wilson theory at `β` is the point `a₀`, a norm contracts by `θ < 1`
  outside the ball of radius `ε`, and the ball has the seed at all scales `≥ L₀`, then the Wilson
  theory has the seed at a scale `b^k L₀` with `k ≤ n`, for any `n` with `θ^n ‖a₀‖ ≤ ε`.
* `contractingRG_iff`: the existence of such data is *equivalent* to the seed at `β`. So the
  abstract hypothesis is not weaker than the target: everything is in a concrete `Φ` and norm.
* `no_contraction_of_fixed`: a fixed point outside the ball excludes the contraction.
  (Not proved here: for the free photon every Gaussian weight is fixed by the 4D hierarchical
  step; see `docs/tracks/U.md`.)
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TrackU

open YangMillsMassGap

/-- The rectangular defect of a partition function of four sides. -/
def effDefect (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : ℝ :=
  2 * Real.log (Z L (2 * L) (2 * L) (2 * L)) - Real.log (Z (2 * L) (2 * L) (2 * L) (2 * L))

theorem defect_eq_eff {d : ℕ} (G : G5A.UGroup d) (β : ℝ) (L : ℕ) :
    defect G β L = effDefect (fun n₀ n₁ n₂ n₃ => R5.ZqG G β ![n₀, n₁, n₂, n₃]) L := rfl

section abstract

variable {𝒜 : Type*} (Z : 𝒜 → ℕ → ℕ → ℕ → ℕ → ℝ) (Φ : 𝒜 → 𝒜) (c : 𝒜 → ℝ) (b : ℕ)

/-- `Φ` is an exact block transformation of scale `b`, up to a factor `exp (c · volume)`. -/
def Exact : Prop :=
  ∀ a n₀ n₁ n₂ n₃, Z a (b * n₀) (b * n₁) (b * n₂) (b * n₃)
    = Real.exp (c a * ((n₀ * n₁ * n₂ * n₃ : ℕ) : ℝ)) * Z (Φ a) n₀ n₁ n₂ n₃

variable {Z Φ c b}

theorem effDefect_block (hpos : ∀ a n₀ n₁ n₂ n₃, 0 < Z a n₀ n₁ n₂ n₃) (hex : Exact Z Φ c b)
    (a : 𝒜) (L : ℕ) : effDefect (Z a) (b * L) = effDefect (Z (Φ a)) L := by
  unfold effDefect
  have e : 2 * (b * L) = b * (2 * L) := by ring
  rw [e, hex, hex, Real.log_mul (Real.exp_pos _).ne' (hpos _ _ _ _ _).ne',
    Real.log_mul (Real.exp_pos _).ne' (hpos _ _ _ _ _).ne', Real.log_exp, Real.log_exp]
  push_cast
  ring

theorem effDefect_iterate (hpos : ∀ a n₀ n₁ n₂ n₃, 0 < Z a n₀ n₁ n₂ n₃) (hex : Exact Z Φ c b)
    (n : ℕ) (a : 𝒜) (L : ℕ) : effDefect (Z a) (b ^ n * L) = effDefect (Z (Φ^[n] a)) L := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, effDefect_block hpos hex, ih, Function.iterate_succ_apply]

variable {nrm : 𝒜 → ℝ} {θ ε : ℝ}

/-- A contraction outside the `ε`-ball enters the ball within `n` steps once `θ^n ‖a‖ ≤ ε`. -/
theorem reach (h0 : 0 ≤ θ) (hcon : ∀ a, ε < nrm a → nrm (Φ a) ≤ θ * nrm a) (a : 𝒜) (n : ℕ) :
    (∃ k ≤ n, nrm (Φ^[k] a) ≤ ε) ∨ nrm (Φ^[n] a) ≤ θ ^ n * nrm a := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rcases ih with ⟨k, hk, h⟩ | h
    · exact Or.inl ⟨k, by omega, h⟩
    · by_cases hε : nrm (Φ^[n] a) ≤ ε
      · exact Or.inl ⟨n, by omega, hε⟩
      · right
        rw [Function.iterate_succ_apply', pow_succ]
        have := hcon _ (not_le.1 hε)
        nlinarith [mul_le_mul_of_nonneg_left h h0]

theorem reach' (h0 : 0 ≤ θ) (hcon : ∀ a, ε < nrm a → nrm (Φ a) ≤ θ * nrm a) (a : 𝒜) {n : ℕ}
    (hn : θ ^ n * nrm a ≤ ε) : ∃ k ≤ n, nrm (Φ^[k] a) ≤ ε := by
  rcases reach h0 hcon a n with h | h
  · exact h
  · exact ⟨n, le_rfl, h.trans hn⟩

theorem exists_steps (h1 : θ < 1) (hε : 0 < ε) (x : ℝ) : ∃ n : ℕ, θ ^ n * x ≤ ε := by
  by_cases hx : x ≤ ε
  · exact ⟨0, by simpa using hx⟩
  · have hx0 : 0 < x := hε.trans (not_le.1 hx)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hx0) h1
    exact ⟨n, by rw [lt_div_iff₀ hx0] at hn; exact hn.le⟩

/-- **A fixed point outside the ball excludes the contraction.** -/
theorem no_contraction_of_fixed (h1 : θ < 1) (hε : 0 < ε) {a : 𝒜} (hfix : Φ a = a)
    (ha : ε < nrm a) : ¬ nrm (Φ a) ≤ θ * nrm a := by
  rw [hfix]
  intro h
  nlinarith

end abstract

variable {d : ℕ} (G : G5A.UGroup d)

/-- **Contraction implies the seed, with the scale.** All hypotheses about the theory are explicit:
`hemb` (the Wilson theory is the point `a₀`), `hex` (exactness), `hcon` (contraction outside the
ball), `hstr` (the seed inside the ball). -/
theorem seedAt_of_rg {𝒜 : Type*} {Z : 𝒜 → ℕ → ℕ → ℕ → ℕ → ℝ} {Φ : 𝒜 → 𝒜} {c nrm : 𝒜 → ℝ}
    {a₀ : 𝒜} {b L₀ : ℕ} {θ ε β : ℝ} (hb : 1 ≤ b) (hL : 256 ≤ L₀) (h0 : 0 ≤ θ)
    (hemb : ∀ n₀ n₁ n₂ n₃, Z a₀ n₀ n₁ n₂ n₃ = R5.ZqG G β ![n₀, n₁, n₂, n₃])
    (hpos : ∀ a n₀ n₁ n₂ n₃, 0 < Z a n₀ n₁ n₂ n₃) (hex : Exact Z Φ c b)
    (hcon : ∀ a, ε < nrm a → nrm (Φ a) ≤ θ * nrm a)
    (hstr : ∀ a, nrm a ≤ ε → ∀ L, L₀ ≤ L → effDefect (Z a) L ≤ 0.058)
    {n : ℕ} (hn : θ ^ n * nrm a₀ ≤ ε) : ∃ k ≤ n, SeedAt G β (b ^ k * L₀) := by
  obtain ⟨k, hk, h⟩ := reach' h0 hcon a₀ hn
  refine ⟨k, hk, hL.trans (Nat.le_mul_of_pos_left _ (pow_pos hb k)), ?_⟩
  have e : (fun n₀ n₁ n₂ n₃ => R5.ZqG G β ![n₀, n₁, n₂, n₃]) = Z a₀ := by
    funext n₀ n₁ n₂ n₃; exact (hemb _ _ _ _).symm
  rw [defect_eq_eff, e, effDefect_iterate hpos hex]
  exact hstr _ h _ le_rfl

/-- The hypothesis as one proposition about the Wilson theory at `β`. -/
def ContractingRG (β : ℝ) : Prop :=
  ∃ (𝒜 : Type) (Z : 𝒜 → ℕ → ℕ → ℕ → ℕ → ℝ) (Φ : 𝒜 → 𝒜) (c nrm : 𝒜 → ℝ) (a₀ : 𝒜)
    (b L₀ : ℕ) (θ ε : ℝ), 1 ≤ b ∧ 256 ≤ L₀ ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < ε ∧
    (∀ n₀ n₁ n₂ n₃, Z a₀ n₀ n₁ n₂ n₃ = R5.ZqG G β ![n₀, n₁, n₂, n₃]) ∧
    (∀ a n₀ n₁ n₂ n₃, 0 < Z a n₀ n₁ n₂ n₃) ∧ Exact Z Φ c b ∧
    (∀ a, ε < nrm a → nrm (Φ a) ≤ θ * nrm a) ∧
    (∀ a, nrm a ≤ ε → ∀ L, L₀ ≤ L → effDefect (Z a) L ≤ 0.058)

theorem seed_of_contractingRG {β : ℝ} (h : ContractingRG G β) : ∃ L, SeedAt G β L := by
  obtain ⟨𝒜, Z, Φ, c, nrm, a₀, b, L₀, θ, ε, hb, hL, h0, h1, hε, hemb, hpos, hex, hcon, hstr⟩ := h
  obtain ⟨n, hn⟩ := exists_steps h1 hε (nrm a₀)
  obtain ⟨k, -, hk⟩ := seedAt_of_rg G hb hL h0 hemb hpos hex hcon hstr hn
  exact ⟨_, hk⟩

/-- The converse: the trivial blocking `Z_k(n) = Z(2^k n)` with the norm `2^(K - k)`. -/
theorem contractingRG_of_seed {β : ℝ} (hβ : 0 ≤ β) (h : ∃ L, SeedAt G β L) :
    ContractingRG G β := by
  obtain ⟨L₁, hs⟩ := h
  have hL₁ : 256 ≤ L₁ := hs.1
  refine ⟨ℕ, fun k n₀ n₁ n₂ n₃ => R5.ZqG G β ![2 ^ k * n₀, 2 ^ k * n₁, 2 ^ k * n₂, 2 ^ k * n₃],
    Nat.succ, fun _ => 0, fun k => (2 : ℝ) ^ (((L₁ + 1 : ℕ) : ℤ) - k), 0, 2, 256, 1 / 2, 1,
    by norm_num, le_rfl, by norm_num, by norm_num, one_pos, fun _ _ _ _ => by simp,
    fun _ _ _ _ _ => TrackB.ZqG_pos G β _, fun k n₀ n₁ n₂ n₃ => ?_, fun k _ => ?_,
    fun k hk L hL => ?_⟩
  · simp only [zero_mul, Real.exp_zero, one_mul, Nat.succ_eq_add_one, pow_succ, mul_assoc]
  · have : (((L₁ + 1 : ℕ) : ℤ) - (Nat.succ k : ℕ)) = ((L₁ + 1 : ℕ) : ℤ) - k - 1 := by
      push_cast; ring
    show (2 : ℝ) ^ (((L₁ + 1 : ℕ) : ℤ) - (Nat.succ k : ℕ))
      ≤ 1 / 2 * (2 : ℝ) ^ (((L₁ + 1 : ℕ) : ℤ) - k)
    rw [this, zpow_sub_one₀ (by norm_num)]
    exact le_of_eq (by ring)
  · have hk' : (2 : ℝ) ^ (((L₁ + 1 : ℕ) : ℤ) - k) ≤ 1 := hk
    have hkK : L₁ + 1 ≤ k := by
      by_contra hlt
      have : (1 : ℝ) < (2 : ℝ) ^ (((L₁ + 1 : ℕ) : ℤ) - k) :=
        one_lt_zpow₀ (by norm_num) (by omega)
      linarith
    have e : effDefect (fun n₀ n₁ n₂ n₃ =>
        R5.ZqG G β ![2 ^ k * n₀, 2 ^ k * n₁, 2 ^ k * n₂, 2 ^ k * n₃]) L
        = defect G β (2 ^ k * L) := by
      rw [defect_eq_eff]
      simp only [effDefect, Nat.mul_left_comm (2 ^ k) 2 L]
    rw [e]
    have h2 : 2 * L₁ ≤ 2 ^ k := by
      calc 2 * L₁ ≤ 2 * 2 ^ L₁ := by have := Nat.lt_two_pow_self (n := L₁); omega
        _ = 2 ^ (L₁ + 1) := by ring
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkK
    have hS : 400 * L₁ ≤ 2 ^ k * L := by nlinarith
    have hdec := TrackB.defect_decay G hβ hs (S := 2 ^ k * L) (by omega)
    have hL₁0 : (0 : ℝ) < L₁ := by exact_mod_cast (by omega : 0 < L₁)
    have hexp : Real.exp (-(((2 ^ k * L : ℕ) : ℝ) / (100 * L₁))) ≤ Real.exp (-4) := by
      apply Real.exp_le_exp.2
      rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
      have : ((400 * L₁ : ℕ) : ℝ) ≤ ((2 ^ k * L : ℕ) : ℝ) := by exact_mod_cast hS
      push_cast at this ⊢
      linarith
    have := TrackB.two_exp_neg_four
    linarith

/-- **The abstract contraction hypothesis is exactly the seed.** -/
theorem contractingRG_iff {β : ℝ} (hβ : 0 ≤ β) : ContractingRG G β ↔ ∃ L, SeedAt G β L :=
  ⟨seed_of_contractingRG G, contractingRG_of_seed G hβ⟩

/-- **T2 is the existence of a contracting exact RG for SU(2) at every coupling.** -/
theorem su2AllCouplings_iff :
    SU2AllCouplings ↔ ∀ β, 0 ≤ β → ContractingRG G5A.UGroup.su2 β :=
  forall₂_congr fun _ hβ => (contractingRG_iff _ hβ).symm

end YangMills.TrackU

#print axioms YangMills.TrackU.seedAt_of_rg
#print axioms YangMills.TrackU.contractingRG_iff
#print axioms YangMills.TrackU.su2AllCouplings_iff
#print axioms YangMills.TrackU.no_contraction_of_fixed
