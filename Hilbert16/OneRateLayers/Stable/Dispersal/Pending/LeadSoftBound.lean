import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LeadSoftBound
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.DerivedRemainder
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.ProportionPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SoftChargeSum
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableJetGevreyWide
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The soft charge series of the leading band against the derived passage

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Fix `p' := min (proportion₀ of derived_remainder X C word hμ (Kc - 1)) (min_{κ<Kc} stableProportion κ / 4)`
(positive: `stableProportion_pos`), and use `derived_remainder` at the proportion `p'` (its window is
`[p'|q|/2, p'|q|]`; choose `J := ⌊p' ‖q‖⌋₊`, valid once `‖q‖ ≥ 2/p'`). Then
`output - ∑_{κ<Kc} e^{-κq} soft_κ = (output - stableChargeSum c (Kc-1) J) + ∑_{κ<Kc} e^{-κq} (sharp_κ(J) - soft_κ)` (the charge
sum is `∑_{κ ≤ Kc-1} e^{-κq} sharp_κ(J)`; `Finset.range`). The first term is the derived remainder; for each `κ` apply
`softChargeSum_sub_sharp_stable` with `p := stableProportion κ`, `G := ` the wide Gevrey constant (`8 p G ≤ 1`:
`stableProportion_pos`), `U :=` the margin box (inside the `3/2` box, `exists_stableJetCoefficient_gevrey_wide`), `lower :=
p'/2`, and `J ≤ p'‖q‖ ≤ p_κ ‖q‖ / 4 ≤ Re v_κ / 2`. `‖e^{-κq}‖ ≤ 1` for `Re q > 0`. Sum the finitely many bounds; take
the larger threshold `R₀` and the smaller decay. -/
/-- Among finitely many positive candidate proportions, one positive proportion is below all of them. -/
private lemma exists_pos_le_all (p₀ : ℝ) (hp₀ : 0 < p₀) (f : ℕ → ℝ) (hf : ∀ κ, 0 < f κ)
    (n : ℕ) : ∃ p : ℝ, 0 < p ∧ p ≤ p₀ ∧ ∀ κ < n, p ≤ f κ := by
  induction n with
  | zero => exact ⟨p₀, hp₀, le_rfl, fun κ hκ => absurd hκ (Nat.not_lt_zero κ)⟩
  | succ n ih =>
      obtain ⟨p, hp, hp₀', hpf⟩ := ih
      refine ⟨min p (f n), lt_min hp (hf n), (min_le_left _ _).trans hp₀', ?_⟩
      intro κ hκ
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hκ) with h | rfl
      · exact (min_le_left _ _).trans (hpf κ h)
      · exact min_le_right _ _

/-- Among finitely many candidates, one threshold dominates all of them. -/
private lemma exists_ge_all (t₀ : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    ∃ t : ℝ, t₀ ≤ t ∧ ∀ κ < n, g κ ≤ t := by
  induction n with
  | zero => exact ⟨t₀, le_rfl, fun κ hκ => absurd hκ (Nat.not_lt_zero κ)⟩
  | succ n ih =>
      obtain ⟨t, ht, hgt⟩ := ih
      refine ⟨max t (g n), ht.trans (le_max_left _ _), ?_⟩
      intro κ hκ
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hκ) with h | rfl
      · exact (hgt κ h).trans (le_max_left _ _)
      · exact le_max_right _ _

/-- A finite geometric series with ratio at most `1/8` is bounded by `2`. -/
private lemma geom_sum_range_le {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 8) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
  have hr : r < 1 := by linarith
  have hpos : 0 < 1 - r := by linarith
  have hkey : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) = 1 - r ^ n := geom_sum_mul_neg r n
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr₀ hr.le
  have hrn0 : 0 ≤ r ^ n := pow_nonneg hr₀ n
  have hmul : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
    rw [hkey]
    linarith
  have hle : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := (le_div_iff₀ hpos).mpr hmul
  have htwo : 1 / (1 - r) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    linarith
  exact hle.trans htwo

/-- The exponential of a negative multiple of a clock with positive real part has norm at most one. -/
private lemma norm_exp_neg_nat_mul_le_one (q : ℂ) (hq : 0 < q.re) (n : ℕ) :
    ‖Complex.exp (-(n : ℂ) * q)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have hre : (-(n : ℂ) * q).re = -(n : ℝ) * q.re := by
    simp [Complex.mul_re, Complex.neg_re]
  rw [hre]
  have : 0 ≤ (n : ℝ) * q.re := mul_nonneg (Nat.cast_nonneg n) hq.le
  linarith

/-- The norm of the exponential of a negative natural multiple of the clock is the corresponding power. -/
private lemma norm_exp_neg_nat_mul (q : ℂ) (n : ℕ) :
    ‖Complex.exp (-(n : ℂ) * q)‖ = ‖Complex.exp (-q)‖ ^ n := by
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre : (-(n : ℂ) * q).re = (n : ℝ) * (-q.re) := by
    simp [Complex.mul_re, Complex.neg_re]
  rw [hre]
  have hneg : (-q).re = -q.re := by simp
  rw [hneg, Real.exp_nat_mul]

/-- A sharp truncation of the inverse-clock series of one charge is bounded polynomially, uniformly in the
truncation order, by the Gevrey constant times the number of clock powers. -/
private lemma norm_sharp_le {S : StableSpec}
    (c : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ) (U : Set (StableBoundedPoint S))
    {G p : ℝ} (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1) (k : ℕ)
    (hgev : ∀ l j, ∀ w ∈ U, ‖c k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    {q : ℂ} (hq : 0 < ‖q‖) {J : ℕ} (hJ : (J : ℝ) ≤ p * ‖q‖)
    {w : StableBoundedPoint S} (hw : w ∈ U) :
    ‖∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
      (k + 1 : ℝ) * (1 + ‖q‖) ^ k * (2 * G) := by
  have hr₀ : 0 ≤ G * p := mul_nonneg hG.le hp.le
  have hr₁ : G * p ≤ 1 / 8 := by nlinarith
  have hinner : ∀ l, ‖∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤ 2 * G := by
    intro l
    have hterm : ∀ j ∈ Finset.range J, ‖c k l j w * q⁻¹ ^ j‖ ≤ G * (G * p) ^ j := by
      intro j hj
      have hjJ : j < J := Finset.mem_range.mp hj
      have hjle : (j : ℝ) ≤ p * ‖q‖ :=
        (Nat.cast_le.mpr (Nat.le_of_lt hjJ)).trans hJ
      have hjdiv : (j : ℝ) / ‖q‖ ≤ p := by
        rw [div_le_iff₀ hq]
        linarith
      have hbase₀ : 0 ≤ (j : ℝ) * (G / ‖q‖) :=
        mul_nonneg (Nat.cast_nonneg j) (div_nonneg hG.le (norm_nonneg q))
      have hbase : (j : ℝ) * (G / ‖q‖) ≤ G * p := by
        have heq : (j : ℝ) * (G / ‖q‖) = G * ((j : ℝ) / ‖q‖) := by field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hjdiv hG.le
      have hpow : (j : ℝ) ^ j * (G / ‖q‖) ^ j ≤ (G * p) ^ j := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hbase₀ hbase j
      have hfact : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by
        exact_mod_cast Nat.factorial_le_pow j
      have hGx : (G ^ (j + 1) * (j.factorial : ℝ)) * (‖q‖ ^ j)⁻¹
          = G * ((j.factorial : ℝ) * (G / ‖q‖) ^ j) := by
        have h1 : (G / ‖q‖) ^ j = G ^ j * (‖q‖ ^ j)⁻¹ := by
          rw [div_pow, div_eq_mul_inv]
        have h2 : G ^ (j + 1) = G ^ j * G := pow_succ G j
        calc (G ^ (j + 1) * (j.factorial : ℝ)) * (‖q‖ ^ j)⁻¹
            = ((G ^ j * G) * (j.factorial : ℝ)) * (‖q‖ ^ j)⁻¹ := by rw [h2]
          _ = G * ((j.factorial : ℝ) * (G ^ j * (‖q‖ ^ j)⁻¹)) := by ring
          _ = G * ((j.factorial : ℝ) * (G / ‖q‖) ^ j) := by rw [h1]
      calc ‖c k l j w * q⁻¹ ^ j‖
          = ‖c k l j w‖ * (‖q‖ ^ j)⁻¹ := by
            rw [norm_mul, norm_pow, norm_inv, inv_pow]
        _ ≤ (G ^ (j + 1) * (j.factorial : ℝ)) * (‖q‖ ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right (hgev l j w hw) (by positivity)
        _ = G * ((j.factorial : ℝ) * (G / ‖q‖) ^ j) := hGx
        _ ≤ G * ((j : ℝ) ^ j * (G / ‖q‖) ^ j) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hfact (by positivity)) hG.le
        _ ≤ G * (G * p) ^ j := mul_le_mul_of_nonneg_left hpow hG.le
    calc ‖∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖
        ≤ ∑ j ∈ Finset.range J, ‖c k l j w * q⁻¹ ^ j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, G * (G * p) ^ j := Finset.sum_le_sum hterm
      _ = G * ∑ j ∈ Finset.range J, (G * p) ^ j := by rw [Finset.mul_sum]
      _ ≤ G * 2 := mul_le_mul_of_nonneg_left (geom_sum_range_le hr₀ hr₁ J) hG.le
      _ = 2 * G := by ring
  calc ‖∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖
      ≤ ∑ l ∈ Finset.range (k + 1),
          ‖q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ := norm_sum_le _ _
    _ = ∑ l ∈ Finset.range (k + 1),
          ‖q ^ l‖ * ‖∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ := by
        apply Finset.sum_congr rfl
        intro l _
        rw [norm_mul]
    _ ≤ ∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l * (2 * G) := by
        apply Finset.sum_le_sum
        intro l _
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (hinner l) (by positivity)
    _ ≤ (k + 1 : ℝ) * (1 + ‖q‖) ^ k * (2 * G) := by
        have hsum_pow : ∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l ≤ (k + 1 : ℝ) * (1 + ‖q‖) ^ k := by
          calc ∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l
              ≤ ∑ _l ∈ Finset.range (k + 1), (1 + ‖q‖) ^ k := by
                apply Finset.sum_le_sum
                intro l hl
                have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
                calc ‖q‖ ^ l ≤ (1 + ‖q‖) ^ l :=
                      pow_le_pow_left₀ (norm_nonneg q) (by linarith) l
                  _ ≤ (1 + ‖q‖) ^ k := pow_le_pow_right₀ (by linarith) hlk
            _ = (k + 1 : ℝ) * (1 + ‖q‖) ^ k := by
                simp [Finset.sum_const, Finset.card_range]
        calc ∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l * (2 * G)
            = (∑ l ∈ Finset.range (k + 1), ‖q‖ ^ l) * (2 * G) := by rw [Finset.sum_mul]
          _ ≤ ((k + 1 : ℝ) * (1 + ‖q‖) ^ k) * (2 * G) :=
              mul_le_mul_of_nonneg_right hsum_pow (by positivity)
          _ = (k + 1 : ℝ) * (1 + ‖q‖) ^ k * (2 * G) := by ring

/-- The soft-versus-sharp comparison only needs the Gevrey bound of the comparison charge itself. -/
private lemma softChargeSum_sub_sharp_charge {S : StableSpec}
    (c : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ) (U : Set (StableBoundedPoint S))
    {G p : ℝ} (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1) (k : ℕ)
    (hgev : ∀ l j, ∀ w ∈ U, ‖c k l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ))
    {lower : ℝ} (hlower : 0 < lower) :
    ∃ C₀ c₀ R₀ : ℝ, 0 < c₀ ∧
      ∀ (q v : ℂ) (w : StableBoundedPoint S) (J : ℕ), w ∈ U → R₀ ≤ ‖q‖ →
        |v.im| ≤ Real.pi / 4 → 1 / 2 * p * ‖q‖ ≤ v.re → v.re ≤ 2 * p * ‖q‖ →
        lower * ‖q‖ ≤ J → (J : ℝ) ≤ v.re / 2 →
        ‖(∑ l ∈ Finset.range (k + 1), q ^ l *
              ∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j) -
          ∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j‖ ≤
          C₀ * Real.exp (-(c₀ * ‖q‖)) := by
  classical
  let c' : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ :=
    fun k' => if k' = k then c k' else fun _ _ _ => 0
  have hc' : ∀ l j w, c' k l j w = c k l j w := by
    intro l j w
    simp [c']
  have hgev' : ∀ k' l j, ∀ w ∈ U, ‖c' k' l j w‖ ≤ G ^ (j + 1) * (j.factorial : ℝ) := by
    intro k' l j w hw
    by_cases hk : k' = k
    · subst hk
      rw [hc']
      exact hgev l j w hw
    · have hzero : c' k' l j w = 0 := by simp [c', hk]
      rw [hzero, norm_zero]
      positivity
  obtain ⟨C₀, c₀, R₀, hc₀, h⟩ :=
    softChargeSum_sub_sharp_stable c' U hG hp hpG hgev' k (lower := lower) hlower
  refine ⟨C₀, c₀, R₀, hc₀, ?_⟩
  intro q v w J hw hR him hlo hhi hl hJv
  have := h q v w J hw hR him hlo hhi hl hJv
  have hsoft : (∑ l ∈ Finset.range (k + 1), q ^ l *
        ∑' j : ℕ, analyticStepC (v - j) * c' k l j w * q⁻¹ ^ j)
      = ∑ l ∈ Finset.range (k + 1), q ^ l *
        ∑' j : ℕ, analyticStepC (v - j) * c k l j w * q⁻¹ ^ j := by
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    apply tsum_congr
    intro j
    rw [hc']
  have hsharp : (∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c' k l j w * q⁻¹ ^ j)
      = ∑ l ∈ Finset.range (k + 1), q ^ l * ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j := by
    apply Finset.sum_congr rfl
    intro l _
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [hc']
  rw [hsoft, hsharp] at this
  exact this

/-- The sharp stable triple sum contains only its clock-degree-zero term. -/
private lemma stableSharp_eq_of_middle {S : StableSpec}
    (c : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ) (k J : ℕ) (q : ℂ)
    (w : StableBoundedPoint S) (hzero : ∀ l j, 1 ≤ l → c k l j w = 0) :
    (∑ l ∈ Finset.range (k + 1), q ^ l *
      ∑ j ∈ Finset.range J, c k l j w * q⁻¹ ^ j) =
      ∑ j ∈ Finset.range J, c k 0 j w * q⁻¹ ^ j := by
  classical
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))]
  · simp [pow_zero]
  · intro l hl hne
    have hlpos : 1 ≤ l := by omega
    have hz : ∀ j, c k l j w = 0 := fun j => hzero l j hlpos
    simp [hz]

/-- The derived passage minus the soft charge series of the charges below `Kc`, with complex step orders `v κ` close to
`p_κ |q|`, is bounded by the charge remainder of order `Kc` and an exponentially small optimal error.
Source: `07-regular.tex:449–476`. -/
theorem stable_lead_soft_bound (X : StableChargeDescription Φ) (C : StableCertificate K S) (word : List (Fin a))
    {μ : ℝ} (hμ : 0 < μ) (Kc : ℕ) :
    ∃ threshold slope C₀ c₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q ∈ clockSector threshold slope,
        ∀ w ∈ stableBoundedBox S (B.inputRadius - μ) (B.parameterRadius - μ),
        ∀ v : ℕ → ℂ, (∀ κ < Kc, |(v κ).im| ≤ Real.pi / 4) →
          (∀ κ < Kc, 1 / 2 * stableProportion X C word κ * ‖q‖ ≤ (v κ).re ∧
            (v κ).re ≤ 2 * stableProportion X C word κ * ‖q‖) →
          ‖stableComplexJet Φ C word (q, w) -
              ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) *
                ∑ ℓ ∈ Finset.range (κ + 1), q ^ ℓ *
                  ∑' d : ℕ, analyticStepC (v κ - d) * stableTripleJetCoefficient C word X.coefficient κ ℓ d w * q⁻¹ ^ d‖ ≤
            C₀ * ((1 + ‖q‖) ^ C₀ * ‖Complex.exp (-q)‖ ^ Kc + Real.exp (-(c₀ * ‖q‖))) := by
  classical
  let p : ℕ → ℝ := fun κ => stableProportion X C word κ
  let G : ℕ → ℝ := fun κ => (exists_stableJetCoefficient_gevrey_wide X C word κ).choose
  let coef : ℕ → ℕ → ℕ → StableBoundedPoint S → ℂ := stableTripleJetCoefficient C word X.coefficient
  let U : Set (StableBoundedPoint S) :=
    stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)
  have hppos : ∀ κ, 0 < p κ := fun κ => (stableProportion_pos X C word κ).1
  have hpG : ∀ κ, 8 * p κ * G κ ≤ 1 := fun κ => (stableProportion_pos X C word κ).2
  have hGpos : ∀ κ, 0 < G κ := fun κ =>
    (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hGwide : ∀ κ k l j (w : StableBoundedPoint S), k ≤ κ → w ∈ U →
      ‖coef k l j w‖ ≤ G κ ^ (j + 1) * (j.factorial : ℝ) := by
    intro κ k l j w hk hw
    exact (exists_stableJetCoefficient_gevrey_wide X C word κ).choose_spec.2 k hk l j w hw
  obtain ⟨p0, hp0, hder0⟩ := X.derived_remainder C word hμ Kc
  obtain ⟨p', hp'pos, hp'le, hp'all⟩ :=
    exists_pos_le_all (min p0 1) (lt_min hp0 one_pos) (fun κ => p κ / 4)
      (fun κ => div_pos (hppos κ) (by norm_num)) (Kc + 1)
  have hp'p0 : p' ≤ p0 := hp'le.trans (min_le_left _ _)
  obtain ⟨thd, slp, dec, cst, hdec, hcst, hder⟩ := hder0 p' hp'pos hp'p0
  have hsoft : ∀ κ : ℕ, ∃ C c R : ℝ, 0 < c ∧
      ∀ (q v : ℂ) (w : StableBoundedPoint S) (J : ℕ), w ∈ U → R ≤ ‖q‖ →
        |v.im| ≤ Real.pi / 4 → 1 / 2 * p κ * ‖q‖ ≤ v.re → v.re ≤ 2 * p κ * ‖q‖ →
        (p' / 2) * ‖q‖ ≤ (J : ℝ) → (J : ℝ) ≤ v.re / 2 →
        ‖(∑ l ∈ Finset.range (κ + 1), q ^ l *
              ∑' j : ℕ, analyticStepC (v - j) * coef κ l j w * q⁻¹ ^ j) -
          ∑ l ∈ Finset.range (κ + 1), q ^ l * ∑ j ∈ Finset.range J, coef κ l j w * q⁻¹ ^ j‖ ≤
          C * Real.exp (-(c * ‖q‖)) := by
    intro κ
    exact softChargeSum_sub_sharp_charge coef U (hGpos κ) (hppos κ) (hpG κ) κ
      (fun l j w hw => hGwide κ κ l j w le_rfl hw) (lower := p' / 2) (by positivity)
  let softC : ℕ → ℝ := fun κ => (hsoft κ).choose
  let softc : ℕ → ℝ := fun κ => (hsoft κ).choose_spec.choose
  let softR : ℕ → ℝ := fun κ => (hsoft κ).choose_spec.choose_spec.choose
  have hsoftcpos : ∀ κ, 0 < softc κ := fun κ =>
    (hsoft κ).choose_spec.choose_spec.choose_spec.1
  have hsoftbound : ∀ (κ : ℕ) (q v : ℂ) (w : StableBoundedPoint S) (J : ℕ), w ∈ U →
      softR κ ≤ ‖q‖ → |v.im| ≤ Real.pi / 4 → 1 / 2 * p κ * ‖q‖ ≤ v.re →
      v.re ≤ 2 * p κ * ‖q‖ → (p' / 2) * ‖q‖ ≤ (J : ℝ) → (J : ℝ) ≤ v.re / 2 →
      ‖(∑ l ∈ Finset.range (κ + 1), q ^ l *
            ∑' j : ℕ, analyticStepC (v - j) * coef κ l j w * q⁻¹ ^ j) -
        ∑ l ∈ Finset.range (κ + 1), q ^ l * ∑ j ∈ Finset.range J, coef κ l j w * q⁻¹ ^ j‖ ≤
        softC κ * Real.exp (-(softc κ * ‖q‖)) := fun κ =>
    (hsoft κ).choose_spec.choose_spec.choose_spec.2
  obtain ⟨c0, hc0pos, hc0le, hc0all⟩ :=
    exists_pos_le_all (min dec 1) (lt_min hdec one_pos) softc hsoftcpos Kc
  have hc0dec : c0 ≤ dec := hc0le.trans (min_le_left _ _)
  obtain ⟨T, hT0, hTall⟩ := exists_ge_all (max thd (max (2 / p') 1)) softR Kc
  have hTthd : thd ≤ T := (le_max_left _ _).trans hT0
  have hT2 : 2 / p' ≤ T :=
    ((le_max_left (2 / p') 1).trans (le_max_right thd (max (2 / p') 1))).trans hT0
  have hT1 : 1 ≤ T :=
    ((le_max_right (2 / p') 1).trans (le_max_right thd (max (2 / p') 1))).trans hT0
  let Ssum : ℝ := ∑ κ ∈ Finset.range Kc, max 0 (softC κ)
  let LO : ℝ := (Kc + 1 : ℝ) * (2 * G Kc)
  let C0 : ℝ := 1 + (Kc : ℝ) + cst + Ssum + LO + cst
  have hSsum0 : 0 ≤ Ssum := Finset.sum_nonneg (fun κ _ => le_max_left 0 _)
  have hLO0 : 0 ≤ LO := by
    have h1 : (0 : ℝ) < (Kc + 1 : ℝ) := by positivity
    exact mul_nonneg h1.le (by linarith [hGpos Kc])
  have hC0nonneg : 0 ≤ C0 := by
    simp only [C0]
    linarith
  have hcstC0 : cst ≤ C0 := by simp only [C0]; linarith
  have hKC0 : (Kc : ℝ) ≤ C0 := by simp only [C0]; linarith
  have hcstLO : cst + LO ≤ C0 := by simp only [C0]; linarith
  have hcstSsum : cst + Ssum ≤ C0 := by simp only [C0]; linarith
  refine ⟨T, slp, C0, c0, hc0pos, hC0nonneg, ?_⟩
  intro q hqsec w hw v him hre
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hqre : 0 < q.re := lt_trans hTpos hqsec.1
  have hqpos : 0 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hq1 : 1 ≤ ‖q‖ := le_trans (le_of_lt (lt_of_le_of_lt hT1 hqsec.1)) (Complex.re_le_norm q)
  have hqT : T ≤ ‖q‖ := le_trans (le_of_lt hqsec.1) (Complex.re_le_norm q)
  have hx2 : 2 ≤ p' * ‖q‖ := by
    have h := hT2.trans hqT
    rw [div_le_iff₀ hp'pos] at h
    simpa [mul_comm] using h
  let J : ℕ := ⌊p' * ‖q‖⌋₊
  have hJle : (J : ℝ) ≤ p' * ‖q‖ := Nat.floor_le (by positivity)
  have hJlt : p' * ‖q‖ < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have hJhalf : (p' / 2) * ‖q‖ ≤ (J : ℝ) := by
    have h1 : p' * ‖q‖ / 2 = (p' / 2) * ‖q‖ := by ring
    have h2 : p' * ‖q‖ - 1 < (J : ℝ) := by linarith
    have h3 : p' * ‖q‖ / 2 ≤ p' * ‖q‖ - 1 := by linarith
    linarith
  have hJ2 : p' * ‖q‖ ≤ 2 * (J : ℝ) := by linarith
  have hwU : w ∈ U := by
    show w ∈ stableBoundedBox S (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)
    simp only [stableBoundedBox] at hw ⊢
    exact ⟨by linarith [hw.1, B.input_positive],
      by linarith [hw.2, B.parameter_positive]⟩
  let soft : ℕ → ℂ := fun κ =>
    ∑ l ∈ Finset.range (κ + 1), q ^ l *
      ∑' j : ℕ, analyticStepC (v κ - j) * coef κ l j w * q⁻¹ ^ j
  let sharp : ℕ → ℂ := fun κ =>
    ∑ l ∈ Finset.range (κ + 1), q ^ l * ∑ j ∈ Finset.range J, coef κ l j w * q⁻¹ ^ j
  change ‖stableComplexJet Φ C word (q, w) -
      ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * soft κ‖ ≤
    C0 * ((1 + ‖q‖) ^ C0 * ‖Complex.exp (-q)‖ ^ Kc + Real.exp (-(c0 * ‖q‖)))
  have hcharge : stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w =
      ∑ κ ∈ Finset.range (Kc + 1), Complex.exp (-(κ : ℂ) * q) * sharp κ := by
    unfold stableChargeSum
    apply Finset.sum_congr rfl
    intro κ hκ
    congr 1
    dsimp [sharp, coef]
    have hzero : ∀ l d, 1 ≤ l →
        stableTripleJetCoefficient C word X.coefficient κ l d w = 0 := by
      intro l d hl
      have hl0 : l ≠ 0 := by omega
      simp [stableTripleJetCoefficient, hl0]
    rw [stableSharp_eq_of_middle (c := stableTripleJetCoefficient C word X.coefficient)
      κ J q w hzero]
    simp [stableTripleJetCoefficient]
  have hmid : (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ))
      = (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * sharp κ) -
        ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * soft κ := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro κ _
    ring
  have hid : stableComplexJet Φ C word (q, w) -
        ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * soft κ
      = (stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w)
        + (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ))
        + Complex.exp (-(Kc : ℂ) * q) * sharp Kc := by
    rw [hcharge, Finset.sum_range_succ, hmid]
    ring
  have hsoftκ : ∀ κ < Kc,
      ‖sharp κ - soft κ‖ ≤ max 0 (softC κ) * Real.exp (-(c0 * ‖q‖)) := by
    intro κ hκ
    have hb := hsoftbound κ q (v κ) w J hwU (le_trans (hTall κ hκ) hqT) (him κ hκ)
      (hre κ hκ).1 (hre κ hκ).2 hJhalf (by
        have hp'pκ : p' ≤ p κ / 4 := hp'all κ (Nat.lt_succ_of_lt hκ)
        have h1 := (hre κ hκ).1
        have h2 : p' * ‖q‖ ≤ (p κ / 4) * ‖q‖ := mul_le_mul_of_nonneg_right hp'pκ hqpos.le
        nlinarith)
    calc ‖sharp κ - soft κ‖ = ‖soft κ - sharp κ‖ := norm_sub_rev _ _
      _ ≤ softC κ * Real.exp (-(softc κ * ‖q‖)) := hb
      _ ≤ max 0 (softC κ) * Real.exp (-(c0 * ‖q‖)) := by
          refine mul_le_mul (le_max_right 0 (softC κ)) ?_ (Real.exp_pos _).le (le_max_left 0 _)
          exact Real.exp_le_exp.mpr (by
            have hcs := hc0all κ hκ
            nlinarith [hqpos.le])
  have hmiddle : ‖∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖
      ≤ Ssum * Real.exp (-(c0 * ‖q‖)) := by
    calc ‖∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖
        ≤ ∑ κ ∈ Finset.range Kc,
            ‖Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖ := norm_sum_le _ _
      _ ≤ ∑ κ ∈ Finset.range Kc, max 0 (softC κ) * Real.exp (-(c0 * ‖q‖)) := by
          apply Finset.sum_le_sum
          intro κ hκ
          rw [norm_mul]
          have he : ‖Complex.exp (-(κ : ℂ) * q)‖ ≤ 1 := norm_exp_neg_nat_mul_le_one q hqre κ
          calc ‖Complex.exp (-(κ : ℂ) * q)‖ * ‖sharp κ - soft κ‖
              ≤ 1 * (max 0 (softC κ) * Real.exp (-(c0 * ‖q‖))) :=
                mul_le_mul he (hsoftκ κ (Finset.mem_range.mp hκ)) (norm_nonneg _) zero_le_one
            _ = max 0 (softC κ) * Real.exp (-(c0 * ‖q‖)) := one_mul _
      _ = Ssum * Real.exp (-(c0 * ‖q‖)) := by
          rw [Finset.sum_mul]
  have hpG' : 8 * p' * G Kc ≤ 1 := by
    have h1 := hpG Kc
    have h2 : p' ≤ p Kc / 4 := hp'all Kc (Nat.lt_succ_self Kc)
    nlinarith [hGpos Kc]
  have hleftover : ‖Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖
      ≤ LO * ((1 + ‖q‖) ^ Kc * ‖Complex.exp (-q)‖ ^ Kc) := by
    rw [norm_mul, norm_exp_neg_nat_mul]
    have hsharp := norm_sharp_le coef U (hGpos Kc) hp'pos hpG' Kc
      (fun l j w hw => hGwide Kc Kc l j w le_rfl hw) hqpos hJle hwU
    calc ‖Complex.exp (-q)‖ ^ Kc * ‖sharp Kc‖
        ≤ ‖Complex.exp (-q)‖ ^ Kc * ((Kc + 1 : ℝ) * (1 + ‖q‖) ^ Kc * (2 * G Kc)) :=
          mul_le_mul_of_nonneg_left hsharp (pow_nonneg (norm_nonneg _) Kc)
      _ = LO * ((1 + ‖q‖) ^ Kc * ‖Complex.exp (-q)‖ ^ Kc) := by
          simp only [LO]
          ring
  have hderb : ‖stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w‖
      ≤ cst * ((1 + ‖q‖) ^ cst * ‖Complex.exp (-q)‖ ^ (Kc + 1) +
          Real.exp (-(dec * ‖q‖))) := by
    have hqsec' : q ∈ clockSector thd slp :=
      ⟨lt_of_le_of_lt hTthd hqsec.1, hqsec.2⟩
    exact hder q hqsec' w hw J hJ2 hJle
  have htri : ‖stableComplexJet Φ C word (q, w) -
        ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * soft κ‖
      ≤ ‖stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w‖
        + ‖∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖
        + ‖Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖ := by
    rw [hid]
    calc ‖(stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w)
            + (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ))
            + Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖
        ≤ ‖(stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w)
            + (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ))‖
          + ‖Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖ := norm_add_le _ _
      _ ≤ (‖stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w‖
            + ‖∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖)
          + ‖Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖ := by
          linarith [norm_add_le (stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w)
            (∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ))]
      _ = _ := by ring
  set Bq : ℝ := 1 + ‖q‖ with hBq
  set E : ℝ := ‖Complex.exp (-q)‖ with hE
  set es : ℝ := Real.exp (-(c0 * ‖q‖)) with hes
  set ed : ℝ := Real.exp (-(dec * ‖q‖)) with hed
  have hE1 : E ≤ 1 := by
    rw [hE, Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.neg_re]
    linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hB1 : 1 ≤ Bq := by rw [hBq]; linarith
  have hB0 : 0 ≤ Bq := le_trans zero_le_one hB1
  have hBK : Bq ^ Kc ≤ Bq ^ C0 := by
    calc Bq ^ Kc = Bq ^ (Kc : ℝ) := (Real.rpow_natCast Bq Kc).symm
      _ ≤ Bq ^ C0 := Real.rpow_le_rpow_of_exponent_le hB1 hKC0
  have hBexp : Bq ^ cst ≤ Bq ^ C0 := Real.rpow_le_rpow_of_exponent_le hB1 hcstC0
  have hEp : E ^ (Kc + 1) ≤ E ^ Kc := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hE0 Kc) hE1
  have hes_le : ed ≤ es := by
    rw [hed, hes]
    exact Real.exp_le_exp.mpr (by nlinarith [hc0dec, hqpos.le])
  have hstep1 : cst * (Bq ^ cst * E ^ (Kc + 1) + ed) ≤ cst * (Bq ^ C0 * E ^ Kc + es) := by
    apply mul_le_mul_of_nonneg_left _ hcst.le
    apply add_le_add
    · exact mul_le_mul hBexp hEp (pow_nonneg hE0 _) (Real.rpow_nonneg hB0 C0)
    · exact hes_le
  have hstep2 : LO * (Bq ^ Kc * E ^ Kc) ≤ LO * (Bq ^ C0 * E ^ Kc) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hBK (pow_nonneg hE0 Kc)) hLO0
  have hfinal : cst * (Bq ^ cst * E ^ (Kc + 1) + ed) + Ssum * es + LO * (Bq ^ Kc * E ^ Kc)
      ≤ C0 * (Bq ^ C0 * E ^ Kc + es) := by
    calc cst * (Bq ^ cst * E ^ (Kc + 1) + ed) + Ssum * es + LO * (Bq ^ Kc * E ^ Kc)
        ≤ cst * (Bq ^ C0 * E ^ Kc + es) + Ssum * es + LO * (Bq ^ C0 * E ^ Kc) := by
          linarith [hstep1, hstep2]
      _ = (cst + LO) * (Bq ^ C0 * E ^ Kc) + (cst + Ssum) * es := by ring
      _ ≤ C0 * (Bq ^ C0 * E ^ Kc) + C0 * es := by
          have h1 := mul_le_mul_of_nonneg_right hcstLO
            (mul_nonneg (Real.rpow_nonneg hB0 C0) (pow_nonneg hE0 Kc))
          have h2 := mul_le_mul_of_nonneg_right hcstSsum
            (Real.exp_pos (-(c0 * ‖q‖))).le
          exact add_le_add h1 h2
      _ = C0 * (Bq ^ C0 * E ^ Kc + es) := by ring
  calc ‖stableComplexJet Φ C word (q, w) -
        ∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * soft κ‖
      ≤ ‖stableComplexJet Φ C word (q, w) - stableChargeSum (stableJetCoefficient C word X.coefficient) Kc J q w‖
        + ‖∑ κ ∈ Finset.range Kc, Complex.exp (-(κ : ℂ) * q) * (sharp κ - soft κ)‖
        + ‖Complex.exp (-(Kc : ℂ) * q) * sharp Kc‖ := htri
    _ ≤ cst * (Bq ^ cst * E ^ (Kc + 1) + ed) + Ssum * es + LO * (Bq ^ Kc * E ^ Kc) := by
        rw [hBq, hE, hes, hed]
        linarith [hderb, hmiddle, hleftover]
    _ ≤ C0 * (Bq ^ C0 * E ^ Kc + es) := hfinal
    _ = C0 * ((1 + ‖q‖) ^ C0 * ‖Complex.exp (-q)‖ ^ Kc + Real.exp (-(c0 * ‖q‖))) := by
        rw [hBq, hE, hes]

end Hilbert16.OneRateLayers
