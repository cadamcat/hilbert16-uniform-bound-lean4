import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:579–675`.

For0<delta<=1, delta inverse>=1. The weak prefactor is at most a constant times delta inverse^d0, d0=pairProductLowCount(fastLower,2nu+1). The jet factor max(4,delta inverse)^c<=4^c*delta inverse^c. All inner/factorial/finite-sum terms are fixed at nu; choose a positive larger constant. Take d=d0+c.
Constants: finite pole order independent of event count and bin. -/
theorem mixedRetained_prefactor_pole_order (S : MixedSpec) : ∀ ν : ℝ, 0 ≤ ν → ∃ M : ℝ, 0 < M ∧ ∃ d : ℕ, ∀ delta : ℝ,
    0 < delta → delta ≤ 1 → mixedRetainedComponentPrefactor S ν delta ≤ M * delta⁻¹ ^ d := by
  intro ν hν
  let n := pairProductLowCount S.fastLower (2 * ν + 1)
  let c := mixedSmallClusterBound S ν
  let K : ℝ := 4 ^ n * (n.factorial : ℝ)
  let A : ℝ := max 1 (mixedSmallInnerPrefactor S ν)
  let F : ℝ := ∑ q ∈ Finset.range (c + 1), (1 + |mixedPolynomialLoss q|)
  let M : ℝ := A * K * 4 ^ c * max 1 F
  have hK : 1 ≤ K := by
    dsimp [K]
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.factorial_pos n).ne')
    have hp : 1 ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    simpa using mul_le_mul hp hfac (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  have hA : 0 < A := by
    dsimp [A]
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF_nonneg : 0 ≤ F := by
    dsimp [F]
    positivity
  have hF : F ≤ max 1 F := le_max_right _ _
  have hM : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM, n + c, ?_⟩
  intro delta hdelta hδle
  have hInv : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).2 hδle
  have hN : 1 ≤ 2 * ν + 1 := by linarith
  have hratio : 4 / (2 * ν + 1) ≤ 4 := by
    apply (div_le_iff₀ (by linarith : 0 < 2 * ν + 1)).2
    nlinarith
  have hWeakBase :
      max 1 (max (max 1 delta⁻¹) (4 / (2 * ν + 1))) ≤ 4 * delta⁻¹ := by
    apply max_le
    · nlinarith [hInv]
    · apply max_le
      · rw [max_eq_right hInv]
        nlinarith [hInv]
      · nlinarith [hratio, hInv]
  have hWeak : mixedRetainedWeakPrefactor S ν delta ≤ K * delta⁻¹ ^ n := by
    dsimp [mixedRetainedWeakPrefactor, pairProductPrefactor, n, K]
    calc
      (max 1 (max (max 1 delta⁻¹) (4 / (2 * ν + 1))) ^
          pairProductLowCount S.fastLower (2 * ν + 1)) *
          ((pairProductLowCount S.fastLower (2 * ν + 1)).factorial : ℝ)
          ≤ (4 * delta⁻¹) ^ pairProductLowCount S.fastLower (2 * ν + 1) *
            ((pairProductLowCount S.fastLower (2 * ν + 1)).factorial : ℝ) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (by positivity) hWeakBase _) (by positivity)
      _ = 4 ^ pairProductLowCount S.fastLower (2 * ν + 1) * delta⁻¹ ^
            pairProductLowCount S.fastLower (2 * ν + 1) *
            ((pairProductLowCount S.fastLower (2 * ν + 1)).factorial : ℝ) := by
              rw [mul_pow]
      _ = 4 ^ pairProductLowCount S.fastLower (2 * ν + 1) *
            ((pairProductLowCount S.fastLower (2 * ν + 1)).factorial : ℝ) *
            delta⁻¹ ^ pairProductLowCount S.fastLower (2 * ν + 1) := by ring
      _ = (4 ^ pairProductLowCount S.fastLower (2 * ν + 1) *
            ((pairProductLowCount S.fastLower (2 * ν + 1)).factorial : ℝ)) *
            delta⁻¹ ^ pairProductLowCount S.fastLower (2 * ν + 1) := by ring
  have hWeakMax : max 1 (mixedRetainedWeakPrefactor S ν delta) ≤ K * delta⁻¹ ^ n := by
    apply max_le
    · have hn : 1 ≤ delta⁻¹ ^ n := one_le_pow₀ hInv
      dsimp [K] at hK ⊢
      calc
        1 = 1 * 1 := by ring
        _ ≤ (4 ^ n * (n.factorial : ℝ)) * delta⁻¹ ^ n := by
          exact mul_le_mul hK hn (by norm_num) (by norm_num)
    · exact hWeak
  have hJetBase : max 4 delta⁻¹ ≤ 4 * delta⁻¹ := by
    apply max_le
    · nlinarith [hInv]
    · nlinarith
  have hJet : (max 4 delta⁻¹) ^ c ≤ 4 ^ c * delta⁻¹ ^ c := by
    calc
      (max 4 delta⁻¹) ^ c ≤ (4 * delta⁻¹) ^ c :=
        pow_le_pow_left₀ (by positivity) hJetBase c
      _ = 4 ^ c * delta⁻¹ ^ c := by rw [mul_pow]
  change A * max 1 (mixedRetainedWeakPrefactor S ν delta) *
      (max 4 delta⁻¹) ^ c * F ≤ M * delta⁻¹ ^ (n + c)
  calc
    A * max 1 (mixedRetainedWeakPrefactor S ν delta) *
        (max 4 delta⁻¹) ^ c * F ≤
        A * (K * delta⁻¹ ^ n) * (4 ^ c * delta⁻¹ ^ c) * max 1 F := by
          gcongr
    _ = M * delta⁻¹ ^ (n + c) := by
          dsimp [M, A, K, F]
          rw [pow_add]
          ring

end Hilbert16.MixedLayers
