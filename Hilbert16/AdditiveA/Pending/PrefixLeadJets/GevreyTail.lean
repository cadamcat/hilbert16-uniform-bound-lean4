import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
/-! # Tails of Gevrey polynomials below their optimal order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A single summand `c * z ^ j` with `j < J₂` has norm at most `G * (1/2)^j`, because
`j! ≤ j^j ≤ J₂^j` and `G * J₂ * ‖z‖ ≤ 1/2`. -/
private lemma norm_sum_Ico_gevrey_summand_le {G : ℝ} (hG : 0 ≤ G) (z : ℂ) {J₂ j : ℕ}
    (hjJ : j < J₂) (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) (c : ℂ)
    (hc : ‖c‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) :
    ‖c * z ^ j‖ ≤ G * (1 / 2 : ℝ) ^ j := by
  have hfac : (j.factorial : ℝ) ≤ (J₂ : ℝ) ^ j := by
    have h1 : j.factorial ≤ j ^ j := Nat.factorial_le_pow j
    have h2 : j ^ j ≤ J₂ ^ j := Nat.pow_le_pow_left hjJ.le j
    exact_mod_cast h1.trans h2
  have hq0 : 0 ≤ G * (J₂ : ℝ) * ‖z‖ :=
    mul_nonneg (mul_nonneg hG (Nat.cast_nonneg J₂)) (norm_nonneg z)
  have hpow : (G * (J₂ : ℝ) * ‖z‖) ^ j ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_left₀ hq0 hsmall j
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖z‖ ^ j
      ≤ (G ^ (j + 1) * (j.factorial : ℝ)) * ‖z‖ ^ j :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg z) j)
    _ ≤ (G ^ (j + 1) * (J₂ : ℝ) ^ j) * ‖z‖ ^ j :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hfac (pow_nonneg hG _))
          (pow_nonneg (norm_nonneg z) j)
    _ = G * (G * (J₂ : ℝ) * ‖z‖) ^ j := by ring
    _ ≤ G * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hpow hG

/-- A segment `J₁ ≤ j < J₂` of a Gevrey series `|c_j| ≤ G^{j+1} j!` at a point with
`G J₂ |z| ≤ 1/2` is at most `2 G 2^{-J₁}`.

Proof sketch: for `j < J₂`, `‖c j * z ^ j‖ ≤ G^{j+1} j! ‖z‖^j ≤ G (G j ‖z‖)^j ≤ G (1/2)^j`
(`Nat.factorial_le_pow`: `j! ≤ j^j`; `G j ‖z‖ ≤ G J₂ ‖z‖ ≤ 1/2`, `pow_le_pow_left₀`). Sum by
`norm_sum_le` and compare with the geometric series from `J₁`: `∑_{j ∈ Ico J₁ J₂} (1/2)^j ≤
2 (1/2)^{J₁}` (`geom_sum_Ico_le_of_lt_one`, or `sum_geometric_two_le` after the shift
`Finset.sum_Ico_eq_sum_range`). As `norm_optimalGevreySum_le`
(`Pending/PrefixColumnStructure/OptimalGevreySum.lean`). Source: `06-additive.tex:945–976`. -/
theorem norm_sum_Ico_gevrey_le {G : ℝ} (hG : 0 ≤ G) (c : ℕ → ℂ)
    (hc : ∀ j, ‖c j‖ ≤ G ^ (j + 1) * (j.factorial : ℝ)) (z : ℂ) {J₁ J₂ : ℕ}
    (hsmall : G * (J₂ : ℝ) * ‖z‖ ≤ 1 / 2) :
    ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖ ≤ 2 * G * (1 / 2) ^ J₁ := by
  have hterm : ∀ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ ≤ G * (1 / 2 : ℝ) ^ j := fun j hj =>
    norm_sum_Ico_gevrey_summand_le hG z (Finset.mem_Ico.mp hj).2 hsmall (c j) (hc j)
  have hgeom : ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ J₁ := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J₁ := by positivity
    calc (1 / 2 : ℝ) ^ J₁ * ∑ k ∈ Finset.range (J₂ - J₁), (1 / 2 : ℝ) ^ k
        ≤ (1 / 2 : ℝ) ^ J₁ * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hpos
      _ = 2 * (1 / 2 : ℝ) ^ J₁ := by ring
  calc ‖∑ j ∈ Finset.Ico J₁ J₂, c j * z ^ j‖
      ≤ ∑ j ∈ Finset.Ico J₁ J₂, ‖c j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico J₁ J₂, G * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hterm
    _ = G * ∑ j ∈ Finset.Ico J₁ J₂, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ G * (2 * (1 / 2 : ℝ) ^ J₁) := mul_le_mul_of_nonneg_left hgeom hG
    _ = 2 * G * (1 / 2) ^ J₁ := by ring

end Hilbert16.AdditiveA
