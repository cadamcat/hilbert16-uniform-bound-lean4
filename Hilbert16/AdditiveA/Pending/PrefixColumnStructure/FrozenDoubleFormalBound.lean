import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.OptimalGevreySum
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Uniform bounds for rectangular optimal formal polynomials -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Use `exists_frozenInnerFormalSum_bound` to obtain a constant `Ci ≥ 1`
and an inner polynomial bounded by `Ci * Gf^(r+1) * r!` at each outer
degree `r`. Factor `zQ^r` out of the inner sum and divide its remaining
coefficient by `Ci`. The floor bound for `binOrderOuter`, the positive
outer anchor, `‖zQ‖ ≤ 4 / binAnchor p`, and `hcap` give
`Gf * binOrderOuter * ‖zQ‖ ≤ 3/8 ≤ 1/2`. Apply
`norm_optimalGevreySum_le` to the normalized coefficients and multiply
back by `Ci`. Take `C := max 1 (2 * Ci * Gf)`.
Source: `06-additive.tex:1023–1057,1279–1384,1436–1450`;
`07-regular.tex:459–477`. -/
theorem exists_frozenDoubleFormalSum_bound (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (hcap : (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (p p' : ℤ) (ζ : Fin 5 → ℂ)
      (w : ComplexSpace a) (zQ zq : ℂ),
      ‖ζ‖ ≤ X.radius → w ∈ X.room →
      ‖zQ‖ ≤ 4 / binAnchor p → ‖zq‖ ≤ 4 / binAnchor p' →
      ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
          ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
            chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s‖ ≤ C := by
  classical
  obtain ⟨Ci, hCi, hinner⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  have hspec := (X.formal_bound word sign n' π).choose_spec
  set G₀ := (X.formal_bound word sign n' π).choose
  have hG₀pos : 0 < G₀ := hspec.1
  have hCipos : 0 < Ci := lt_of_lt_of_le one_pos hCi
  have hCiC : (Ci : ℂ) ≠ 0 := by exact_mod_cast hCipos.ne'
  refine ⟨max 1 (2 * Ci * G₀), le_max_left _ _, ?_⟩
  intro p p' ζ w zQ zq hζ hw hzQ hzq
  have hA : 0 < binAnchor p := binAnchor_pos p
  have hJ_le : (binOrderOuter X G word sign n' p : ℝ) ≤
      (3 / 4) * propOuter X G word sign n' * binAnchor p := by
    unfold binOrderOuter
    exact Nat.floor_le
      (mul_nonneg (mul_nonneg (by norm_num) (propOuter_pos X G word sign n').le) hA.le)
  have hAz : binAnchor p * ‖zQ‖ ≤ 4 := by
    calc binAnchor p * ‖zQ‖ ≤ binAnchor p * (4 / binAnchor p) :=
          mul_le_mul_of_nonneg_left hzQ hA.le
      _ = 4 := by field_simp [hA.ne']
  have hsmall : G₀ * (binOrderOuter X G word sign n' p : ℝ) * ‖zQ‖ ≤ 1 / 2 := by
    calc G₀ * (binOrderOuter X G word sign n' p : ℝ) * ‖zQ‖
        ≤ G₀ * ((3 / 4) * propOuter X G word sign n' * binAnchor p) * ‖zQ‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ_le hG₀pos.le) (norm_nonneg zQ)
      _ = (3 / 4) * (G₀ * propOuter X G word sign n') * (binAnchor p * ‖zQ‖) := by ring
      _ ≤ (3 / 4) * (1 / 8) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hcap (by norm_num)) hAz
            (mul_nonneg hA.le (norm_nonneg zQ)) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  obtain ⟨coeff, hcoeff_def⟩ : ∃ f : ℕ → ℂ, ∀ r : ℕ, f r =
      (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) / (Ci : ℂ) :=
    ⟨fun r => (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) / (Ci : ℂ),
      fun r => rfl⟩
  have hcoeff : ∀ r : ℕ, r < binOrderOuter X G word sign n' p →
      ‖coeff r‖ ≤ G₀ ^ (r + 1) * (r.factorial : ℝ) := by
    intro r _hr
    rw [hcoeff_def r, norm_div, Complex.norm_of_nonneg hCipos.le, div_le_iff₀ hCipos]
    have hb := hinner r p' ζ w zq hζ hw hzq
    exact hb.trans_eq (by ring)
  have hgev := norm_optimalGevreySum_le hG₀pos.le zQ hsmall coeff hcoeff
  have hsum : ∀ r : ℕ,
      ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s
      = (∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
          chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zq ^ s) * zQ ^ r := by
    intro r
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hsplit : ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
      ∑ s ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r s κ w) ζ * zQ ^ r * zq ^ s
      = (Ci : ℂ) * ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p), coeff r * zQ ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hsum r, hcoeff_def r]
    field_simp
  rw [hsplit, norm_mul, Complex.norm_of_nonneg hCipos.le]
  calc Ci * ‖∑ r ∈ Finset.range (binOrderOuter X G word sign n' p), coeff r * zQ ^ r‖
      ≤ Ci * (2 * G₀) := mul_le_mul_of_nonneg_left hgev hCipos.le
    _ = 2 * Ci * G₀ := by ring
    _ ≤ max 1 (2 * Ci * G₀) := le_max_right _ _

end Hilbert16.AdditiveA
