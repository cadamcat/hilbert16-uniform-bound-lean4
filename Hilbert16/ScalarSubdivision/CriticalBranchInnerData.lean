import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.NormalizedInnerCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
/-! # Actual prepared critical branches and the compact inner polynomial -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (AnalyticCellPartition PreparedFamily)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

def innerCoefficients (C : RegularCriticalBranch P B n θ) (s : ℝ)
    (q : Space (a + 1)) : Fin (n + 1) → ℝ :=
  normalizedLowerCoefficients (C.coefficient (n + 1) q)
    (fun j : Fin (n + 1) => C.coefficient j.val q) s

theorem innerCoefficients_mem_centered (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) {s K : ℝ} (hK : 1 ≤ K)
    (hpos : 0 < C.radius q) (hcompare : K⁻¹ * s ≤ C.radius q ∧ C.radius q ≤ K * s) :
    C.innerCoefficients s q ∈ centeredCoefficientSet n (K ^ (n + 1)) ((K ^ (n + 1))⁻¹) := by
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hs : 0 < s := by
    have h := hpos.trans_le hcompare.2
    exact (mul_pos_iff_of_pos_left hKpos).mp h
  have hlower : s ≤ K * C.radius q := by
    have h := mul_le_mul_of_nonneg_left hcompare.1 hKpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hKpos), one_mul] using h
  apply normalizedLowerCoefficients_mem_centered _ _ _ hs hK hcompare.2 hlower hpos
  exact C.coefficient_zero hn hq

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
