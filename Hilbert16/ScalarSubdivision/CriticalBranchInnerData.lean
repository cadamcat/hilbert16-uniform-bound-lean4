import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.InnerPolynomialBounds
import Hilbert16.ScalarSubdivision.NormalizedInnerCoefficients
import Hilbert16.ScalarSubdivision.PreparedUnitBounds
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

theorem prepared_innerCoefficients_mem_centered {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (hn : 0 < n) (earlier : Fin m → Space (a + 1) → ℝ)
    (D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0})
    (Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier)) {K : ℝ} (hK : 1 ≤ K)
    (hcompare : ∀ c q, q ∈ D.cell c →
      K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
        C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q)
    (c : Fin D.count) {q : Space (a + 1)} (hq : q ∈ D.cell c) (hpos : 0 < C.radius q) :
    C.innerCoefficients (PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q) q ∈
      centeredCoefficientSet n (K ^ (n + 1)) ((K ^ (n + 1))⁻¹) := by
  have hbase : q ∈ C.center.base := ((D.cover q).mpr ⟨c, hq⟩).1
  exact C.innerCoefficients_mem_centered hn hbase hK hpos (hcompare c q hq)

/-- The actual prepared coefficient image has a uniform lower jet margin,
fixed before every lower-jet restriction and particular state value.
Source: 09-subdivision.tex:487–508. -/
theorem prepared_inner_jet_margin {m : ℕ} (C : RegularCriticalBranch P B n θ)
    (hn : 0 < n) (earlier : Fin m → Space (a + 1) → ℝ)
    (D : AnalyticCellPartition {q ∈ C.center.base | q (Fin.last a) ≠ 0})
    (Q : ∀ c, PreparedFamily (D.cell c) (C.preparationData earlier)) {K : ℝ} (hK : 1 ≤ K)
    (hcompare : ∀ c q, q ∈ D.cell c →
      K⁻¹ * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q ≤ C.radius q ∧
        C.radius q ≤ K * PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q)
    (H : ℝ) :
    ∃ margin : ℝ, 0 < margin ∧ ∀ c q, q ∈ D.cell c → 0 < C.radius q →
      ∀ t ∈ Icc (-H) H, margin ≤ ∑ j ∈ Finset.range (n + 1),
        ‖iteratedDeriv j (fun z : ℂ =>
          (innerMonicPolynomial (C.innerCoefficients
            (PreparedFamily.pureRepresentative (Q c) (radiusIndex n m) q) q)).eval z) (t : ℂ)‖ := by
  have hκ : 0 < (K ^ (n + 1))⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hK) _)
  obtain ⟨margin, hmargin, hbound⟩ :=
    inner_polynomial_jet_lower_bound n (K ^ (n + 1)) ((K ^ (n + 1))⁻¹) H hκ
  exact ⟨margin, hmargin, fun c q hq hpos t ht => hbound _
    (C.prepared_innerCoefficients_mem_centered hn earlier D Q hK hcompare c hq hpos) t ht⟩

end RegularCriticalBranch

#print axioms RegularCriticalBranch.innerCoefficients_mem_centered
#print axioms RegularCriticalBranch.prepared_innerCoefficients_mem_centered
#print axioms RegularCriticalBranch.prepared_inner_jet_margin

end Hilbert16.ScalarSubdivision
