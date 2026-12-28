import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchLargeSlope
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.GuardedInnerExtensions
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual first-order inner boxes in the large-slope regime -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- The full physical inner field has a uniform box of order one when
its actual logarithmic drift dominates. Source: 09-subdivision.tex:511–515. -/
theorem exists_largeSlopeInnerBox (C : RegularCriticalBranch P B n θ)
    {K H : ℝ} (hK : 1 ≤ K) (hH : 0 < H) :
    ∃ δ β : ℝ, 0 < δ ∧ 0 < β ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ))),
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ C.radius q ≤ K * s q ∧
            β ≤ |innerScalingSlope s q / C.innerLeading q 1 (s q)| ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D),
          Q.order = 1 ∧ Q.radius = H ∧
            Q.extension = C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H := by
  obtain ⟨δ₀, β, U, hδ₀, hβ, hU, hbounds⟩ := C.large_slope_inner_bounds hK hH
  let δ := min δ₀ (B.radius / (4 * H))
  have hδ : 0 < δ := lt_min hδ₀ (div_pos B.radius_positive (by positivity))
  refine ⟨δ, β, hδ, hβ, ?_⟩
  intro s D hdata
  let R := stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D
  let F := C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H
  have hbase {x : Space (a + 2)} (hx : x ∈ D.region) :
      clockBasePoint P x ∈ C.center.base := (D.subset hx).2.1
  have hroom {x : Space (a + 2)} (hx : x ∈ D.region) :
      s (clockBasePoint P x) * (2 * H) ≤ B.radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 4 * H by positivity)).mp
      ((hdata x hx).2.1.trans (min_le_right _ _))
    nlinarith
  have hvalid {x : Space (a + 2)} (hx : x ∈ D.region) :
      C.innerClockValid s H (Fin.snoc (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1) := by
    change C.innerClockValid s H (Fin.snoc (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1)
    rw [← clockBasePoint_eq]
    exact ⟨hbase hx, (hdata x hx).1, hroom hx⟩
  have hb {x : Space (a + 2)} (hx : x ∈ D.region) := hbounds _ (hbase hx) _
    (hdata x hx).1 ((hdata x hx).2.1.trans (min_le_left _ _)) (hdata x hx).2.2.1
    1 (innerScalingSlope s (clockBasePoint P x)) one_ne_zero (hdata x hx).2.2.2.1
  refine ⟨{
    order := 1
    radius := H
    constant := 2 * U
    radius_positive := hH
    constant_positive := mul_pos (by norm_num) hU
    scale := fun p τ => |innerScalingSlope s (Fin.snoc p τ)| / 2
    scale_positive := ?_
    extension := F
    analytic := C.guardedInnerExtension_analytic s (fun _ => 1) (innerScalingSlope s) hH
    actual := ?_
    estimates := ?_ }, rfl, rfl, rfl⟩
  · intro x hx
    rw [← clockBasePoint_eq]
    exact half_pos (abs_pos.mpr (hb hx).1)
  · intro x hx
    change C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H _ _ _ = _
    rw [C.guardedInnerExtension_eq s (fun _ => 1) (innerScalingSlope s) (hvalid hx)]
    have hactual := C.innerExtension_actual (fun p τ => s (Fin.snoc p τ)) D hx
    have hclock : (R.coordinate x).1 = (P.coordinate x).1 := rfl
    simpa only [hclock, innerScalingSlope, clockDerivative, clockBasePoint_eq,
      Fin.init_snoc, Fin.snoc_last] using hactual
  · intro x hx
    have heq := C.guardedInnerExtension_eq s (fun _ => 1) (innerScalingSlope s) (hvalid hx)
    have hq : Fin.snoc (fun j => x (Fin.castAdd 2 j)) (R.coordinate x).1 = clockBasePoint P x := by
      rw [clockBasePoint_eq]
      rfl
    refine ⟨(hdata x hx).2.2.2.2, ?_, ?_⟩
    · intro z hz
      change ‖C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H _ _ z‖ ≤ _
      rw [heq, hq]
      exact ((hb hx).2.1 z hz).trans_eq (by ring)
    · change |innerScalingSlope s _| / 2 ≤ ∑ j ∈ Finset.range (1 + 1), ‖iteratedDeriv j (F _ _) _‖
      dsimp only [F]
      rw [heq, hq]
      have hz : ‖((R.coordinate x).2 : ℂ)‖ ≤ H := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using (hdata x hx).2.2.2.2.le
      have h := (hb hx).2.2 _ hz
      have hsingle := Finset.single_le_sum
        (fun j _ => norm_nonneg (iteratedDeriv j
          (C.innerExtension (clockBasePoint P x) 1 (s (clockBasePoint P x))
            (innerScalingSlope s (clockBasePoint P x))) ((R.coordinate x).2 : ℂ)))
        (Finset.mem_range.mpr (show 1 < 1 + 1 by omega))
      rw [iteratedDeriv_one] at hsingle
      exact h.trans hsingle

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_largeSlopeInnerBox

end Hilbert16.ScalarSubdivision
