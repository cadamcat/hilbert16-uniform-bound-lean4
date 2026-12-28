import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ActualSmallSlopeBoxes
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchInnerField
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.CriticalBranchPreparation
import Hilbert16.ScalarSubdivision.CriticalBranchRetainedOrder
import Hilbert16.ScalarSubdivision.GuardedInnerExtensions
import Hilbert16.ScalarSubdivision.StateScaling
/-! # Actual retained-order inner boxes and inherited absolute bounds -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

namespace RegularCriticalBranch

/-- A bounded normalized slope retains the selected order, on the same
actual physical chart and larger state disk.
Source: 09-subdivision.tex:516–520. -/
theorem exists_retainedOrderInnerBox (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {K H b : ℝ} (hK : 1 ≤ K) (hH : 0 < H) (hb : 0 ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (s : Space (a + 1) → ℝ)
        (D : StateScalingDomain C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ))),
        (∀ x ∈ D.region,
          let q := clockBasePoint P x
          0 < s q ∧ s q ≤ δ ∧ C.radius q ≤ K * s q ∧
            |innerScalingSlope s q / C.innerLeading q 1 (s q)| ≤ b ∧
            |((stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D).coordinate x).2| < H) →
        ∃ Q : UniformBoxForm (stateScalingPiece C.positiveCenterPiece (fun p τ => s (Fin.snoc p τ)) D),
          Q.order = n + 1 ∧ Q.radius = H ∧
            Q.extension = C.guardedInnerExtension s (fun _ => 1) (innerScalingSlope s) H ∧
            Q.scale = fun p τ => ((n + 1).factorial : ℝ) / 2 *
              |C.innerLeading (Fin.snoc p τ) 1 (s (Fin.snoc p τ))| := by
  obtain ⟨δ₀, U, hδ₀, hU, hbounds⟩ := C.retained_order_inner_bounds hn hK hH hb
  let δ := min δ₀ (B.radius / (4 * H))
  let c : ℝ := ((n + 1).factorial : ℝ) / 2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hδ : 0 < δ := lt_min hδ₀ (div_pos B.radius_positive (by positivity))
  refine ⟨δ, hδ, ?_⟩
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
  have hbounds' {x : Space (a + 2)} (hx : x ∈ D.region) := hbounds _ (hbase hx) _
    (hdata x hx).1 ((hdata x hx).2.1.trans (min_le_left _ _)) (hdata x hx).2.2.1
    1 (innerScalingSlope s (clockBasePoint P x)) one_ne_zero (hdata x hx).2.2.2.1
  refine ⟨{
    order := n + 1
    radius := H
    constant := U / c
    radius_positive := hH
    constant_positive := div_pos hU hc
    scale := fun p τ => c * |C.innerLeading (Fin.snoc p τ) 1 (s (Fin.snoc p τ))|
    scale_positive := ?_
    extension := F
    analytic := C.guardedInnerExtension_analytic s (fun _ => 1) (innerScalingSlope s) hH
    actual := ?_
    estimates := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro x hx
    rw [← clockBasePoint_eq]
    exact mul_pos hc (abs_pos.mpr
      (C.innerLeading_ne_zero (hbase hx) one_ne_zero (ne_of_gt (hdata x hx).1)))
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
      apply ((hbounds' hx).1 z hz).trans_eq
      field_simp [ne_of_gt hc]
    · change c * |C.innerLeading _ 1 (s _)| ≤
        ∑ j ∈ Finset.range (n + 1 + 1), ‖iteratedDeriv j (F _ _) _‖
      dsimp only [F]
      rw [heq, hq]
      have hz : ‖((R.coordinate x).2 : ℂ)‖ ≤ H := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using (hdata x hx).2.2.2.2.le
      exact ((hbounds' hx).2 _ hz).trans
        (Finset.single_le_sum (fun j _ => norm_nonneg (iteratedDeriv j _ _))
          (Finset.mem_range.mpr (show n + 1 < n + 1 + 1 by omega)))

end RegularCriticalBranch

#print axioms RegularCriticalBranch.exists_retainedOrderInnerBox

end Hilbert16.ScalarSubdivision
