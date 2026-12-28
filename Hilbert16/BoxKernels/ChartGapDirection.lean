import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ChartDerivative
import Hilbert16.Challenge
import Hilbert16.TerminalModels.ConstantStateFlows
/-!
# Transverse derivative of a scalar chart covector

The combination `d(state) − (scalar / τ) d(clock)` vanishes on the
polynomial vector field by the scalar field identity. Because the chart
derivative is bijective, the same covector is nonzero on the physical
axis transverse to a nonzero hitting clock.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/-- Shear that subtracts `α` times the clock row from the state row. -/
def chartGapShear (α : ℝ) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ) - α • (ContinuousLinearMap.fst ℝ ℝ ℝ))

theorem chartGapShear_apply (α : ℝ) (v : Plane) :
    chartGapShear α v = (v.1, v.2 - α * v.1) := by
  apply Prod.ext
  · simp [chartGapShear]
  · simp [chartGapShear, smul_eq_mul]

theorem chartGapShear_surjective (α : ℝ) : Function.Surjective (chartGapShear α) := by
  intro q
  refine ⟨(q.1, q.2 + α * q.1), ?_⟩
  rw [chartGapShear_apply]
  apply Prod.ext
  · rfl
  · rw [add_sub_cancel_right]

/-- At a point whose physical hitting clock is nonzero, the chart covector
`d(state) − (scalar / τ) d(clock)` does not vanish on the transverse axis.
Source: 09-subdivision.tex:78–105; 10-terminal.tex:764–844. -/
theorem chart_scalar_transverse_gap_ne
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region)
    (horizontal : Bool)
    (hclock : physicalClock horizontal ((A.field p).toFun z) ≠ 0) :
    fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).2) z
        (Hilbert16.TerminalModels.physicalStateDirection horizontal) -
      (P.scalar p (P.coordinate (Fin.append p (planeCoordinates z))) /
        (P.coordinate (Fin.append p (planeCoordinates z))).1) *
      fderiv ℝ (fun w : Plane =>
        (P.coordinate (Fin.append p (planeCoordinates w))).1) z
        (Hilbert16.TerminalModels.physicalStateDirection horizontal) ≠ 0 := by
  let H : Plane → Plane := fun w => P.coordinate (Fin.append p (planeCoordinates w))
  let x : Space (a + 2) := Fin.append p (planeCoordinates z)
  let V : Plane := (A.field p).toFun z
  let τ : ℝ := (P.coordinate x).1
  let α : ℝ := P.scalar p (P.coordinate x) / τ
  let J : Plane →L[ℝ] Plane := fderiv ℝ H z
  let S : Plane →L[ℝ] Plane := chartGapShear α
  let L : Plane →L[ℝ] Plane := S.comp J
  let dir : Plane := Hilbert16.TerminalModels.physicalStateDirection horizontal
  have hτpos : 0 < τ := P.positive_clock x hz
  have hH : HasFDerivAt H J z :=
    (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
  have hfst : fderiv ℝ (fun w => (H w).1) z =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp J := hH.fst.fderiv
  have hsnd : fderiv ℝ (fun w => (H w).2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp J := hH.snd.fderiv
  have hcomp1 (w : Plane) : (J w).1 = fderiv ℝ (fun t => (H t).1) z w := by
    rw [hfst, ContinuousLinearMap.comp_apply]
    rfl
  have hcomp2 (w : Plane) : (J w).2 = fderiv ℝ (fun t => (H t).2) z w := by
    rw [hsnd, ContinuousLinearMap.comp_apply]
    rfl
  have hclockF : fderiv ℝ (fun w => (H w).1) z V = P.clockVelocity x :=
    (P.clock_velocity p z hz).symm
  have hfieldRaw :
      τ * fderiv ℝ (fun w => (H w).2) z V =
        P.clockVelocity x * P.scalar p (P.coordinate x) :=
    P.field_identity p z hz
  have hstateF :
      fderiv ℝ (fun w => (H w).2) z V =
        P.clockVelocity x * P.scalar p (P.coordinate x) / τ := by
    calc
      fderiv ℝ (fun w => (H w).2) z V
          = τ * fderiv ℝ (fun w => (H w).2) z V / τ :=
            (mul_div_cancel_left₀ _ hτpos.ne').symm
      _ = P.clockVelocity x * P.scalar p (P.coordinate x) / τ :=
            congrArg (fun s => s / τ) hfieldRaw
  have hshear (w : Plane) : (L w).2 = (J w).2 - α * (J w).1 := by
    rw [ContinuousLinearMap.comp_apply, chartGapShear_apply]
  have hLV : (L V).2 = 0 := by
    rw [hshear V, hcomp2 V, hcomp1 V, hstateF, hclockF]
    rw [show α = P.scalar p (P.coordinate x) / τ from rfl]
    rw [div_mul_eq_mul_div, ← sub_div]
    rw [mul_comm (P.scalar p (P.coordinate x)) (P.clockVelocity x), sub_self, zero_div]
  have hLsurj : Function.Surjective L := by
    intro q
    obtain ⟨y, hy⟩ := chartGapShear_surjective α q
    obtain ⟨w, hw⟩ := (P.chart_regular p z hz).2 y
    refine ⟨w, ?_⟩
    rw [ContinuousLinearMap.comp_apply, hw]
    exact hy
  have htrans := Hilbert16.TerminalModels.first_integral_transverse_linear L hLsurj V
    horizontal hclock hLV
  rw [hshear dir, hcomp2 dir, hcomp1 dir] at htrans
  exact htrans

#print axioms chartGapShear_apply
#print axioms chartGapShear_surjective
#print axioms chart_scalar_transverse_gap_ne

end Hilbert16.BoxKernels
