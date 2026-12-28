import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalModels.ConnectorKernels
import Hilbert16.TerminalModels.ConnectorPresentations
/-! # Analytic endpoint output coordinates for ordinary connectors -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Filter
open scoped Topology

def connectorOutput (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) : ℝ :=
  (physicalClock (!horizontal) (rightEndpoint (connectorEndpoints d x)) -
    connectorLeftState d horizontal x) / connectorRadius d horizontal sign x

theorem connectorOutput_analytic (d : ℕ) (horizontal : Bool) (sign : ℝ)
    (x : Space (connectorDimension d + 4)) (hx : x ∈ connectorCoordinateRoom d horizontal sign) :
    AnalyticAt ℝ (connectorOutput d horizontal sign) x := by
  have hright : AnalyticAt ℝ (fun y => physicalClock (!horizontal)
      (rightEndpoint (connectorEndpoints d y))) x := by
    cases horizontal
    · exact analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 2
    · exact analyticAt_pi_iff.mp (connectorEndpoints_analytic d x) 3
  exact (hright.sub (connectorLeftState_analytic d horizontal x)).div
    (connectorRadius_analytic d horizontal sign x hx.1) (Real.sqrt_pos.mpr hx.1).ne'

def connectorPresentation (d : ℕ) (K : PolynomialConnectorKernel d) (horizontal : Bool) (sign : ℝ) :
    TerminalPresentation (connectorDimension d + 4) (connectorDimension d + 1) := by
  let G := connectorArgumentGraph d K horizontal sign
  have hG : G.base = connectorBase d K horizontal sign := connectorArgumentGraph_base d K horizontal sign
  have hadmissible : ∀ x ∈ G.base, G.branch x ∈ K.kernel.domain := by
    intro x hx
    rw [hG] at hx
    rw [connectorArgumentGraph_branch d K horizontal sign x hx]
    exact hx.2
  have houtput : AnalyticOnNhd ℝ (connectorOutput d horizontal sign) G.base :=
    fun x hx => connectorOutput_analytic d horizontal sign x ((hG ▸ hx).1)
  exact {
    kernel := K.kernel
    arguments := G
    argument_admissible := hadmissible
    outputCoordinate := connectorOutput d horizontal sign
    output_analytic := houtput
    physicalMismatch := fun x => connectorOutput d horizontal sign x - K.kernel.transfer (G.branch x)
    mismatch_analytic := houtput.sub (K.kernel.transfer_analytic.comp G.branch_analytic hadmissible)
    tied_identity := fun _ _ => rfl }

@[simp] theorem connectorPresentation_kernel (d : ℕ) (K : PolynomialConnectorKernel d)
    (horizontal : Bool) (sign : ℝ) : (connectorPresentation d K horizontal sign).kernel = K.kernel := rfl

end Hilbert16.TerminalModels
