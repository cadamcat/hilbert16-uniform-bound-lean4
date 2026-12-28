import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ScalarRestrictions
import Hilbert16.TerminalModels.LaterFrameRootCore
import Hilbert16.TerminalModels.RescaledRootFields
import Hilbert16.TerminalModels.RootSmallCharts
/-! # Later frames of simple-root charts with a narrow state window

A piece of a prepared simple-root box on which the actual root is the real
slice of one holomorphic root of the factor in the ordinary and profile
arguments, and the state stays in a narrow window around it. For a later
tolerance, the all-small cut keeps the clock and the remaining clock range
is cut into contact bins; on each, the zero-profile root is the holomorphic
root at the baseline arguments, and the core-and-shell cut applies.
Source: 09-subdivision.tex:115–145,365–401.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A definable open part of a prepared root box with one holomorphic root
chart in the joint ordinary and profile arguments, which is the actual root
there, and a state window around it. -/
structure RootChartData {P : ScalarIdentityPiece A} {ε : ℝ} (R : PreparedRootBox P ε) where
  region : Set (Space (a + 2))
  subset : region ⊆ P.region
  fiber_open : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ region}
  definable : GloballySubanalytic region
  chart : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count) → ℂ
  γ : ComplexSpace (R.box.factor.ordinaryCount + R.box.profiles.count)
  r : ℝ
  r_positive : 0 < r
  chart_analytic : AnalyticOnNhd ℂ chart (ball γ (4 * r))
  chart_zero : ∀ g ∈ ball γ (4 * r),
    R.box.factor.field.value (Fin.append g (fun _ : Fin 1 => chart g)) = 0
  chart_room : ∀ g ∈ ball γ (4 * r),
    Fin.append g (fun _ : Fin 1 => chart g) ∈
      ball R.box.factor.center (3 / 2 * R.box.factor.radius)
  chart_real : ∀ g : Space (R.box.factor.ordinaryCount + R.box.profiles.count),
    complexify g ∈ ball γ (4 * r) → (chart (complexify g)).im = 0
  chart_margin : ∀ g ∈ ball γ (4 * r), R.margin / 2 ≤
    ‖deriv (fun z => R.box.factor.field.value (Fin.append g (fun _ : Fin 1 => z))) (chart g)‖
  lip : ℝ
  lip_nonneg : 0 ≤ lip
  lipschitz : ∀ u ∈ ball γ (4 * r), ∀ v ∈ ball γ (4 * r), ‖chart v - chart u‖ ≤ lip * ‖v - u‖
  base : ∀ x ∈ region,
    complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
      (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)) ∈
      ball γ r
  root_eq : ∀ x ∈ region,
    R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1) =
      (chart (complexify (Fin.append (R.box.factor.ordinary (fun i => x (Fin.castAdd 2 i)))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)))).re
  window : ℝ
  window_positive : 0 < window
  state_window : ∀ x ∈ region,
    |(P.coordinate x).2 - R.root (fun i => x (Fin.castAdd 2 i))
        (R.box.profiles.value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1)| < window

/-- The piece of a root chart. -/
def RootChartData.piece {P : ScalarIdentityPiece A} {ε : ℝ} {R : PreparedRootBox P ε}
    (D : RootChartData R) : ScalarIdentityPiece A :=
  restrictScalarPiece P D.region D.subset D.fiber_open D.definable

end Hilbert16.TerminalModels
