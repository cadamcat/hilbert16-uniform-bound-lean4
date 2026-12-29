import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerLetterGraph
import Hilbert16.BoxKernels.PowerLetter
/-!
# Equal-end letters over the doubled factor ball

At one parameter point the factor is analytic on the profile-state pairs
whose full argument lies in the doubled factor ball. That open slice is the domain
of the equal-end anchor cover, so the letters no longer ask for a separate
analyticity hypothesis. A subarc at the same parameter point is covered
when its left chart pair lies in the supplied compact anchor and its
chart clocks are close.
Source: 09-subdivision.tex:69–76,233–254; 10-terminal.tex:180–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Profile-state pairs whose factor argument lies in the doubled factor ball.
The doubled ball is the domain on which the factor field is defined
(`larger_room`); the spare `radius` of room around the `room` ball is what
the origin transverse program consumes. -/
def powerFactorSlice {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    Set (Space N.profiles.count × ℝ) :=
  (fun Y : Space N.profiles.count × ℝ =>
    complexify (N.factor.arguments p Y.1 Y.2)) ⁻¹'
      ball N.factor.center (2 * N.factor.radius)

theorem powerFactorArgument_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (Y : Space N.profiles.count × ℝ) :
    AnalyticAt ℝ (fun W : Space N.profiles.count × ℝ =>
      N.factor.arguments p W.1 W.2) Y := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [ScalarFactor.arguments, Fin.append_left]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact analyticAt_const
    · simp only [Fin.append_right]
      exact ((ContinuousLinearMap.proj j : Space N.profiles.count →L[ℝ] ℝ).analyticAt
        Y.1).comp analyticAt_fst
  · simp only [ScalarFactor.arguments, Fin.append_right]
    exact analyticAt_snd

theorem powerFactorSlice_analytic {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) :
    AnalyticOnNhd ℝ (fun Y => N.factor.value p Y.1 Y.2) (powerFactorSlice N p) := by
  intro Y hY
  have hdom : complexify (N.factor.arguments p Y.1 Y.2) ∈ N.factor.field.domain :=
    N.factor.larger_room (by simpa [powerFactorSlice] using hY)
  have hreal : AnalyticAt ℝ
      (fun W => N.factor.field.realValue (N.factor.arguments p W.1 W.2)) Y :=
    AnalyticAt.comp (f := fun W : Space N.profiles.count × ℝ =>
        N.factor.arguments p W.1 W.2) (x := Y)
      (boundedField_realValue_analytic N.factor.field _ hdom)
      (powerFactorArgument_analytic N p Y)
  simpa [ScalarFactor.value] using hreal

end Hilbert16.BoxKernels
