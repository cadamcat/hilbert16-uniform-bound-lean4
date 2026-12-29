import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.EndpointFlow.EndpointFlowGerm
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.EndpointTie
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Actual subarcs represented by logarithmic mixed letters

For an actual subarc whose clock-ordered ends give admitted arguments, the
actual endpoint flow germ, the vanishing of the letter mismatch along every
nearby flow, and the transverse regularity of the mismatch in the proposed
right endpoint give an exact tied endpoint identity.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {nL nR : ℕ}

theorem append_analytic' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {f : E → Space m} {g : E → Space n} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

theorem endpointPair_analytic (w : Space 4 × Plane) :
    AnalyticAt ℝ (fun w : Space 4 × Plane => endpointPair (leftEndpoint w.1) w.2) w := by
  refine AnalyticAt.pi fun idx => ?_
  fin_cases idx
  · exact ((ContinuousLinearMap.proj 0 : Space 4 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  · exact ((ContinuousLinearMap.proj 1 : Space 4 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd

section RightFactor

variable (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ} (N : AnnulusForm P ε)
  (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M : MixedRoom D.spec)
  (V : PolynomialVectorField) (eL : Plane)

/-- The right chart clock of a physical point. -/
def rClock (z : Plane) : ℝ := C.clock j (Fin.append (C.param V) (planeCoordinates z))

/-- The right chart state of a physical point. -/
def rState (z : Plane) : ℝ := C.state j (Fin.append (C.param V) (planeCoordinates z))

/-- Left clock of the fixed left point. -/
def lc0 : ℝ := C.clock i (Fin.append (C.param V) (planeCoordinates eL))

/-- Left state of the fixed left point. -/
def ls0 : ℝ := C.state i (Fin.append (C.param V) (planeCoordinates eL))

/-- Left amplitudes of the fixed left point. -/
def leftAmp0 : Space nL := fun l => annulusChi N (A.parameter V) (D.σ (.inl l)) *
  Real.exp ((D.a (D.σ (.inl l)) : ℝ) * lc0 C i V eL + (D.β (D.σ (.inl l)) : ℝ) * ls0 C i V eL)

/-- Right amplitudes as a function of the right clock. -/
def rightAmpAt (ϑ : ℝ) : Space nR := fun l => annulusChi N (A.parameter V) (D.σ (.inr l)) *
  Real.exp ((D.a (D.σ (.inr l)) : ℝ) * ϑ + (D.β (D.σ (.inr l)) : ℝ) * ls0 C i V eL +
    (D.β (D.σ (.inr l)) : ℝ) * (signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL)))

/-- The argument tuple as a function of the right clock. -/
def argsTupleAt (ϑ : ℝ) : MixedArguments nL nR (N.factor.ordinaryCount + 1) :=
  (ϑ - lc0 C i V eL, (D.κ : ℝ) * signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL),
    leftAmp0 C i N D V eL, rightAmpAt C i N D V eL ϑ, 0,
    Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)))

/-- Mixed arguments as a function of the right clock, for a fixed left point. -/
def argsAt (ϑ : ℝ) : MixedPoint D.spec :=
  (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm (argsTupleAt C i N D V eL ϑ)

/-- The flow side of the mismatch as a function of the right clock. -/
def flowSide (ϑ : ℝ) : ℝ :=
  ls0 C i V eL + signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL) +
    M.kernel.transfer (argsAt C i N D V eL ϑ)

theorem logArgs_right (z : Plane) :
    logArgsOf C i j D (Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N)
      (annulusChi N) V) (endpointPair eL z)) = argsAt C i N D V eL (rClock C j V z) := by
  show (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm _ =
    (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm _
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simp [argsTupleAt, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter, rClock, lc0]
  · simp [argsTupleAt, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter, rClock, lc0]
  · funext l
    simp [argsTupleAt, leftAmp0, lE, lΘL, lΥL, leftPt_letter, lc0, ls0]
    try rfl
  · funext l
    simp [argsTupleAt, rightAmpAt, lH, lΘR, lΘL, lΥL, lLen, rightPt_letter, leftPt_letter,
      rClock, lc0, ls0]
    try rfl
  · simp [argsTupleAt]
  · simp [argsTupleAt]
    try rfl

theorem logMismatch_right (z : Plane) :
    logMismatch C i j D M (Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N)
      (annulusChi N) V) (endpointPair eL z)) =
      rState C j V z - flowSide C i N D M V eL (rClock C j V z) := by
  rw [logMismatch, logArgs_right]
  simp only [logOutput, lΥR, lΥL, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter,
    rightEndpoint_endpointPair, leftEndpoint_endpointPair, lA0_letter, flowSide, rState,
    rClock, lc0, ls0]
  ring

theorem argsAt_analytic (ϑ : ℝ) : AnalyticAt ℝ (argsAt C i N D V eL) ϑ := by
  have hH : AnalyticAt ℝ (rightAmpAt C i N D V eL) ϑ := by
    refine AnalyticAt.pi fun l => ?_
    exact analyticAt_const.mul ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).add
      (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))).rexp)
  have ht : AnalyticAt ℝ (argsTupleAt C i N D V eL) ϑ :=
    (analyticAt_id.sub analyticAt_const).prod
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).prod
        (analyticAt_const.prod (hH.prod (analyticAt_const.prod analyticAt_const))))
  exact ((mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm.toContinuousLinearMap.analyticAt
    _).comp ht

end RightFactor

end Hilbert16.TerminalAnnuli
