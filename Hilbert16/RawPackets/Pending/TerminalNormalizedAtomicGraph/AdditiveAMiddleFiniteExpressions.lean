import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
/-! # Independent middle arguments as finite signed-power expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {d calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + 1)))

def additiveAMiddleOldExpression (e : CallFreeTerminalExpression a) : TerminalExpression P :=
  liftCallFreeTerminal P (Fin.castAddEmb (d + 1)) e

theorem additiveAMiddleOldExpression_eval (e : CallFreeTerminalExpression a) (z : Space (a + (d + 1))) :
    (additiveAMiddleOldExpression P e).eval z = e.eval (firstBlockCLM a (d + 1) z) :=
  liftCallFreeTerminal_eval _ _ _ _

def additiveAMiddleAmplitudeExpression (A : ℝ) (j : Fin S.slow.count) : TerminalExpression P :=
  .mul (additiveAMiddleOldExpression P (additiveAActionProfileExpression C j))
    (if S.slow.exponent j < 0 then .constant (Real.rpow A (S.slow.exponent j : ℝ))
      else .rationalPower (terminalFlattenEmbedding a d 1 ((0 : Fin 1).natAdd (a + d))) (S.slow.exponent j))

def additiveAMiddleFlatExpressions (A : ℝ) (v : TerminalExpression P) :
    Fin (3 + (S.slow.count + (1 + S.ordinaryDimension))) → TerminalExpression P :=
  Fin.append ![additiveAMiddleOldExpression P (additiveAMiddleInnerExpression C A),
    additiveAMiddleOldExpression P (additiveAMiddleOuterExpression C A),
    .mul (.constant A⁻¹) (additiveAMiddleOldExpression P (additiveAActionDeltaExpression C))]
    (Fin.append (additiveAMiddleAmplitudeExpression C P A)
      (Fin.append ![v] (fun j => additiveAMiddleOldExpression P (additiveAActionParameterExpression C j))))

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

def additiveAMiddleFiniteExpressions (A : ℝ) (v : TerminalExpression P)
    (j : Fin Q.call.argumentCount) : TerminalExpression P :=
  terminalLinearCombination ((ContinuousLinearMap.proj j).comp
    (Q.room.certificate.layout.symm.toContinuousLinearMap.comp
      (terminalAdditiveArgumentDecode S.slow.count S.ordinaryDimension))) (additiveAMiddleFlatExpressions C P A v)

/-- The whole independent expression domain retains every signed
amplitude, coefficient and input copy. Only the adjoined ratio coordinate
must be positive; graph equations are not used in this regularity test.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveAMiddleFiniteExpressions_regular (A : ℝ) (v : TerminalExpression P)
    (z : Space (a + (d + 1))) (hv : v.RegularAt z)
    (hpositive : 0 < terminalExtensionNewProjection a d 1 z 0) :
    ∀ j, (additiveAMiddleFiniteExpressions C P Q A v j).RegularAt z := by
  have hold (e : CallFreeTerminalExpression a) (he : ∀ x, e.RegularAt x) :
      (additiveAMiddleOldExpression P e).RegularAt z := (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  have hamp (j : Fin S.slow.count) : (additiveAMiddleAmplitudeExpression C P A j).RegularAt z := by
    refine ⟨hold _ (terminalLinearExpression_regular _), ?_⟩
    split_ifs
    · trivial
    · change 0 < z (terminalFlattenEmbedding a d 1 ((0 : Fin 1).natAdd (a + d)))
      have h := terminalStateCoordinate_eval P (0 : Fin 1) z
      change z (terminalFlattenEmbedding a d 1 ((0 : Fin 1).natAdd (a + d))) = _ at h
      rw [h]
      exact hpositive
  intro j
  apply terminalLinearCombination_regular
  intro k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [additiveAMiddleFlatExpressions, Fin.append_left]
    fin_cases i
    · exact hold _ (additiveAMiddleInnerExpression_regular C A)
    · exact hold _ (additiveAMiddleOuterExpression_regular C A)
    · exact ⟨trivial, hold _ (terminalLinearExpression_regular _)⟩
  · simp only [additiveAMiddleFlatExpressions, Fin.append_right]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact hamp i
    · simp only [Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · fin_cases i
        exact hv
      · simp only [Fin.append_right]
        exact hold _ (terminalLinearExpression_regular _)

end Hilbert16.RawPackets
