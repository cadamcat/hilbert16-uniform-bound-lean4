import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Linear expressions retaining the original additive coordinates

The certificate layout is retained as a linear map, without imposing a
coordinate convention on the original independent arguments.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Hilbert16.Blueprint

def firstMap {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (L : E →L[ℝ] F × G) : E →L[ℝ] F := (ContinuousLinearMap.fst ℝ F G).comp L

def restMap {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup G] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    (L : E →L[ℝ] F × G) : E →L[ℝ] G := (ContinuousLinearMap.snd ℝ F G).comp L

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def innerMap : Space a →L[ℝ] ℝ := firstMap C.layout.toContinuousLinearMap
def outerMap : Space a →L[ℝ] ℝ := firstMap (restMap C.layout.toContinuousLinearMap)
def deltaMap : Space a →L[ℝ] ℝ := firstMap (restMap (restMap C.layout.toContinuousLinearMap))
def slowMap : Space a →L[ℝ] Space S.slow.count :=
  firstMap (restMap (restMap (restMap C.layout.toContinuousLinearMap)))
def leftMap : Space a →L[ℝ] Space S.left.count :=
  firstMap (restMap (restMap (restMap (restMap C.layout.toContinuousLinearMap))))
def rightMap : Space a →L[ℝ] Space S.right.count :=
  firstMap (restMap (restMap (restMap (restMap (restMap C.layout.toContinuousLinearMap)))))
def inputMap : Space a →L[ℝ] ℝ :=
  firstMap (restMap (restMap (restMap (restMap (restMap (restMap C.layout.toContinuousLinearMap))))))
def parameterMap : Space a →L[ℝ] Space S.ordinaryDimension :=
  restMap (restMap (restMap (restMap (restMap (restMap (restMap C.layout.toContinuousLinearMap))))))

def linearCoordinate {n p : ℕ} (L : Space n →L[ℝ] Space p) (j : Fin p) :
    CallFreeTerminalExpression n := terminalLinearExpression ((ContinuousLinearMap.proj j).comp L)

theorem linearCoordinate_eval {n p : ℕ} (L : Space n →L[ℝ] Space p) (j : Fin p) (x : Space n) :
    (linearCoordinate L j).eval x = L x j := terminalLinearExpression_eval _ _

theorem linearCoordinate_regular {n p : ℕ} (L : Space n →L[ℝ] Space p) (j : Fin p) (x : Space n) :
    (linearCoordinate L j).RegularAt x := terminalLinearExpression_regular _ _

def linearExponential {n : ℕ} (c : ℝ) (L : Space n →L[ℝ] ℝ) : CallFreeTerminalExpression n :=
  .affineExponential c (fun j => L (Pi.single j 1))

theorem linearExponential_eval {n : ℕ} (c : ℝ) (L : Space n →L[ℝ] ℝ) (x : Space n) :
    (linearExponential c L).eval x = Real.exp (c + L x) := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by ext k; simp [Pi.single_apply]
  change Real.exp (c + ∑ j, L (Pi.single j 1) * x j) = _
  congr 2
  conv_rhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

end Hilbert16.RawPackets.AdditiveBActionNormalization
