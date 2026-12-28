import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOriginalOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.MixedCoordinates
/-! # Finite expressions for the independent layer coordinate blocks -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)

def layerClockLinear : Space a →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ _).comp C.layout.toContinuousLinearMap

def layerLayoutExpression (j : Fin (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) :
    CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp
    ((layerEquiv S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.comp
      C.layout.toContinuousLinearMap))

def layerClockExpression : CallFreeTerminalExpression a := terminalLinearExpression (layerClockLinear C)
def layerLeftExpression (j : Fin S.left.count) : CallFreeTerminalExpression a :=
  layerLayoutExpression C (Fin.natAdd 1 (Fin.castAdd _ j))
def layerRightExpression (j : Fin S.right.count) : CallFreeTerminalExpression a :=
  layerLayoutExpression C (Fin.natAdd 1 (Fin.natAdd S.left.count (Fin.castAdd _ j)))
def layerInputExpression : CallFreeTerminalExpression a :=
  layerLayoutExpression C (Fin.natAdd 1 (Fin.natAdd S.left.count
    (Fin.natAdd S.right.count (Fin.castAdd _ (0 : Fin 1)))))
def layerParameterExpression (j : Fin S.ordinaryDimension) : CallFreeTerminalExpression a :=
  layerLayoutExpression C (Fin.natAdd 1 (Fin.natAdd S.left.count
    (Fin.natAdd S.right.count (Fin.natAdd 1 j))))

theorem layerClockExpression_eval (x : Space a) :
    (layerClockExpression C).eval x = (C.layout x).1 := terminalLinearExpression_eval _ _
theorem layerLeftExpression_eval (j : Fin S.left.count) (x : Space a) :
    (layerLeftExpression C j).eval x = (C.layout x).2.1 j := by
  unfold layerLeftExpression layerLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [layerEquiv, layerEquivLin]
theorem layerRightExpression_eval (j : Fin S.right.count) (x : Space a) :
    (layerRightExpression C j).eval x = (C.layout x).2.2.1 j := by
  unfold layerRightExpression layerLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [layerEquiv, layerEquivLin]
theorem layerInputExpression_eval (x : Space a) :
    (layerInputExpression C).eval x = (C.layout x).2.2.2.1 := by
  unfold layerInputExpression layerLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [layerEquiv, layerEquivLin]
theorem layerParameterExpression_eval (j : Fin S.ordinaryDimension) (x : Space a) :
    (layerParameterExpression C j).eval x = (C.layout x).2.2.2.2 j := by
  unfold layerParameterExpression layerLayoutExpression
  rw [terminalLinearExpression_eval]
  simp [layerEquiv, layerEquivLin]

def layerClockExponential (c k : ℝ) : CallFreeTerminalExpression a :=
  .affineExponential c (fun j => k * layerClockLinear C (Pi.single j 1))

theorem layerClockExponential_eval (c k : ℝ) (x : Space a) :
    (layerClockExponential C c k).eval x = Real.exp (c + k * (C.layout x).1) := by
  have hx : x = ∑ j : Fin a, x j • Pi.single j (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  have hsum : ∑ j : Fin a, layerClockLinear C (Pi.single j 1) * x j = (C.layout x).1 := by
    change _ = layerClockLinear C x
    conv_rhs => rw [hx]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  change Real.exp (c + ∑ j, k * layerClockLinear C (Pi.single j 1) * x j) = _
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hsum]

/-- The five independent coordinate blocks are assembled without graph
restrictions. Source: 10-terminal.tex:846–945. -/
def layerExpressionPack {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (q : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) : Fin (1 + (e + (h + (1 + p)))) → TerminalExpression P :=
  Fin.append (fun _ : Fin 1 => q)
    (Fin.append E (Fin.append H (Fin.append (fun _ : Fin 1 => z) η)))

theorem layerExpressionPack_eval {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (q : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) (x : Space D) :
    (fun j => (layerExpressionPack q E H z η j).eval x) =
      (layerEquiv e h p).symm (q.eval x, (fun j => (E j).eval x),
        (fun j => (H j).eval x), z.eval x, (fun j => (η j).eval x)) := by
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp [layerExpressionPack, layerEquiv, layerEquivLin]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [layerExpressionPack, layerEquiv, layerEquivLin]
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp [layerExpressionPack, layerEquiv, layerEquivLin]
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [layerExpressionPack, layerEquiv, layerEquivLin]

theorem layerExpressionPack_regular {D calls e h p : ℕ} {P : Fin calls → PrimitiveCall D}
    (q : TerminalExpression P) (E : Fin e → TerminalExpression P)
    (H : Fin h → TerminalExpression P) (z : TerminalExpression P)
    (η : Fin p → TerminalExpression P) (x : Space D)
    (hq : q.RegularAt x) (hE : ∀ j, (E j).RegularAt x) (hH : ∀ j, (H j).RegularAt x)
    (hz : z.RegularAt x) (hη : ∀ j, (η j).RegularAt x) :
    ∀ j, (layerExpressionPack q E H z η j).RegularAt x := by
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa only [layerExpressionPack, Fin.append_left] using hq
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [layerExpressionPack, Fin.append_left, Fin.append_right] using hE j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [layerExpressionPack, Fin.append_left, Fin.append_right] using hH j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [layerExpressionPack, Fin.append_left, Fin.append_right] using hz
        · simpa only [layerExpressionPack, Fin.append_right] using hη j

end Hilbert16.RawPackets
