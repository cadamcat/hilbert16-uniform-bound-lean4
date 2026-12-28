import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BothEstimates
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryTestPoints
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarEstimate
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrackedRegime
/-! # The common arithmetic of the two comparison domains

All operations act on the two readings of the same expression.
Partial derivatives use the corresponding independent indices.
Source: `05-elimination.tex:264–281,309–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest.bothEstimates

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy loss b₁ b₂ B pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {time : ℕ → ℕ} {h : I.Earlier E} {dim : I.k = E.k} {p : CommonInputs U E R.mode.fresh}
  {u f : Space (U.n + U.k) → ℝ} {v g : Space (E.n + E.k) → ℝ}
  (calculus : Packages.FormulaPacketClosure source)
  (equation : R.openingEquation h time) (test : R.testInputs h dim p pw)

include calculus equation test

theorem weaken {o t b' : ℕ} (both : R.bothEstimates h dim p pw B order accuracy loss u v)
    (ho : o ≤ order) (ht : t ≤ accuracy) (hl : loss ≤ b') :
    R.bothEstimates h dim p pw B o t b' u v := by
  refine ⟨both.1.weaken test.2.2.2.1 ho ht hl, ?_⟩
  intro Z tail fixed
  exact (both.ordinary_scalar fixed).weaken (equation.current_units calculus tail) ho ht hl

theorem const (c : ℝ) :
    R.bothEstimates h dim p pw B order accuracy 0 (fun _ => c) (fun _ => c) := by
  refine ⟨CommonInputs.scalarEstimate.const test.2.2.2.1 p c, ?_⟩
  intro Z tail _
  exact CommonInputs.scalarEstimate.const (equation.current_units calculus tail) p c

theorem add (left : R.bothEstimates h dim p pw B order accuracy b₁ u v)
    (right : R.bothEstimates h dim p pw B order accuracy b₂ f g) :
    R.bothEstimates h dim p pw B order accuracy (max b₁ b₂)
      (fun x => u x + f x) (fun y => v y + g y) := by
  refine ⟨left.1.add test.2.2.2.1 right.1, ?_⟩
  intro Z tail fixed
  exact (left.ordinary_scalar fixed).add (equation.current_units calculus tail)
    (right.ordinary_scalar fixed)

theorem mul (left : R.bothEstimates h dim p pw B order (accuracy + max b₁ b₂) b₁ u v)
    (right : R.bothEstimates h dim p pw B order (accuracy + max b₁ b₂) b₂ f g) :
    R.bothEstimates h dim p pw B order accuracy (b₁ + b₂)
      (fun x => u x * f x) (fun y => v y * g y) := by
  refine ⟨left.1.mul test.2.2.2.1 right.1, ?_⟩
  intro Z tail fixed
  exact (left.ordinary_scalar fixed).mul (equation.current_units calculus tail)
    (right.ordinary_scalar fixed)

theorem differentiate (both : R.bothEstimates h dim p pw B (order + 1) accuracy loss u v)
    (i : Fin (U.n + U.k)) :
    R.bothEstimates h dim p pw B order accuracy loss
      (fun x => fderiv ℝ u x (Pi.single i 1)) (fun y => fderiv ℝ v y (Pi.single (p.position i) 1)) := by
  refine ⟨both.1.partial test.2.2.2.1 i, ?_⟩
  intro Z tail fixed
  exact (both.ordinary_scalar fixed).partial (equation.current_units calculus tail) i

#print axioms weaken
#print axioms const
#print axioms add
#print axioms mul
#print axioms differentiate

end Hilbert16.CleanRoom.LiftRequest.bothEstimates
