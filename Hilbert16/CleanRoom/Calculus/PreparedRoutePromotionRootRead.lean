import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRoutePromotionRoot
import Hilbert16.CleanRoom.Calculus.PreparedRouteRetestStart
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The width at the exact anchors of a selected promoted root -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {index : ℕ → ℕ} {v : ℕ → ℝ} (R : PreparedRootPromotion (P := P) (A := A) index v)
  {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
  (test : Joint.PreparedTested (P := P) (A := A) flag e R.extension R.free)

/-- The selected retest keeps the composite original indices of the
promotion, including the offset of its actual prepared regime.
Source: `04-calculus.tex:1107–1144`; `05-elimination.tex:233–239`. -/
theorem PreparedRootPromotion.selected_clock (a : ℕ) :
    test.anchorMap.subsequence a = index (R.clock (a + test.offset)) :=
  congrFun R.original_indices (a + test.offset)

/-- The strict monomial and its bounded remainder at the literal
prepared retest recover the signed transverse values on that same clock.
Source: `05-elimination.tex:103–118,233–239,725–729`. -/
theorem PreparedRootPromotion.signed_at_selected (a : ℕ) :
    v (R.clock (a + test.offset)) = lateralSign R.sign *
      (test.field.monomial (exponentOfCoordinates R.extension.scaleCount R.exponent) (test.regime.point a) *
        Real.exp (-(R.constant + ∑ j, R.remainder j * packetOrdinaryInput (test.regime.point a) j))) := by
  have ordinary : packetOrdinaryInput (test.regime.point a) = R.extension.flag.ordinary (a + test.offset) := by
    rw [test.point_eq a]
    funext j
    change (Fin.append (R.extension.flag.ordinary (a + test.offset))
      (fun i => R.extension.flag.sequence.scale (a + test.offset) (R.extension.signature.freeNode i)))
      (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (a + test.offset) j
    exact Fin.append_left _ _ j
  have onFlag {Tag' : Type} {Q : RealPacketField Tag' R.extension.signature R.extension.ordinaryCount
      R.extension.flag.ordinaryLimit} (D : PacketRegimeWitness Q.core) : Q.scale (D.point a) = D.flag.scale a := by
    funext j
    rw [RealPacketField.scale, dite_eq_left (D.admissible a)]
    exact (D.flag_scale a j).symm
  have scale := (onFlag (Q := test.field) test.regime).trans (test.scale_eq a)
  rw [RealPacketField.monomial, exponentCoordinates_ofCoordinates, scale, ordinary, ← Real.exp_add]
  exact R.signed (a + test.offset)

#print axioms PreparedRootPromotion.selected_clock
#print axioms PreparedRootPromotion.signed_at_selected

end Hilbert16.CleanRoom.Route
