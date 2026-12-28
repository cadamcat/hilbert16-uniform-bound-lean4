import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFresh
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseModerate
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Transporting the direct transverse derivative -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCalibratedInput

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.OneRateLayers

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (U : ScheduledCalibratedInput D w ν r)

def direction (ξ : Fin (D.n+D.k)) : Space (U.result.n+U.result.k) :=
  Pi.single (selectIndex U.openInput.indexEquiv U.openInput.free ξ) 1

theorem selected_direction (ξ : Fin (D.n+D.k)) :
    select U.openInput.indexEquiv U.openInput.free (U.direction ξ) = Pi.single ξ 1 :=
  select_single U.openInput.indexEquiv.injective U.openInput.free.injective ξ

theorem axis_zero (ξ : Fin (D.n+D.k)) (other : ∀ i : Fin D.n, i.val + 1 = D.n → Fin.castAdd D.k i ≠ ξ) :
    U.direction ξ (Fin.castAdd U.result.k U.openInput.axis) = 0 := by
  let i := U.openInput.indexEquiv.symm U.openInput.axis
  have same : U.openInput.indexEquiv i = U.openInput.axis := Equiv.apply_symm_apply _ _
  have last : i.val + 1 = D.n := by
    have := U.openInput.last
    have eq := U.openInput.index_same i
    rw [same] at eq
    have := U.openInput.size
    omega
  have h := congrFun (U.selected_direction ξ) (Fin.castAdd D.k i)
  rw [select_ordinary, same, Pi.single_eq_of_ne (other i last)] at h
  exact h

/-- A lower bound in the fresh direction transports to the
independent argument at fixed transverse coordinate. The lifted
width is evaluated on the same independent chart.
Source: `05-elimination.tex:333–378`. -/
theorem direct_lower (uncut : D.NoCut) (regular : ScheduledTransverse D w) (form : ScheduledRatio r)
    (independent : ∀ x y, (∀ i : Fin D.n, i.val + 1 < D.n → x i = y i) → r x = r y)
    (ξ : Fin (D.n+D.k)) (other : ∀ i : Fin D.n, i.val + 1 = D.n → Fin.castAdd D.k i ≠ ξ)
    (constant : ∀ᶠ x in D.sourceFilter, fderiv ℝ (D.slots w).value x (Pi.single ξ 1) = 0)
    {c : ℝ} (lower : ∀ᶠ x in D.sourceFilter,
      c * D.field.monomial ν x ≤ |fderiv ℝ (ScheduledRatio.amplitude D ν r) x (Pi.single ξ 1)|) :
    ∀ᶠ x in U.result.sourceFilter,
      c * U.result.field.monomial U.width x ≤
        |fderiv ℝ (ScheduledRatio.amplitude U.result U.width U.ratio) x (U.direction ξ)| := by
  let X := U.openInput
  have inputs := X.maps.tendsto_source X.strict
  filter_upwards [U.direct uncut regular form independent, inputs.eventually constant, inputs.eventually lower,
    X.on_monomials] with x test old bound mono
  have ord (i) : (Pi.single ξ (1 : ℝ) : Space (D.n+D.k)) (Fin.castAdd D.k i) =
      U.direction ξ (Fin.castAdd U.result.k (X.indexEquiv i)) :=
    (congrFun (U.selected_direction ξ) _).symm.trans (select_ordinary _ _ _ i)
  have free (i) : (Pi.single ξ (1 : ℝ) : Space (D.n+D.k)) (Fin.natAdd D.n i) =
      U.direction ξ (Fin.natAdd U.result.n (X.free i)) :=
    (congrFun (U.selected_direction ξ) _).symm.trans (select_free _ _ _ i)
  have read : U.result.field.monomial U.width x = D.field.monomial ν (X.input x) := by
    unfold width
    simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates]
    exact mono (exponentCoordinates D.m ν)
  rw [read, test _ _ (old.trans (U.axis_zero ξ other).symm) (fun i _ => ord i) free]
  exact bound

#print axioms selected_direction
#print axioms axis_zero
#print axioms direct_lower

end Hilbert16.CleanRoom.Route.ScheduledCalibratedInput
