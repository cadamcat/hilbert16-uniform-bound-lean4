import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The calibrated ratio after exposing the independent argument -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.Retest Hilbert16.FlagSequences

/-- The factor on either type of graph remains of the same form
when its ordinary variables are relabeled.
Source: `05-elimination.tex:233–245,345–378`. -/
theorem ScheduledRatio.relabel {a b : ℕ} (e : Fin a ≃ Fin b) {r : Space a → ℝ}
    (form : ScheduledRatio r) : ScheduledRatio (fun x : Space b => r (x ∘ e)) := by
  cases form with
  | thickness c j => exact .thickness c (e j)
  | promotion sign c v =>
    have eq (x : Space b) : ∑ j, v j * (x ∘ e) j = ∑ j, (v ∘ e.symm) j * x j := by
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
        e.sum_comp (fun j => (v ∘ e.symm) j * x j)
    simp only [eq]
    exact .promotion sign c (v ∘ e.symm)

namespace ScheduledTransverseInput

variable {w : Fin (E.d+1)} (X : ScheduledTransverseInput E D w 0)

def indexEquiv : Fin E.n ≃ Fin D.n := finCongr ((Nat.zero_add _).symm.trans X.size.symm)

theorem index_same (i : Fin E.n) : (X.indexEquiv i).val = i.val := rfl

/-- The ratio has no dependence on the discarded transverse
coordinate. Thus its value after the change agrees with its
value at the original physical arguments on the selected clock.
Source: `05-elimination.tex:233–245,345–378,387–400`. -/
theorem calibrated {r : Space E.n → ℝ}
    (independent : ∀ x y, (∀ i : Fin E.n, i.val + 1 < E.n → x i = y i) → r x = r y)
    {ν : FlagExponent E.m}
    (old : ∀ a, scheduledSamples E w a = r (packetOrdinaryInput (E.anchors.point a)) *
      E.field.monomial ν (E.anchors.point a))
    (hits : ∀ a, X.input (D.anchors.point a) = E.anchors.point (X.clock a))
    (slot : ∀ a, scheduledSamples D (X.slot w) a = scheduledSamples E w (X.clock a))
    (scales : ∀ a i, D.field.scale (D.anchors.point a) (X.node i) =
      E.field.scale (E.anchors.point (X.clock a)) i) (a : ℕ) :
    scheduledSamples D (X.slot w) a =
      r (packetOrdinaryInput (D.anchors.point a) ∘ X.indexEquiv) *
        D.field.monomial (raiseExponent X.node ν) (D.anchors.point a) := by
  rw [slot, old]
  apply congrArg₂ (· * ·)
  · apply independent
    intro i hi
    rw [← hits]
    exact X.ordinary _ (D.anchors.admissible a) i (X.indexEquiv i) hi
      ((X.index_same i).trans (Nat.zero_add _).symm)
  · simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
      extendScaleCoefficient_sum, scales]

#print axioms index_same
#print axioms calibrated

end ScheduledTransverseInput

#print axioms ScheduledRatio.relabel

end Hilbert16.CleanRoom.Route
