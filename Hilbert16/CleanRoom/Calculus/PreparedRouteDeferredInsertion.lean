import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteDeferredFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.InsertedRows
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The prescribed flag of an eventual numerical floor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.FloorPromotion
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}
  {X : PreparedEndpoint later source}

/-- Numerical floor along the exact reference selection of an already
chosen active chart. The scale insertion takes place on that chart's
flag, with a centered ordinary entry for the bounded log remainder.
Source: `05-elimination.tex:593–605,636–653,836–845,1009–1015`. -/
structure PreparedFloorFlag (B : PreparedDeferredStart X) (δ : NumericalWidth) where
  extension : FlagSaturation (packetOrdinaryFlag (B.chart.slots 0).core B.chart.anchors)
  free : Fin B.chart.k ↪o Fin extension.freeCount
  eligible : FloorPlan.eligible extension free
  exponent : Space extension.scaleCount
  strict : 0 < exponentOfCoordinates extension.scaleCount exponent
  constant : ℝ
  remainder : Space extension.ordinaryCount
  exact_width : ∀ a,
    Real.exp (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
        (constant + ∑ j, remainder j * extension.flag.ordinary a j)) =
      δ.value (B.clock (extension.subsequence a))

/-- Realizing the floor on the selected active reference only uses
its anchors and the numerical floor. Field tolerance, differentiability,
and record accuracy enter after this flag choice. Source:
`02-flags.tex:94–105,159–188`; `05-elimination.tex:593–605,636–653`. -/
theorem prepared_floor_flag_exists (B : PreparedDeferredStart X) (δ : NumericalWidth) :
    Nonempty (PreparedFloorFlag B δ) := by
  let G := packetOrdinaryFlag (B.chart.slots 0).core B.chart.anchors
  let t := alongFloor δ B.clock B.strict
  obtain ⟨Q⟩ := promote G t B.chart.anchors.flag_saturated
  obtain ⟨free, keep⟩ := preserved G t Q
  let S := insertion G t Q
  have suffix (j : Fin B.chart.n) : (S.retainedOrdinary j).val = (S.ordinaryCount - B.chart.n) + j.val := by
    change (Q.scaleCount + 1) + j.val = ((Q.scaleCount + 1) + B.chart.n - B.chart.n) + j.val
    omega
  have eligible : FloorPlan.eligible S free :=
    ⟨keep, inserted_backgrounds G t Q, suffix, inserted_centered G t Q, (inserted_rows G t Q).forget⟩
  refine ⟨⟨S, free, eligible, Q.exponent, first_positive G t Q, constant G t Q, Pi.single (remainderSlot G t Q) 1, ?_⟩⟩
  intro a
  have log := log_expansion G t Q a
  have identity :
      -(∑ j, Q.exponent j * Q.flag.sequence.scale a j) -
          (constant G t Q + ∑ j, (Pi.single (remainderSlot G t Q) 1 : Space S.ordinaryCount) j *
            S.flag.ordinary a j) = Real.log (δ.value (B.clock (S.subsequence a))) := by
    change -(∑ j, Q.exponent j * Q.flag.sequence.scale a j) -
          (constant G t Q + ∑ j, (Pi.single (remainderSlot G t Q) 1 : Space S.ordinaryCount) j *
            ord G t Q a j) = Real.log (t.value (Q.subsequence a))
    calc
      _ = -(constant G t Q + (∑ j, (Pi.single (remainderSlot G t Q) 1 : Space S.ordinaryCount) j *
          ord G t Q a j) + ∑ j, Q.exponent j * Q.flag.sequence.scale a j) := by ring
      _ = _ := (congrArg (fun x : ℝ => -x) log).trans (neg_neg _)
  rw [← Real.exp_log (δ.positive (B.clock (S.subsequence a)))]
  exact congrArg Real.exp identity

#print axioms prepared_floor_flag_exists

end Hilbert16.CleanRoom.Route
