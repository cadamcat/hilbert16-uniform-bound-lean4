import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # A floor realization after the selection of active records -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.CleanRoom.FloorPromotion
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

/-- Promote a passive copy of the selected numerical value. The
resulting positive width realizes the prescribed floor exactly at
every selected input. No further chart, tolerance or derivative
order enters this construction.
Source: `02-flags.tex:94–105,159–188`, `05-elimination.tex:593–605,
636–649,836–845,985–1016`. -/
theorem exists_realization (B : Segment X I V) (δ : NumericalWidth) :
    ∃ R : FloorPlan I, R.Realizes B δ ∧
      ∀ a, R.value a = δ.value (B.clock (R.extension.subsequence a)) := by
  let G := packetOrdinaryFlag I.field.core I.anchors
  let t := alongFloor δ B.clock B.clock_strict
  obtain ⟨Q⟩ := promote G t (packetOrdinaryFlag_saturated _ _)
  obtain ⟨free,keep⟩ := preserved G t Q
  let R : FloorPlan I := {
    extension := insertion G t Q
    free := free
    preserves := keep
    ordinary := inserted_backgrounds G t Q
    retained := by
      intro i
      change Q.scaleCount + 1 + i.val = ((Q.scaleCount + 1 + I.n) - I.n) + i.val
      omega
    centered := inserted_centered G t Q
    exponent := Q.exponent
    strict := first_positive G t Q
    remainder := some (constant G t Q, Pi.single (remainderSlot G t Q) 1) }
  have expn (a : ℕ) :
      R.logSize a = -Real.log (δ.value (B.clock (R.extension.subsequence a))) :=
    log_expansion G t Q a
  refine ⟨R, R.realizes_of_expansion B δ (Eventually.of_forall expn), ?_⟩
  intro a
  rw [R.value_logSize, expn, neg_neg, Real.exp_log (δ.positive _)]

#print axioms exists_realization

end Hilbert16.CleanRoom.FloorPlan
