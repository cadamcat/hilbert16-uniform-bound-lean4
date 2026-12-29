import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.FreeInputs
/-! # Realization on the common active sequence

Select the active hit before performing the saturation. The
extension of the unselected chart uses the composite clock.
Its added backgrounds and numerical width are unchanged.
Source: `02-flags.tex:94–130,159–188`, `05-elimination.tex:43–48,
593–605,636–649,836–845,1009–1015`. -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Hilbert16.CleanRoom.FloorPromotion
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I V : Endpoint source}

def overOriginal {G : OrdinaryFlag F n} {u : ℕ → ℕ} {hu : StrictMono u}
    (S : FlagSaturation (restrictFlag G u hu)) : FlagSaturation G where
  scaleCount := S.scaleCount
  freeCount := S.freeCount
  ordinaryCount := S.ordinaryCount
  signature := S.signature
  flag := S.flag
  subsequence := u ∘ S.subsequence
  strictMono := hu.comp S.strictMono
  oldNode := S.oldNode
  old_scale := S.old_scale
  old_dependent := S.old_dependent
  old_background := S.old_background
  old_coefficient := S.old_coefficient
  no_new_old_terms := S.no_new_old_terms
  saturated := S.saturated
  retainedOrdinary := S.retainedOrdinary
  retained_values := S.retained_values

end Hilbert16.CleanRoom.FloorPlan
