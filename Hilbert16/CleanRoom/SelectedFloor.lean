import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.InsertedRows
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PromotedFloor
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
/-! # Realization on the common active sequence

Select the active hit before performing the saturation. The
extension of the unselected chart uses the composite clock.
Its added backgrounds and numerical width are unchanged.
Source: `02-flags.tex:94–130,159–188`, `05-elimination.tex:43–48,
593–605,636–649,836–845,1009–1015`. -/

set_option autoImplicit false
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

theorem selected_realization (B : Segment X I V) (δ : NumericalWidth)
    (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ (R : FloorPlan I) (v : ℕ → ℕ), StrictMono v ∧
      R.extension.subsequence = u ∘ v ∧ R.Realizes B δ ∧
      (∀ a, R.value a = δ.value (B.clock (R.extension.subsequence a))) ∧
      Rows R.extension (fun _ _ => True) := by
  let G := restrictFlag (packetOrdinaryFlag I.field.core I.anchors) u hu
  let t := alongFloor δ (B.clock ∘ u) (B.clock_strict.comp hu)
  obtain ⟨Q⟩ := promote G t (I.anchors.flag_saturated.reindex u hu)
  obtain ⟨free,keep⟩ := preserved G t Q
  let R : FloorPlan I := {
    extension := overOriginal (insertion G t Q)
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
  refine ⟨R, Q.subsequence, Q.strictMono, rfl,
    R.realizes_of_expansion B δ (Eventually.of_forall expn), ?_, (inserted_rows G t Q).forget⟩
  intro a
  rw [R.value_logSize, expn, neg_neg, Real.exp_log (δ.positive _)]

/-- Use a subsequence of the already chosen active hits, and
read the expansion at precisely those reference records. -/
theorem at_completed (B : Segment X I V) (δ : NumericalWidth)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∃ (R : FloorPlan I) (v : ℕ → ℕ), StrictMono v ∧
      (∀ a, R.extension.subsequence a = I.indexAt V B.earlier (s (v a))) ∧
      (∀ a, I.index (R.extension.subsequence a) = V.index (s (v a))) ∧
      R.Realizes B δ ∧ (∀ a, R.value a = δ.value (B.clock (R.extension.subsequence a))) ∧
      Rows R.extension (fun _ _ => True) := by
  obtain ⟨R,v,hv,eq,rest⟩ := selected_realization B δ (I.indexAt V B.earlier ∘ s)
    ((Endpoint.indexAt_strictMono B.earlier).comp hs)
  refine ⟨R,v,hv,congrFun eq,fun a => ?_,rest⟩
  rw [eq]
  exact congrFun B.earlier.index_eq.symm (s (v a))

#print axioms selected_realization
#print axioms at_completed

end Hilbert16.CleanRoom.FloorPlan
