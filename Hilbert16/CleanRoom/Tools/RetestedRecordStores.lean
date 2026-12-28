import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompletedRecordSegmentHits
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The retained ordinary records on the completed cut

The stores of the earlier independent ordinary variables are read
through the exact retained reference map, even when that earlier
chart already has its own records. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:636–649,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E J K D : Endpoint source}

/-- The selected retest with no added ordinary inputs retains a
stored reading of every earlier ordinary coordinate. -/
theorem retested_record_stores (B : Segment X I E) (C : Segment X J K) (S : Segment E K D)
    (q : Retention I J) (dimension : I.n = J.n) (stored : B.earlier.StoresOrdinary) (hits : S.Hits)
    (reference : ∀ x ∈ D.field.core.realDomain,
      q.project ((C.extend S.suffix).atStart x) = B.atStart (S.input x)) :
    (C.extend S.suffix).earlier.StoresOrdinary := by
  have surjective : Function.Surjective q.ordinary :=
    ((Fintype.bijective_iff_injective_and_card q.ordinary).mpr
      ⟨q.ordinary.injective,by simpa only [Fintype.card_fin] using dimension⟩).2
  intro j
  obtain ⟨i,rfl⟩ := surjective j
  obtain ⟨slot,read⟩ := stored i
  refine ⟨S.outputSlot slot hits.slots,fun x hx => ?_⟩
  rw [hits.values slot x hx,read (S.input x) (hits.inside hx)]
  change B.atStart (S.input x) (Fin.castAdd I.k i) =
    (C.extend S.suffix).atStart x (Fin.castAdd J.k (q.ordinary i))
  rw [← reference x hx,Retention.project,Fin.append_left]

#print axioms retested_record_stores

end Hilbert16.CleanRoom.Segment
