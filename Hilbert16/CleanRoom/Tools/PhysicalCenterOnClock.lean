import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.PhysicalPromotionCenter
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenter
import Hilbert16.CleanRoom.Tools.ProjectSelection
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedFieldsComposition
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The physical center on a prescribed lower clock

Once the reference records have been chosen, the physical chart
and its zero section are obtained on a further selection of that
very sequence. Source: `05-elimination.tex:636–649,836–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected physical ambient chart can be realized after any
prescribed cofinal selection of the projected reference sequence. -/
theorem physical_center_on_clock (u : ℕ → ℕ) (hu : StrictMono u) :
    ∃ (H : Q.PhysicalCenter) (v : ℕ → ℕ), StrictMono v ∧ H.selection = u ∘ v := by
  have h := (Q.center.1.select u hu).physical_selected_section (by have := Q.large; omega : 0 < Q.r)
  apply Reached.elim h
  intro U hU
  apply Reached.elim hU
  intro K hK
  obtain ⟨C,t,a,dim,sect,plain,hits,structural,strict,time,fields,width⟩ := hK
  have pos : sect.transverseIndex = Fin.castAdd U.k (Fin.cast dim.symm (Fin.last a)) := by
    apply Fin.ext
    change K.n = a
    have e := sect.1
    omega
  have select : Q.Z.SelectedFields (Q.Z.select u hu) u :=
    Endpoint.selectedFields_select Q.Z u hu
  refine ⟨⟨U,K,C,sect,plain,hits,structural,u ∘ t,hu.comp strict,?_,select.trans fields,?_⟩,t,strict,rfl⟩
  · exact time
  · intro q
    rw [pos,width]
    rfl

#print axioms physical_center_on_clock

end Hilbert16.CleanRoom.InductionCases.PromotionCall
