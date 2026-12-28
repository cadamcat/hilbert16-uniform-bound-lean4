import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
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
import Hilbert16.CleanRoom.Tools.PhysicalSelectedCenter
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The negligible center at its prescribed physical inputs

The original center calculation can be selected at its physical
transverse values. The zero section has exactly the selected lower
fields, and the ambient chart hits the original physical points.
Source: `05-elimination.tex:233–245,383–401,836–845`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  (Q : PromotionCall origin)

/-- The selected physical chart of the promotion call. -/
abbrev PhysicalCenter := ProjectedPhysicalCenter Q.X Q.Z Q.clock Q.w

/-- The physical reference and lower field of the chosen center are
simultaneously realized by the same selected chart. -/
theorem physical_center : Nonempty Q.PhysicalCenter := by
  have h := Q.center.1.physical_selected_section (by have := Q.large; omega : 0 < Q.r)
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
  exact ⟨⟨U,K,C,sect,plain,hits,structural,t,strict,time,fields,fun q => by rw [pos]; exact width q⟩⟩

#print axioms physical_center

end Hilbert16.CleanRoom.InductionCases.PromotionCall
