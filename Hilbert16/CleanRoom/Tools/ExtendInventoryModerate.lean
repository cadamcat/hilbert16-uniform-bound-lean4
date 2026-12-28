import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.ReplayedPrefixCharges
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The inventory of an extension, moderate at its hits

The factors of a segment extended by the suffix of a response are those of the
segment and those of the response. The retained scales of the start of the
segment at the hits of the extension are the scales of the start of the
response there. So the factors of the extension are moderate at its hits in any
scale in which both parts are.
Source: `05-elimination.tex:69–83,118–131,233–281,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- The factors of an extension are moderate at its hits in any scale in which
the factors of the segment, read at those hits, and those of the response, at
its own hits, are. -/
theorem extend_inventory_moderate {X E J I' D : Endpoint source} (V : Segment X J I')
    (S : Segment E I' D) {θ : ℕ → ℝ}
    (old : ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a))) θ)
    (lower : ∀ γ ∈ Factors.inventory I'.F I'.instructions S.changes,
      Factors.moderate γ (fun a => I'.field.scale (S.atStart (D.anchors.point a))) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions (V.extend S.suffix).changes,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a))) θ := by
  obtain ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩ := J
  obtain ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩ := I'
  have frame := V.earlier.frame
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MJ,KJ,FJ⟩ at frame
  cases frame
  let C := V.extend S.suffix
  have castEq : Change.cast V.sameFlag.symm V.sameFree.symm = id := funext fun _ => rfl
  have changes := V.extend_changes S.suffix
  rw [castEq,List.map_id] at changes
  intro γ member
  rw [changes,Factors.inventory_append,V.expands] at member
  rcases List.mem_append.mp member with mem | mem
  · exact old γ mem
  · have same := C.scale_at_suffix S.earlier V.sameFlag
    have eq : (fun a => HJ.endpoint.field.scale (S.atStart (D.anchors.point a))) =
        (fun a => HI.endpoint.field.scale (C.atStart (D.anchors.point a))) := by
      funext a j
      exact congrFun (congrFun same a) j
    have paid := lower γ mem
    change Factors.moderate γ (fun a => HJ.endpoint.field.scale (S.atStart (D.anchors.point a))) θ at paid
    rw [eq] at paid
    exact paid

end Segment

#print axioms Segment.extend_inventory_moderate

end Hilbert16.CleanRoom
