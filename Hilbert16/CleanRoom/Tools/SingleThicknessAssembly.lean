import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The single thickness and its accuracy family

The regular ordinary coordinate is completed before realization of
the floor. Its only pending geometric change is the thickness, with
no active center or new reference records.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The completed chart uses the actual normalized scalar as its last
ordinary coordinate, with negligible values at the selected exact hits. -/
def SingleThicknessBlock {X W : Endpoint source} (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X X W) (L : Layout B 0 0) : Prop :=
  B.Plain ∧ Instruction.adjust ∉ B.changes.flatMap Change.instructions ∧
  ∃ (reg : L.Regular) (l : ℕ) (dim : W.n = l+1)
    (nz : ¬ (X.slots i).core.tree.array.IsZero),
    W.b = 0 ∧
    (∀ x ∈ W.field.core.realDomain,
      X.history.value (X.division i nz) (B.input x) =
        x (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) ∧
    FloorNegligible (alongFloor δ B.index reg.1.strict)
      (fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l))))

/-- Build the ordinary coordinate and keep its active hit sequence
before any floor is inserted. -/
def PrepareSingleThickness (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i δ,
    active X i (.coarse δ) 1 → Reached origin.prepared fun W =>
      ∃ (B : Segment X X W) (L : Layout B 0 0), SingleThicknessBlock i δ B L

/-- Realize the numerical floor on a sequence matching the completed
ordinary block. The primitive insertion is the supplied floor insertion. -/
def MatchSingleThickness (origin : RootCertificate P A) : Prop :=
  Retests origin.prepared → InsertFloor origin.prepared →
  ∀ (X W : Endpoint origin.prepared) (i : Fin (X.d+1)) δ
    (B : Segment X X W) (L : Layout B 0 0), SingleThicknessBlock i δ B L →
    ∃ R : FloorPlan X, R.Realizes B δ ∧ R.Permitted B []

/-- Retest each matched realization, retaining its initial power room.
For fixed field tolerance and derivative order, choose the thickness
power and all prefix bounds before accuracy. The width is the current
retained floor on the chart before the thickness, and the new
ordinary parameter tends to zero at its hits. -/
def SingleThicknessMembers (origin : RootCertificate P A) : Prop :=
  available origin → InitialRoom origin.prepared →
  ∀ (X W : Endpoint origin.prepared) (i : Fin (X.d+1)) δ
    (B : Segment X X W) (L : Layout B 0 0), SingleThicknessBlock i δ B L →
    ∀ R : FloorPlan X, R.Realizes B δ → R.Permitted B [] → R.OnChart fun J p s w =>
      ∀ M order : ℕ, ∃ D : PrefixData J, ∀ accuracy : ℕ,
        Reached origin.prepared fun E => ∃ (C : Segment X J E) (e : ℕ) (N : Layout C e 0),
          MeasuredMember i B [.thickness] L.records p s w M (max order 2) accuracy D C N ∧
          PendingFloor C w B.changes.length ∧ C.retention.LiteralStart C.clock

theorem simple_thickness_of_members (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (prepare : PrepareSingleThickness origin) (matched : MatchSingleThickness origin)
    (members : SingleThicknessMembers origin) : SimpleThickness origin := by
  intro given X i δ act
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,B,L,block⟩ := prepare given X i δ act
  let W := H.endpoint
  obtain ⟨regular,_,_,_,_,_,_⟩ := block.2.2
  have consumes : L.consumes := ⟨⟨Fin.elim0, fun j => Fin.elim0 j⟩, fun j => Fin.elim0 j⟩
  have refs : References B L.records := by
    intro j
    have original : j ∈ range B.retention.position := by
      rw [block.1.1]
      exact ⟨j,Retention.identity_position X j⟩
    constructor
    · rintro ⟨v,_⟩
      exact Fin.elim0 v
    · exact fun h => (h original).elim
  have aligned : B.ReferenceAligned := by
    apply Eventually.of_forall
    intro a
    have hit := regular.1.exact_hit a
    rw [block.1.input,block.1.index] at hit
    exact hit
  apply X.reached
  apply W.reached
  refine ⟨B,0,L.records,[.thickness],[],⟨0,L,regular,consumes,Or.inr rfl⟩,refs,aligned,
    Or.inl ⟨rfl,heq_of_eq block.1.1,block.1.2⟩,matched given.2.1 insert X W i δ B L block,?_⟩
  intro R realized allowed
  obtain ⟨U,d,Y',A',H',p,s,hs,node,free,ordinary,points,scales,added,initial,reg,width,family⟩ :=
    members given room X W i δ B L block R realized allowed
  refine ⟨U,d,Y',A',H',p,s,hs,node,free,ordinary,points,scales,added,initial,reg,width,?_⟩
  intro w same new moderate M order
  obtain ⟨D,each⟩ := family w same new moderate M order
  exact ⟨D,.nil,each⟩

#print axioms simple_thickness_of_members

end Hilbert16.CleanRoom.InductionCases
