import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
import Hilbert16.CleanRoom.Tools.ThicknessSelectedExit
/-! # The initial references at completed thickness hits

A width realization uses the original references at the exact
completed inputs of its active block. In the simple ordinary case
these are already equal on the whole selected sequence. In the
higher-order case the ambient commitment must carry the same
reference alignment for its actual retained center choices.
Source: `05-elimination.tex:636–649,838–845,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The simple thickness's original start already agrees exactly
with the active completed hits. -/
theorem SingleThicknessBlock.anchorsKept {X W : Endpoint source} {i : Fin (X.d+1)}
    {δ : NumericalWidth} {B : Segment X X W} {L : Layout B 0 0}
    (block : SingleThicknessBlock i δ B L) : X.AnchorsKept W B.earlier := by
  obtain ⟨reg,_,_,_,_,_,_⟩ := block.2.2
  apply Eventually.of_forall
  intro a
  have hit := reg.1.exact_hit a
  rw [block.1.input,block.1.index] at hit
  exact hit

/-- The non-immediate ambient commitment on the actual aligned
starting reference, with the same active choices and common clock. -/
def CommitThicknessAligned (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i r δ, 1 < r →
    active X i (.coarse δ) r → ∀ Z j l s w θ,
    centerCall X i r (.coarse δ) Z j l s w θ → FloorNegligible θ (Z.samples j) →
    CoarseOutput Z j θ → inherited (.coarse δ) s θ → FloorNegligible θ w →
    (∀ nz : ¬ (X.slots i).core.tree.array.IsZero, Visible θ (X.leadingSize i nz ∘ s)) →
    Reached origin.prepared fun I => Reached origin.prepared fun V =>
      ∃ (B : Segment X I V) (count : ℕ) (refs : Fin count ↪ Fin (I.n+I.k))
        (plan : List (PendingStep I.m I.k)) (head : ActiveCenter origin.prepared)
        (rest : List (ActiveCenter origin.prepared)),
        ThicknessCommitment i j l θ B refs plan head rest ∧ I.AnchorsKept V B.earlier ∧ B.retention.LiteralStart B.clock

/-- The aligned commitment supplies the earlier active-family
interface as well. -/
theorem CommitThicknessAligned.commit {origin : RootCertificate P A}
    (h : CommitThicknessAligned origin) : CommitThicknessVisibleLeading origin := by
  intro given X i r δ high active Z j l s w θ call small output inheritedFloor wt visible
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,Tag',M',K',N',d',G',c',Y',A',H',B,count,refs,plan,head,rest,ready,aligned,literal⟩ :=
    h given X i r δ high active Z j l s w θ call small output inheritedFloor wt visible
  apply H.endpoint.reached
  apply H'.endpoint.reached
  exact ⟨B,count,refs,plan,head,rest,ready,aligned,literal⟩

#print axioms SingleThicknessBlock.anchorsKept
#print axioms CommitThicknessAligned.commit

end Hilbert16.CleanRoom.InductionCases
