import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.ExpandedRootComposition
import Hilbert16.CleanRoom.Tools.RelativeTestRetention
import Hilbert16.CleanRoom.Tools.RootTestRealFormal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The common root occurrence receipt of actual primitive tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)
  (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (retest source S free).isSome)

/-- The selected occurrence tree of the actual tested primitive comes
from the chosen root occurrence tree, with the very same erasure.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:1038–1051`. -/
theorem testedRetention_pair : (testedRetention source pos record S free eligible ok).rootPair
    ((retest source S free).get ok).2.1 := by
  have built := (rebuilt source S free ok).choose_spec.choose_spec
  have expr := built.2.2.2.2.2.2
  exact ⟨rfl,rfl,expr.choose_spec.2⟩

#print axioms testedRetention_pair

end Hilbert16.CleanRoom.Refinement

namespace Hilbert16.CleanRoom.Retention

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D J : Endpoint source} (p : Retention D J)

/-- Both occurrence tests use the same actual root expression and
commuting retained independent coordinates. This is the data on
which a relative occurrence comparison must be built. -/
def CommonRootOccurrenceTests : Prop :=
  ∃ (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
    (r : Retention (FloorPlan.atRoot source pos record) D) (s : Retention (FloorPlan.atRoot source pos record) J),
    (∀ i, p.node (r.node i) = s.node i) ∧
    (∀ j, p.free (r.free j) = s.free j) ∧
    (∀ i, p.ordinary (r.ordinary i) = s.ordinary i) ∧
    ∃ eraseD eraseJ, r.rootPair eraseD ∧ s.rootPair eraseJ

end Hilbert16.CleanRoom.Retention

namespace Hilbert16.CleanRoom.Refinement

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)
  (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (retest source S free).isSome)
  (W : FlagSaturation (packetOrdinaryFlag (field source S free ok).core (anchors source S free ok)))
  (next : Fin S.freeCount ↪o Fin W.freeCount)
  (keep : ∀ i, W.oldNode (S.signature.freeNode i) = W.signature.freeNode (next i))
  (composite : FloorPlan.eligible (composeOnTested source S free ok W) (free.comp next))
  (ok' : (retest source (composeOnTested source S free ok W) (free.comp next)).isSome)

include record in
/-- The actual selected occurrences of the two rebuilt primitive
expressions both come from the single root presentation. -/
theorem testedRelativeRetention_commonRootTests :
    (testedRelativeRetention source pos S free eligible ok W next keep composite ok').CommonRootOccurrenceTests := by
  let C := composeOnTested source S free ok W
  refine ⟨pos,record,testedRetention source pos record S free eligible ok,
    testedRetention source pos record C (free.comp next) composite ok',
    (fun _ => rfl),(fun _ => rfl),(fun _ => rfl),
    ((retest source S free).get ok).2.1,((retest source C (free.comp next)).get ok').2.1,?_,?_⟩
  · exact testedRetention_pair source pos record S free eligible ok
  · exact testedRetention_pair source pos record C (free.comp next) composite ok'

#print axioms testedRelativeRetention_commonRootTests

end Hilbert16.CleanRoom.Refinement
