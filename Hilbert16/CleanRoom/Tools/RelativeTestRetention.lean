import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ExpandedRootComposition
import Hilbert16.CleanRoom.Tools.PrimitiveSaturationComposition
import Hilbert16.CleanRoom.Tools.RefinementAnchorProjection
import Hilbert16.CleanRoom.Tools.RootTestRealFormal
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The retention between two tested primitive refinements

Both tests use the chosen original root presentation. The further
primitive's actual clock is the composite of the two flags' clocks,
including the two selected tails. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)
  (pos : P.Positive) (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (retest source S free).isSome)

variable (W : FlagSaturation (packetOrdinaryFlag (field source S free ok).core (anchors source S free ok)))
  (next : Fin S.freeCount ↪o Fin W.freeCount)
  (keep : ∀ i, W.oldNode (S.signature.freeNode i) = W.signature.freeNode (next i))

include eligible keep in
/-- The composite numerical saturation keeps the original free slots. -/
theorem composeOnTested_free : ∀ i, (composeOnTested source S free ok W).oldNode (F.freeNode i) = (composeOnTested source S free ok W).signature.freeNode ((free.comp next) i) :=
  S.composeAlong_preserves_free _ _ _ _ W free next eligible.1 keep

variable (composite : FloorPlan.eligible (composeOnTested source S free ok W) (free.comp next)) (ok' : (retest source (composeOnTested source S free ok W) (free.comp next)).isSome)

abbrev testedCompositeEndpoint := initial source pos (composeOnTested source S free ok W) (free.comp next)
  composite ok'

/-- The actual flags and ordinary limiting inputs give exactly the
relative retention between these two primitive endpoints. -/
def testedRelativeRetention : Retention (initial source pos S free eligible ok) (testedCompositeEndpoint source pos S free ok W next composite ok') where
  node := W.oldNode
  free := next
  ordinary := W.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base j := by
    change W.flag.ordinaryLimit (W.retainedOrdinary j) = S.flag.ordinaryLimit j
    have lim := tendsto_pi_nhds.mp W.flag.ordinary_converges (W.retainedOrdinary j)
    have old := tendsto_pi_nhds.mp ((anchors source S free ok).ordinary_converges.comp W.strictMono.tendsto_atTop) j
    exact tendsto_nhds_unique lim (old.congr (fun a => (W.retained_values a j).symm))
  original _ := rfl
  oldFree _ := rfl
  freeNode := keep
  dependent := W.old_dependent
  coefficients := W.old_coefficient
  unused := W.no_new_old_terms

/-- The second test's actual selected tail, on the clock of the
previously tested primitive. -/
def relativeClock (a : ℕ) := W.subsequence (a + testedTailIndex source (composeOnTested source S free ok W) (free.comp next) ok')

theorem relativeClock_strict : StrictMono (relativeClock source S free ok W next ok') :=
  W.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h _)

theorem testedRelativeRetention_index (a : ℕ) : (testedCompositeEndpoint source pos S free ok W next composite ok').index a = (initial source pos S free eligible ok).index (relativeClock source S free ok W next ok' a) := rfl

/-- All independent inputs agree at the exact projected earlier anchor.
Each retained ordinary coordinate and independent free logarithm is
read by the actual earlier selected regime. -/
theorem testedRelativeRetention_anchor (a : ℕ) :
    (testedRelativeRetention source pos S free eligible ok W next keep composite ok').project ((testedCompositeEndpoint source pos S free ok W next composite ok').anchors.point a) = (initial source pos S free eligible ok).anchors.point (relativeClock source S free ok W next ok' a) := by
  let t := a + testedTailIndex source (composeOnTested source S free ok W) (free.comp next) ok'
  have anchor : (testedCompositeEndpoint source pos S free ok W next composite ok').anchors.point a = point W t :=
    (tested source (composeOnTested source S free ok W) (free.comp next) ok').2.2.2.2.2.2.2.choose_spec.choose_spec.1 a
  rw [anchor]
  exact project_reference (P := field source S free ok) (A := anchors source S free ok) W next keep t

#print axioms testedRelativeRetention
#print axioms relativeClock_strict
#print axioms testedRelativeRetention_index
#print axioms testedRelativeRetention_anchor

end Hilbert16.CleanRoom.Refinement
