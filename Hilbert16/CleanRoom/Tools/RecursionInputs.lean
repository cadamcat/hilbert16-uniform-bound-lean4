import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # The initial chart and both quantifiers of the identity exit

The existence of a realization uses the primitive construction
at the prescribed extension. Its universal part has to recover
the initial power room at every matched realization.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:593–605,
636–673,687–705,1038–1068`, `11-counting.tex:881–925`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  (source : RootCertificate P A)

/-- Retest the selected earlier operations in their original order.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,385–400`. -/
def Retests : Prop :=
  ∀ (E J : Endpoint source) (p : Retention E.first J) (s : ℕ → ℕ),
    RetestFiniteRecipeDetermined E J p s

/-- Realize a floor on the unmodified active block.
Source: `05-elimination.tex:593–605,636–649,687–705`. -/
def InsertFloor : Prop :=
  Retests source →
    ∀ (X : Endpoint source) (δ : NumericalWidth),
      ∃ R : FloorPlan X, R.Realizes (Segment.identity X) δ ∧ R.Permitted (Segment.identity X) []

/-- A matched realization supplies the power room on this chart,
with all old free coordinates fixed.
Source: `05-elimination.tex:84–98,495–506,636–649,687–705`. -/
def InitialRoom : Prop :=
  Retests source → ∀ (X : Endpoint source) (δ : NumericalWidth) (R : FloorPlan X),
    R.Realizes (Segment.identity X) δ → R.Permitted (Segment.identity X) [] → R.initialRoom

theorem immediate (calculus : Packages.FormulaPacketClosure source)
    (retest : Retests source)
    (insert : InsertFloor source) (room : InitialRoom source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero, FloorNegligible δ (X.leadingSize i nz)) :
    CoarseOutput X i δ :=
  coarse_identity_of_room calculus small (insert retest X δ) (room retest X δ)

#print axioms immediate

end Hilbert16.CleanRoom.InductionCases
