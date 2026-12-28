import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedDimensionExit
import Hilbert16.CleanRoom.Tools.BoundedExit
import Hilbert16.CleanRoom.Tools.BoundedLeadingAssembly
import Hilbert16.CleanRoom.Tools.BoundedRecordReadings
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.MatchedStructuralDimensions
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The calibrated bounded prefix allowing a smaller ordinary dimension -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

/-- Every completed calibrated square counts all its additional
independent free coordinates among its records. It therefore
can decrease the ordinary dimension. -/
structure BoundedPlacedPrefix (X : Endpoint source) (i : Fin (X.d+1)) (p : ℕ) (mode : Mode) where
  I : Endpoint source
  E : Endpoint source
  segment : Segment X I E
  recordCount : ℕ
  layout : Layout segment 0 recordCount
  regular : layout.Regular
  originalOrder : leadingOrder X i p
  originalNonunit : ¬ X.UnitAt i
  originalAsk : asks X i mode
  active : 0 < segment.shape.length
  recordReadings : segment.AddedReadings
  literal : segment.retention.LiteralStart segment.clock
  reading : BoundedTaylorReading E (segment.outputSlot i regular.1.slots) p
  visibleControl : (∃ δ, mode = .visible δ) →
    ∀ order : ℕ, ∃ D : PrefixData I, layout.Controlled D
      (fun a => min 1 |X.samples i (segment.clock a)|) order none
  coarseLeading : ∀ δ, mode = .coarse δ →
    Visible (alongFloor δ segment.index regular.1.strict)
      (E.leadingSize (segment.outputSlot i regular.1.slots) reading.nonzero)

def BoundedPlacedPrefix.of_same_dimension {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
    (B : BoundedPrefix X i p mode) : BoundedPlacedPrefix X i p mode :=
  ⟨B.I,B.E,B.segment,B.recordCount,B.layout,B.regular,B.originalOrder,B.originalNonunit,
    B.originalAsk,B.active,B.recordReadings,B.literal,B.reading,B.visibleControl,B.coarseLeading⟩

theorem BoundedPlacedPrefix.dimension_le {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
    (B : BoundedPlacedPrefix X i p mode) : B.E.n≤X.n := B.layout.ordinary_dimension_le.1

def BoundedPlacedComposition (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) i p mode (B : BoundedPlacedPrefix X i p mode),
    answer B.E (B.segment.outputSlot i B.regular.1.slots)
      (mode.onClock B.segment.index B.regular.1.strict) → answer X i mode

def BoundedPlacedProduction (origin : RootCertificate P A) : Prop :=
  available origin → ∀ (X : Endpoint origin.prepared) i p mode, 1<p → active X i mode p →
    (∀ δ, mode=.coarse δ → ∀ nz, Visible δ (X.leadingSize i nz)) →
    ∀ Z j l s w θ, centerCall X i p mode Z j l s w θ → Visible θ (Z.samples j) →
      boundedRatio Z j l w → Nonempty (BoundedPlacedPrefix X i p mode)

/-- The calibrated decision is valid for both possible dimension
outcomes of the actual square, with the appropriate induction
hypothesis already supplied by the two nested inductions. -/
theorem BoundedPlacedPrefix.finish {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}
    (B : BoundedPlacedPrefix X i p mode) (calculus : Packages.FormulaPacketClosure source)
    (high : 1<p) (low : lower source X.n) (smaller : ∀ q<p, atOrder source X.n q)
    (compose : BoundedPlacedComposition source) : answer X i mode :=
  bounded_taylor_dimension_exit B.segment B.layout B.regular B.reading B.visibleControl B.coarseLeading
    calculus high B.originalAsk low smaller (compose X i p mode B)

/-- A placement with the general ordinary dimension and its actual
composed answer suffices for the bounded branch with both induction
parameters. -/
theorem bounded_of_general_placement (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (placement : BoundedPlacedProduction origin)
    (compose : BoundedPlacedComposition origin.prepared) :
    available origin → ∀ (X : Endpoint origin.prepared) i p mode, 1<p →
      active X i mode p → ∀ Z j l s w θ, centerCall X i p mode Z j l s w θ →
      Visible θ (Z.samples j) → boundedRatio Z j l w →
      lower origin.prepared X.n → (∀ q<p, atOrder origin.prepared X.n q) → answer X i mode := by
  intro given X i p mode high act Z j l s w θ call visible ratio low smaller
  classical
  by_cases leading : ∀ δ, mode=.coarse δ → ∀ nz, Visible δ (X.leadingSize i nz)
  · obtain ⟨B⟩ := placement given X i p mode high act leading Z j l s w θ call visible ratio
    exact B.finish given.1 high low smaller compose
  · push_neg at leading
    obtain ⟨δ,eq,nz,no⟩ := leading
    subst mode
    rcases leading_visible_or_coarse given.1 given.2.1 insert room X i δ with visibleLead | coarse
    · exact (no (visibleLead nz)).elim
    · exact coarse

#print axioms BoundedPlacedPrefix.finish
#print axioms bounded_of_general_placement

end Hilbert16.CleanRoom.InductionCases
