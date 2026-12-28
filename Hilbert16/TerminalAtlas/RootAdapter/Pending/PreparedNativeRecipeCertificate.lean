import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
/-! # The prepared tests of the selected root recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.RawPackets
open Joint JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

theorem Joint.PreparedEligible.recorded {flag : Tag = FlagLift F} {e : Joint.Presented Tag C}
    (ready : Joint.PreparedEligible (P := P) (A := A) flag e) :
    Joint.RecordedEligible (P := P) (A := A) flag e := by
  intro S free positive eligible
  obtain ⟨test⟩ := ready S free positive eligible
  exact ⟨⟨test.tested, test.recorded⟩⟩

namespace RootCertificate.Recipe

/-- The selected recipe supplies both singleton records from the same
refined test on every eligible saturation. -/
def PreparedEligible (recipe : Recipe P A) : Prop :=
  Joint.PreparedEligible (P := P) (A := A) recipe.frame.1 recipe.expression

theorem preparedEligible_recorded (recipe : Recipe P A) (ready : recipe.PreparedEligible) :
    recipe.RecordedEligible := Joint.PreparedEligible.recorded ready

/-- Installing the uniform datum keeps all prepared tests of the
explicit recipe, including their refined anchor sequences. -/
theorem preparedEligible_prepare (recipe : Recipe P A) (law : UniformDatumLaw P.core)
    (ready : recipe.PreparedEligible) : (recipe.prepare law).PreparedEligible := by
  intro S free positive eligible
  obtain ⟨test⟩ := ready S free positive eligible
  exact ⟨⟨test.tested, test.regime, test.rebuilt, test.offset, test.point_eq, test.scale_eq, test.hit,
    test.recorded, test.prepared⟩⟩

end RootCertificate.Recipe

namespace Refinement

variable {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}

/-- The carried native square sum is stored together with its prepared
test on each eligible saturation. Its acceptance uses the same tested
packet as the prepared record.
Source: `04-calculus.tex:223–241,245–354,1107–1144`. -/
def nativePreparedRecipe (f : Fin s → RootExpression C) (γ : Fin s → Option (Space m))
    (w : Joint.Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : Joint.RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : Set.EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (identity : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, A.point q = C.reference (index q))
    (replay : ∀ address : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf (RootExpression.assemble f γ) P.core w address).occurrence) :
    {recipe : RootCertificate.Recipe P A // ScheduledRetests P A recipe.expression} := by
  have joint : ListedJoint := fun _ record => record.jointLaw
  have ready : ScheduledRetests P A ⟨RootExpression.assemble f γ, w⟩ :=
    scheduledRetests_nativePolynomial (RootExpression.squares s) (fun i => (f i).shift (γ i))
      w old identity frame index strict points joint replay
  let recipe : RootCertificate.Recipe P A :=
    { chart := C
      clock := index
      identity := identity
      clock_strict := strict
      reference := points
      frame := frame
      count := s
      terms := f
      shifts := γ
      occurrences := w
      accepts := Joint.accepts_of_recordedEligible old value ready.prepared.recorded }
  exact ⟨recipe, ready⟩

#print axioms Joint.PreparedEligible.recorded
#print axioms RootCertificate.Recipe.preparedEligible_prepare
#print axioms nativePreparedRecipe

end Refinement

end Hilbert16.CleanRoom
