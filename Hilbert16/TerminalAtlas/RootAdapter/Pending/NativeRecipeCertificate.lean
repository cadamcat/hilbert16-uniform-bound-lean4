import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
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
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipePolynomial
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
/-! # The prepared certificate of a native scalar recipe

The scalar keeps its chosen reference clock and literal operands.
Each native occurrence of its square-sum recipe supplies the replay
on the common refined chart, so every eligible retest is recorded.
Source: `04-calculus.tex:223–241,245–354,1107–1137`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.RawPackets
open Joint JointGrowth

variable {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}

/-- The selected native recipe of the square sum pays the retests of
its prepared certificate. -/
theorem recordedCertificate_nativeRecipe (f : Fin s → RootExpression C) (γ : Fin s → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (identity : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, A.point q = C.reference (index q))
    (uniform : UniformRootLaws P.core)
    (replay : ∀ address : PrimitiveLeaves (RootExpression.assemble f γ),
      NativeRecipeReplay (primitiveLeaf (RootExpression.assemble f γ) P.core w address).occurrence) :
    ∃ source : RootCertificate P A, RecordedRetests source.prepared := by
  have joint : ListedJoint := fun _ record => record.jointLaw
  have ready : Joint.RecordedEligible (P := P) (A := A) frame.1 ⟨RootExpression.assemble f γ, w⟩ :=
    recordedEligible_nativePolynomial (RootExpression.squares s) (fun i => (f i).shift (γ i))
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
      accepts := accepts_of_recordedEligible old value ready }
  exact ⟨recipe.certificate uniform, (recipe.certificate uniform).recordedRetests_prepared recipe ready⟩

#print axioms recordedCertificate_nativeRecipe

end Hilbert16.CleanRoom.Refinement
