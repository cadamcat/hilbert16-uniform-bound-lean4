import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ConstructedScalarOccurrences
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedNormalizationRetention
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptReplayBounds
/-! # The native retests of a stored normalization recipe

A residual keeps its primitive occurrences through the optional
monomial normalization and the final square sum. The retests read
those same members on the refined flag.
Source: `04-calculus.tex:245–354,1107–1137`, `11-counting.tex:864–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.TerminalModels.TerminalRecipe Joint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- The selected primitive addresses of a shifted residual are the
native addresses of the original residual. The second operand is a
monomial and has no primitive occurrence. -/
theorem nativeReplay_shiftedOccurrences (f : RootExpression C) (γ : Option (Space m))
    (Q : PacketCore Tag F n b) (w : Occurrences Tag (f.shift γ))
    (replay : ∀ i : PrimitiveLeaves f, NativeRecipeReplay
      (primitiveLeaf f (residualCoreOfShift (f := f) Q γ w) (residualOccurrencesOfShift (f := f) γ w) i).occurrence) :
    ∀ j : PrimitiveLeaves (f.shift γ), NativeRecipeReplay (primitiveLeaf (f.shift γ) Q w j).occurrence := by
  cases γ with
  | none => exact replay
  | some γ =>
    intro address
    change (Σ i : Fin 2, PrimitiveLeaves (![f, .monomial γ] i)) at address
    obtain ⟨i, address⟩ := address
    fin_cases i
    · exact replay address
    · exact Empty.elim address

/-- Assemble the selected residuals and their displayed shifts. The
recorded retests use the native replay of each actual residual
occurrence and exactly the selected normalized root. -/
theorem recordedCertificate_assembledNativeRecipe
    {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
    (f : Fin s → RootExpression C) (γ : Fin s → Option (Space m))
    (w : Occurrences (FlagLift F) (RootExpression.assemble f γ))
    (old : RealizesAt (RootExpression.assemble f γ) w P.core)
    (value : EqOn P.value (RootExpression.assemble f γ).eval P.core.realDomain)
    (identity : FieldFlagIdentity P C) (frame : RootFrame C P.core)
    (index : ℕ → ℕ) (strict : StrictMono index) (points : ∀ q, A.point q = C.reference (index q))
    (uniform : UniformRootLaws P.core)
    (replay : ∀ (i : Fin s) (j : PrimitiveLeaves (f i)),
      NativeRecipeReplay (primitiveLeaf (f i) (residualCoreOfShift (f := f i) (w.1 i) (γ i) (w.2 i))
        (residualOccurrencesOfShift (f := f i) (γ i) (w.2 i)) j).occurrence) :
    ∃ source : RootCertificate P A, RecordedRetests source.prepared := by
  refine recordedCertificate_nativeRecipe f γ w old value identity frame index strict points uniform ?_
  intro address
  change (Σ i : Fin s, PrimitiveLeaves ((f i).shift (γ i))) at address
  obtain ⟨i, address⟩ := address
  exact nativeReplay_shiftedOccurrences (f i) (γ i) (w.1 i) (w.2 i) (replay i) address

#print axioms nativeReplay_shiftedOccurrences
#print axioms recordedCertificate_assembledNativeRecipe

end Hilbert16.CleanRoom.Refinement
