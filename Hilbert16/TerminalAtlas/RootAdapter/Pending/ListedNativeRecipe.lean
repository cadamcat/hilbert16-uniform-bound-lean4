import Hilbert16.CleanRoom.Calculus.OrdinaryAnalyticLeaf
import Hilbert16.CleanRoom.Tools.PassivePrimitiveRebuild
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.CleanRoom.Calculus.CanonicalStart
/-! # Evaluate a finite recipe over its selected original members

The list already contains the native primitive cores. The polynomial
and ordinary operations retain these members and preserve their
occurrences while evaluating the displayed formula.
Source: `04-calculus.tex:95–127,185–354,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus Joint JointGrowth CanonicalList

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : RealPacketField (FlagLift F) F n b}

/-- Cutting a primitive keeps its table and hence the same native
replay at every projected input. -/
theorem NativeRecipeReplay.of_table {a : ℕ} {kernel : ScalarKernel a}
    {model : PrimitiveCertificate kernel} {input : PrimitiveFlagMap model C} {word : List (Fin a)}
    {w next : PrimitiveOccurrence model input word} (h : NativeRecipeReplay w) (same : next.table = w.table) :
    NativeRecipeReplay next := by
  intro P B S free eligible D maps scales sub strict references replay arguments slice
  have result := @h P B S free eligible D maps scales sub strict references replay arguments slice
  rw [same]
  exact result

/-- A member realizes the recipe with the native replay of each
primitive occurrence retained. -/
def NativeRealization (L : PacketCore (FlagLift F) F n b) (f : RootExpression C) (Q : PacketCore (FlagLift F) F n b) : Prop :=
  ∃ w : Occurrences (FlagLift F) f, RealizesAt f w Q ∧
    (∀ x ∈ Q.realDomain, Q.realFunction x = (f.eval x : ℂ)) ∧
    L.realDomain ⊆ Q.realDomain ∧
      ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f Q w j).occurrence

/-- The selected native operands of a recipe appear in the original
list, possibly on smaller rooms. Each uses the original table. -/
def SelectedNativeMembers {v : ℕ} (T : Fin v → FrameAtom K.core)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f) : Prop :=
  ∀ j : PrimitiveLeaves f,
    let L := primitiveLeaf f old w j
    ∃ (i : Fin v) (next : PrimitiveOccurrence L.model L.input L.word),
      next.table = L.occurrence.table ∧ next.Realizes (T i).core ∧ K.core.realDomain ⊆ (T i).core.realDomain

end Hilbert16.CleanRoom.Refinement
