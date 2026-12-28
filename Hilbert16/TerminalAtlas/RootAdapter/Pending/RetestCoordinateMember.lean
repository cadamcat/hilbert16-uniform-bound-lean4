import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalCoordinateRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
/-! # Append the projected ordinary coordinate

The coordinate appends to the actual refined list. The old occurrence
may use any realization of the same coordinate, whose terminal germ
pulls back with the ordinary projection.
Source: `04-calculus.tex:185–209,223–241,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.OrdinaryPacketPackages Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

/-- The coordinate branch pays the exact recipe member extension on the
given refined frame. -/
theorem memberExtension_coordinate
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free) (i : Fin n) :
    MemberExtension (D := D) (free := free) (L := Q.core) (O := O) (.coordinate i : RootExpression C) := by
  intro old w realized value projected v T list room
  let Z := coordinateAtom Q (S.retainedOrdinary i)
  let T' := Fin.snoc (α := fun _ => FrameAtom Q.core) T Z
  let occurrence : Joint.Presented (FlagLift S.signature) D :=
    ⟨.coordinate (S.retainedOrdinary i), ULift.up ()⟩
  have enlarged : ListedLaw Q.core T' := list.coordinate Q (S.retainedOrdinary i)
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = Q.core.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; rfl
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have control := rebuild_coordinateAtom (C := C) (D := D) P Q (fun _ _ => none) i eligible
  have before : RootExpression.ordinary (fun t : Space n => t i) (fun z : ComplexSpace n => z i)
      ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt b) old := realized
  have terminal : Terminal S old.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_ordinary_pullback (retest_chart_projection S free eligible).1 before
      (coordinateCore_ordinary Q (S.retainedOrdinary i))
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, enlarged, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨occurrence, ⟨rfl, coordinateCore_ordinary Q (S.retainedOrdinary i)⟩,
    coordinateCore_built D Q (S.retainedOrdinary i), terminal, RawUnused.mono control.2.2.2.2 (subset_univ O),
    fun _ _ => rfl, ?_, rfl⟩
  intro x hx
  rw [value (project S free x) (projected hx)]
  change (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ) =
    ((project (𝕜 := ℝ) S free x (Fin.castAdd k i) : ℝ) : ℂ)
  rw [project, Fin.append_left]

#print axioms memberExtension_coordinate

end Hilbert16.CleanRoom.Refinement
