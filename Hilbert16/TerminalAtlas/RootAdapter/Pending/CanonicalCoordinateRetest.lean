import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Values
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.TransitionAlgebra
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Retesting the ordinary coordinate of a chart recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus
open JointGrowth OrdinaryPacketPackages Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem coordinateCore_unusedFamily (Q : RealPacketField (FlagLift F) F n b)
    (i : Fin n) (j : Fin m) : UnusedFamily (coordinateCore Q i).coefficientFamily univ j := by
  refine UnusedFamily.of_core (coordinateCore Q i) (fun _ _ absent => (absent rfl).elim) ?_ ?_ ?_
  · intro _ sign α c known r s x _ _ _
    have zero : c = 0 := known
    subst c
    change coordinateValue k i (PacketLabel.child j α 0) x =
      if (0 : ℝ) = 0 then coordinateValue k i ⟨j.castSucc, α⟩ x else 0
    rw [ite_eq_left rfl]
    simp only [coordinateValue, FunctionSource.zero_child_prefix]
  · intro _ sign α _
    refine ⟨(coordinateCore Q i).coefficient sign (zeroExtension j α), subset_univ _, ?_⟩
    intro r x _ _
    have zero : zeroExtension j α = 0 ↔ α = 0 := by
      constructor
      · intro same
        have before := congrArg (fun ν => PacketLabel.takePrefix ν j) same
        rw [takePrefix_zeroExtension] at before
        exact before
      · rintro rfl
        funext l
        simp [zeroExtension]
    change (if α = 0 then x (Fin.castAdd k i) else 0) =
      if zeroExtension j α = 0 then ordinaryProjection x i else 0
    simp only [zero, ordinaryProjection_apply]
  · intro _ sign ν nonzero
    apply (coordinateCore Q i).tree.absent_leaf sign ν j
    change ν j ∉ ({0} : Set ℝ)
    exact fun h => nonzero (Set.mem_singleton_iff.mp h)

variable {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}

/-- The ordinary coordinate of the refined frame reads the retained slot.
Across an inserted band the two actual raws read the same coordinate
on the zero prefix and are both zero on every other prefix. Its terminal
coefficient is defined on the entire ordinary space.
Source: `04-calculus.tex:185–209,1107–1136`. -/
theorem rebuild_coordinateAtom (oldField : RealPacketField (FlagLift F) F n b)
    (newField : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (erase : Fin (m + 1) → FlagLift S.signature → FlagLift F) (i : Fin n)
    (eligible : FloorPlan.eligible S free) :
    let X := (coordinateAtom oldField i).core
    let Y := (coordinateAtom newField (S.retainedOrdinary i)).core
    Joint.rebuild (C := C) D S.oldNode free S.retainedOrdinary (project S free) (project S free) erase
        (.coordinate i) X (ULift.up ()) Y ⟨.coordinate (S.retainedOrdinary i), ULift.up ()⟩ ∧
      Terminal S X.toPacketAtlas Y.toPacketAtlas ∧
      (∀ x ∈ Y.realDomain, project S free x ∈ X.realDomain →
        Y.realFunction x = X.realFunction (project S free x)) ∧
      (∀ (j : Fin S.scaleCount), j ∉ range S.oldNode → ∀ sign α,
        reachableRawPrefix Y.tree sign j.isLt.le α → Y.tree.children sign j α = {0}) ∧
      RawUnused S.oldNode Y.coefficientFamily univ := by
  dsimp only
  have base := (retest_chart_projection S free eligible).1
  have terminal : Terminal S (coordinateAtom oldField i).core.toPacketAtlas
      (coordinateAtom newField (S.retainedOrdinary i)).core.toPacketAtlas :=
    terminal_of_ordinary_pullback base (coordinateCore_ordinary oldField i)
      (coordinateCore_ordinary newField (S.retainedOrdinary i))
  refine ⟨⟨rfl, coordinateCore_ordinary newField (S.retainedOrdinary i)⟩, terminal, ?_,
    fun _ _ _ _ _ => rfl, fun j _ => coordinateCore_unusedFamily newField (S.retainedOrdinary i) j⟩
  · intro x _ _
    change (x (Fin.castAdd S.freeCount (S.retainedOrdinary i)) : ℂ) =
      ((project (𝕜 := ℝ) S free x (Fin.castAdd k i) : ℝ) : ℂ)
    rw [project, Fin.append_left]

#print axioms rebuild_coordinateAtom

end Hilbert16.CleanRoom.Refinement
