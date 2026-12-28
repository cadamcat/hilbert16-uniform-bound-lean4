import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonTubeBranch
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FamilySheets
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SheetRules
import Hilbert16.CleanRoom.Calculus.SheetSeams
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
/-! # Comparison sheets of the cut branch

The recorded sheets over a wide chart yield the comparison estimates over its
cut real branch wherever the family supplies the point in the served room.
Source: `04-calculus.tex:675–687,795–855,889–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} {G : SheetGraph X L weight}
  {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
  {V : Set (Space n)} {N broad M : ℕ} {ρ radius C p lead : ℝ}

/-- The wide sheet at a covered point applies to the actual branch with the
same Taylor centre and retained determination. -/
theorem RoomFamilySheets.toComparisonFamily {src : Set (Space (n + k))}
    (sheets : RoomFamilySheets S src W.chart G.room G.wide G.centre G.old G.tag V A
      weight G.sidePower N broad M ρ radius C p lead)
    {H : RateThreshold m} (commonH : CommonFar A H)
    (covers : ∀ i sign j z, SheetPoint G.actual W.chart G.room G.wide V A H i sign j z →
      (A.test i).workingAnchor - Q.backstep + lead ≤ z.re ∧
        packetRealSourcePath (A.test i) z.re ∈ src) :
    FamilySheets G.branch W.chart G.room G.wide G.centre G.old G.tag V A weight G.sidePower N broad M ρ radius C p := by
  have liftPoint (far : RateThreshold m) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (point : SheetPoint G.actual W.chart G.room G.wide V A
        ⟨H.comparisons ++ far.comparisons⟩ i sign j z) :
      RoomSheetPoint src W.chart G.room G.wide V A far lead i sign j z := by
    obtain ⟨farther, inside⟩ := covers i sign j z
      (point.weaken Subset.rfl fun e he => List.mem_append_left _ he)
    exact ⟨point.usable, point.upward, fun e he => point.ready e (List.mem_append_right _ he),
      farther, point.column, inside⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨far, common, root⟩ := sheets.root
    refine ⟨⟨H.comparisons ++ far.comparisons⟩, commonH.append common, fun i sign j z point => ?_⟩
    obtain ⟨marks, jets, sheet, recorded, tube⟩ := root i sign j z (liftPoint far i sign j z point)
    let T := A.test i
    have same := branch_along G.same T (T.cut_lt_re_of_mem_room point.usable.1) point.inside
    have linear :
        (squareRealLinearization P).toContinuousLinearMap = G.actual.problem.linearization.toContinuousLinearMap :=
      G.actual.limiting_linearization.symm
    refine ⟨fun s => (marks s).trans (G.tagged _ point.inside).symm, ?_, sheet, recorded,
      tube.toComparison linear same⟩
    intro a ha l
    have coord : (fun s => (G.branch.value (packetRealSourcePath T s) l : ℂ)) =ᶠ[𝓝 z.re]
        fun s => (G.wide.value (packetRealSourcePath T s) l : ℂ) :=
      same.mono fun s hs => congrArg (fun x : Space q => (x l : ℂ)) hs
    rw [Hilbert16.OneRateLayers.PathSupply.realJet_congr_nhds coord a]
    exact jets a ha l
  · intro w ε positive
    obtain ⟨far, common, bounds⟩ := sheets.bounds w ε positive
    exact ⟨⟨H.comparisons ++ far.comparisons⟩, commonH.append common,
      fun i sign j z point => bounds i sign j z (liftPoint far i sign j z point)⟩

#print axioms RoomFamilySheets.toComparisonFamily

end Hilbert16.CleanRoom
