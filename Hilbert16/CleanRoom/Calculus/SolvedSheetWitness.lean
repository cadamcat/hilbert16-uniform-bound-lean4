import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchScheme
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.EnteringTubeJacobian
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
/-! # The recorded roots and their Jacobians in a solved trial

The native family supplies the representative with its jet bound.
The high-order Taylor ball contains the roots in neighboring bands,
so it also pays the Jacobian on the segment between them.
Source: `04-calculus.tex:825–855,889–977,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Q : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b Q ι}
  {U : Set (Space n)} {near : Set (Space (n + k))}
  {N broad M : ℕ} {ρ broadRadius C p lead : ℝ}

/-- The recorded root of a wide family reads the solved graph at the
actual path mark, with the same derivatives and tube. -/
theorem SheetGraph.exists_native_root (G : SheetGraph X L weight)
    (sheets : RoomFamilySheets S near W.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower N broad M ρ broadRadius C p lead) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, RoomSheetPoint near W.chart G.room G.wide U A H lead i sign j z →
        ∃ s : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
          (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ M →
            ‖complexVectorJet w ((G.graph.atDepth sign j.castSucc).value s.representative) ((A.test i).input z)‖ ≤ C) ∧
          TubeRootWith S G.wide.value (squareRealLinearization P) (A.test i) sign j z (G.old (A.test i).path.freeLog sign j)
            N broad broadRadius C ((G.graph.atDepth sign j.castSucc).value s.representative) := by
  obtain ⟨H₁, c₁, root⟩ := sheets.root
  obtain ⟨H₂, c₂, bound⟩ := sheets.bounds 0 1 one_pos
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, c₁.append c₂, fun i sign j z point => ?_⟩
  have p₁ := point.weaken subset_rfl (fun e h => List.mem_append_left _ h) le_rfl
  have p₂ := point.weaken subset_rfl (fun e h => List.mem_append_right _ h) le_rfl
  obtain ⟨_, _, sheet, recorded, tube⟩ := root i sign j z p₁
  obtain ⟨rep, value⟩ := recordedGraph_representative (unique := G.scheme.unique) (R := G.actual) (B := G.branch)
    (L := L) (products := G.products) (real := G.real) sheet recorded
  have graphValue : (G.graph.atDepth sign j.castSucc).value rep.representative = sheet.graph := value
  refine ⟨rep, fun w hw => ?_, ?_⟩
  · rw [graphValue]
    exact (bound i sign j z p₂ sheet recorded).1.jets w hw
  · rw [graphValue]
    exact tube

/-- On a sufficiently low horizontal strip the higher-order
displacement of a contracted root is inside the common Taylor ball. -/
theorem tubeRoot_inside_taylor {test : PacketTest F n b Q} {sign : Bool} {j : Fin m} {z : ℂ}
    {mark : Tag} {branch : Space (n + k) → Space q} {g : ComplexSpace (n + k) → ComplexSpace q}
    (root : TubeRootWith S branch (squareRealLinearization P) test sign j z mark N broad broadRadius C g)
    (order : broad < N) (C0 : 0 ≤ C) (one : |z.im| ≤ 1) (small : C * |z.im| ≤ 1) :
    ‖g (test.input z) - branchTaylor branch test (N - 1) z‖ ≤ |z.im| ^ broad := by
  have expand : N = broad + ((N - broad - 1) + 1) := by omega
  have powBound : |z.im| ^ N = |z.im| ^ broad * (|z.im| ^ (N - broad - 1) * |z.im|) := by
    conv_lhs => rw [expand, pow_add, pow_succ]
  calc
    ‖g (test.input z) - branchTaylor branch test (N - 1) z‖ ≤ C * |z.im| ^ N := root.close
    _ = |z.im| ^ broad * (|z.im| ^ (N - broad - 1) * (C * |z.im|)) := by rw [powBound]; ring
    _ ≤ |z.im| ^ broad := mul_le_of_le_one_right (by positivity)
      (mul_le_one₀ (pow_le_one₀ (abs_nonneg _) one) (by positivity) small)

#print axioms SheetGraph.exists_native_root
#print axioms tubeRoot_inside_taylor

end Hilbert16.CleanRoom
