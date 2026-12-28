import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchReads
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.EnteringTubeJacobian
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedSheetWitness
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TubeRootWith
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common placement of the solved sheets

One numerical threshold makes every root of the family lie within
the high Taylor ball of its column. The inner and outer roots
therefore give the derivative bound on their whole segment.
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

private theorem exists_small_tube_height (A : ControlledPacketTests F b Q ι) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → H.Ready (A.test i).path z.re →
        |z.im| ≤ 1 ∧ C * |z.im| ≤ 1 := by
  let δ := min 1 (1 / max 1 C)
  have D0 : 0 < max 1 C := zero_lt_one.trans_le (le_max_left _ _)
  have δ0 : 0 < δ := lt_min one_pos (div_pos one_pos D0)
  have shrink : Tendsto (fun t : ℝ => A.commonBound ^ 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (A.commonBound ^ 2)
  obtain ⟨clock, late⟩ := eventually_atTop.mp (shrink.eventually (eventually_le_nhds δ0))
  obtain ⟨H, common, read⟩ := exists_commonFar_clock A clock
  refine ⟨H, common, fun i sign j z dom ready => ?_⟩
  have height : |z.im| ≤ δ := (roomHeight_le A dom).trans
    (late _ (read i z.re ((A.test i).cut_lt_re_of_mem_room dom) ready))
  have small : C * |z.im| ≤ 1 := calc
    _ ≤ max 1 C * |z.im| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    _ ≤ max 1 C * (1 / max 1 C) := mul_le_mul_of_nonneg_left (height.trans (min_le_right _ _)) D0.le
    _ = 1 := by field_simp
  exact ⟨height.trans (min_le_left _ _), small⟩

/-- At every ready point the native sheet can be read with its jets,
with the marked Jacobian bound and with its displacement inside
the common Taylor ball. -/
theorem SheetGraph.exists_read_native_sheet (G : SheetGraph X L weight)
    (sheets : RoomFamilySheets S near W.chart G.room G.wide G.centre G.old G.tag U A
      weight G.sidePower N broad M ρ broadRadius C p lead) (order : broad < N) (C0 : 0 ≤ C) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j z, RoomSheetPoint near W.chart G.room G.wide U A H lead i sign j z →
        ∃ s : VectorRepresentativeAt (G.graph.atDepth sign j.castSucc)
            (pathMark G.old S.context.firstBand (A.test i).path.freeLog sign j) ((A.test i).input z),
          let f := (G.graph.atDepth sign j.castSucc).value s.representative
          (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ M →
            ‖complexVectorJet w f ((A.test i).input z)‖ ≤ C) ∧
          ‖f ((A.test i).input z) - branchTaylor G.wide.value (A.test i) (N - 1) z‖ ≤ C * |z.im| ^ N ∧
          ‖f ((A.test i).input z) - branchTaylor G.wide.value (A.test i) (N - 1) z‖ ≤ |z.im| ^ broad ∧
          ∀ v : ComplexSpace q, ‖v - branchTaylor G.wide.value (A.test i) (N - 1) z‖ ≤ |z.im| ^ broad →
            EquationsClose P (limitJacobian P) sign j (G.old (A.test i).path.freeLog sign j)
              (ordinaryGraphInput ((A.test i).input z) v) := by
  obtain ⟨H₁, c₁, root⟩ := G.exists_native_root sheets
  obtain ⟨H₂, c₂, lower⟩ := exists_small_tube_height (C := C) A
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, c₁.append c₂, fun i sign j z pt => ?_⟩
  have p₁ := pt.weaken subset_rfl (fun e h => List.mem_append_left _ h) le_rfl
  have ⟨one, small⟩ := lower i sign j z pt.usable.1 ((RateThreshold.ready_append H₁ H₂).mp pt.ready).2
  obtain ⟨rep, jets, cert⟩ := root i sign j z p₁
  refine ⟨rep, jets, cert.close, tubeRoot_inside_taylor cert order C0 one small, fun v inside => equationsClose_of_tubeRoot cert inside⟩

#print axioms SheetGraph.exists_read_native_sheet

end Hilbert16.CleanRoom
