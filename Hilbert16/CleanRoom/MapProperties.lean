import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Analyticity and free coordinates of the computed chart maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Move.analytic {l : ℕ} {c : Space l} (M : Move b c) (x : Space (l + k)) :
    AnalyticAt ℝ (M.input k) x := by
  cases M with
  | affine b c L => exact affinePacketInput_analytic b c L x (mem_univ _)
  | @passive n q _ _ _ _ =>
    exact (passiveInputProjection (𝕜 := ℝ) n q k).analyticAt x
  | «section» n =>
    apply analyticAt_pi_iff.mpr
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · induction i using Fin.lastCases with
      | last =>
        simp only [input, insert, Fin.append_left, Fin.snoc_last]
        exact analyticAt_const
      | cast i =>
        simp only [input, insert, Fin.append_left, Fin.snoc_castSucc]
        exact (ContinuousLinearMap.proj _ : Space (l + k) →L[ℝ] ℝ).analyticAt x
    · simp only [input, insert, Fin.append_right]
      exact (ContinuousLinearMap.proj _ : Space (l + k) →L[ℝ] ℝ).analyticAt x

theorem Move.free {l : ℕ} {c : Space l} (M : Move b c) (x : Space (l + k)) (i : Fin k) :
    M.input k x (Fin.natAdd n i) = x (Fin.natAdd l i) := by
  cases M <;> simp [input, insert, passiveInputProjection, passiveInputIndex]

theorem Origin.analytic {X : RealPacketField Tag F n b} {V : PacketRegimeWitness X.core}
    (O : Origin source X V) (x : Space (n + k)) : AnalyticAt ℝ O.input x := by
  cases O with
  | initial _ _ => exact analyticAt_id
  | expanded _ S free _ _ =>
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases <;>
      simp only [input, Refinement.project, Fin.append_left, Fin.append_right] <;>
      exact (ContinuousLinearMap.proj _ : Space (S.ordinaryCount + S.freeCount) →L[ℝ] ℝ).analyticAt x

theorem Stage.Solution.analytic {q : ℕ} {r : Space q}
    {X : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b r)}
    {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady X} {reg : Stage.Regular X idx}
    (J : Stage.Solution X idx ready reg) {x : Space (n + k)}
    (hx : x ∈ (J.scalar 0).core.realDomain) : AnalyticAt ℝ J.input x := by
  have inside := (J.2.2.2.property.2.1 0).room hx
  have han := J.2.1.analytic x (J.2.2.1.source_room x inside.1 inside.2)
  apply analyticAt_pi_iff.mpr
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [input, realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
      exact (ContinuousLinearMap.proj (Fin.castAdd k i) : Space (n + k) →L[ℝ] ℝ).analyticAt x
    · simp only [input, realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt _).comp han
  · simp only [input, realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
    exact (ContinuousLinearMap.proj (Fin.natAdd n l) : Space (n + k) →L[ℝ] ℝ).analyticAt x

theorem StageChain.analytic {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    AnalyticOnNhd ℝ H.input (Y 0).core.realDomain := by
  induction H with
  | start O _ => exact fun x _ => O.analytic x
  | @absorb _ _ _ _ Y B H ready f _ ok pos can ih =>
    exact fun x hx => ih x ((Stage.store_restriction Y B f ok ready can).real_subset hx)
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    exact fun x hx => (ih _ (M.actual Y ok 0 hx).1).comp (M.analytic x)
  | @implicit _ _ _ _ _ _ Y B _ idx h reg ok _ _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx h reg).get ok
    exact fun x hx => (ih _ (J.actual 0 hx).1).comp (J.analytic hx)
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih
  | narrow _ _ _ h _ ih => exact fun x hx => ih x ((h.choose 0).2.2.2 hx)

theorem StageChain.free_input {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) (x : Space (n + k)) (i : Fin k₀) :
    H.input x (Fin.natAdd n₀ i) = x (Fin.natAdd n (H.oldFree i)) := by
  induction H with
  | start O eq =>
    subst free
    cases O with
    | initial _ _ => rfl
    | expanded _ S free _ _ =>
      change Refinement.project S free x (Fin.natAdd n₀ i) = _
      rw [Refinement.project, Fin.append_right]
      rfl
  | absorb _ _ _ _ _ _ _ ih | adjust _ _ _ _ _ ih | subsequence _ _ _ ih
  | narrow _ _ _ _ _ ih => exact ih x
  | move H M _ _ ih => exact (ih (M.input k x)).trans (M.free x (H.oldFree i))
  | @implicit _ _ _ _ _ _ Y B H idx h reg ok _ _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx h reg).get ok
    refine (ih (J.input x)).trans ?_
    rw [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_right]
    rfl

theorem StageHistory.analytic (H : StageHistory source Y B) :
    AnalyticOnNhd ℝ H.input (Y 0).core.realDomain := H.chain.analytic

theorem StageHistory.free_input (H : StageHistory source Y B) (x : Space (n + k)) (i : Fin k₀) :
    H.input x (Fin.natAdd n₀ i) = x (Fin.natAdd n (H.oldFree i)) := H.chain.free_input x i

#print axioms StageHistory.analytic
#print axioms StageHistory.free_input

end Hilbert16.CleanRoom
