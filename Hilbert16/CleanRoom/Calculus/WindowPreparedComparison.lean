import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonFreeLogIdentity
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedComparisonMixed
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedWindowSchedules
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowComparisonAdmission
import Hilbert16.CleanRoom.Calculus.WindowPreparedAdmission
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
/-! # Comparison of the recorded path sheets on prepared windows
Source: `04-calculus.tex:36–77,223–241,662–694,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch room.problem}

/-- The ceiling and reserve are fixed before the chosen request. Each
family admitted at the longer backstep is served on its literal reading
at the demanded cut.
Source: `04-calculus.tex:36–77,795–812`. -/
def WindowPathServed (graph : LiftedImplicitGraph S room branch) (broad identify : ℕ)
    (marking : ComparisonMarking F b graph.Lift) : Prop :=
  ∀ accuracy r T : ℕ, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧ ∃ (reserve : ℝ) (nonnegative : 0 ≤ reserve),
    ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
      (∀ word ∈ demand.derivatives, word.length ≤ T) →
      (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
      ∃ (Q : PacketRequest m n k b) (N : ℕ),
        ComparisonRequestPrepared graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
        let longer := Q.withBackstep (Q.backstep + reserve) (le_add_of_nonneg_right nonnegative)
        let fit := Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure.refines_withBackstep
          Q (Q.backstep + reserve) (le_add_of_nonneg_right nonnegative)
        ∀ (ι : Type) (reference : ControlledPacketTests F b longer ι), WindowAdmittedFamily branch reference →
          let A := reference.weaken fit rfl
          ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
            (eval : GraphEvaluationFamily room.problem.sourceDomain S.context.freeDomain A far),
            CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed graph broad N r eval.actual far
                (fun i => marking.band (A.test i)) (fun i => marking.terminal (A.test i)) radius C c small

/-- Both estimates and overlap use the same path marking. The overlap
property applies to evaluations of separate chosen requests. -/
structure WindowComparisonGraphMarked (graph : LiftedImplicitGraph S room branch)
    (previous broad identify : ℕ) (marking : ComparisonMarking F b graph.Lift) : Prop where
  context : S.contextData.coherenceOrder ≤ previous
  data : ∀ i, (P.data i).coherenceOrder ≤ previous
  margin : previous + 2 < broad
  deep : broad ≤ identify
  serves : WindowPathServed graph broad identify marking
  overlap : ∀ {Q Q' : PacketRequest m n k b} {ι ι' : Type}
    {A : ControlledPacketTests F b Q ι} {A' : ControlledPacketTests F b Q' ι'}
    {far far' : RateThreshold m}
    (eval : GraphEvaluationFamily room.problem.sourceDomain S.context.freeDomain A far)
    (eval' : GraphEvaluationFamily room.problem.sourceDomain S.context.freeDomain A' far'),
    ComparisonOverlap graph identify eval.actual eval'.actual far far'
      (fun i => marking.band (A.test i)) (fun i => marking.band (A'.test i))

section Square

namespace SheetGraph

variable {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The recorded path marks agree on ready overlaps for the window
comparison just as they do for a single chosen serving. -/
theorem windowComparisonGraphMarked_of_serving (G : SheetGraph X L weight) {previous broad identify : ℕ}
    (context : S.contextData.coherenceOrder ≤ previous) (data : ∀ i, (P.data i).coherenceOrder ≤ previous)
    (margin : previous + 2 < broad) (deep : broad ≤ identify)
    (serving : WindowPathServed G.graph broad identify G.comparisonMarking) :
    WindowComparisonGraphMarked G.graph previous broad identify G.comparisonMarking := by
  refine ⟨context, data, margin, deep, serving, fun eval eval' => ?_⟩
  exact pathMarking_overlap G.graph rfl identify S.context.firstBand G.old (fun _ _ => G.tag)
    eval.freeLog_eq eval'.freeLog_eq

/-- At the scheduled finite word orders the graph comparison serves each
literal restriction of an earlier window-admitted family. -/
theorem windowPathServed_of_schedules (G : SheetGraph X L weight)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (rootSchedule : ∀ accuracy r : ℕ, PreparedWindowBranchSchedule X G.room G.wide G.old G.order G.power
      weight G.sidePower G.outer (identify + accuracy + G.centre.broad + r + 1) Finset.univ)
    (readSchedule : ∀ accuracy r T : ℕ, PreparedWindowBranchSchedule X G.room G.wide G.old G.order G.power
      0 4 3 ((identify + accuracy + G.centre.broad + r + 1) + T + 1) Finset.univ) :
    WindowPathServed G.graph broad identify G.comparisonMarking := by
  intro accuracy r T
  have identify7 : 7 ≤ identify := by have sharp := G.sharp; omega
  have lower := G.preparedWindowComparisonOnLowPowers_of_schedules broad0 identify0 accuracy r T
    (rootSchedule accuracy r) (readSchedule accuracy r T)
  obtain ⟨ceiling, ceiling0, reserve, reserve0, working⟩ := G.exists_preparedComparisonWindowMixed_of_lowPowers identify7 lower
  refine ⟨ceiling, ceiling0, reserve, reserve0, fun demand germ words angles => ?_⟩
  obtain ⟨Q, N, preparedRequest, backstep, serve⟩ := working demand germ words angles
  refine ⟨Q, N, preparedRequest, backstep, fun ι reference held => ?_⟩
  let fit := Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure.refines_withBackstep
    Q (Q.backstep + reserve) (le_add_of_nonneg_right reserve0)
  let A := reference.weaken fit rfl
  have prepared : WindowPreparedAdmission G.branch A reserve :=
    WindowPreparedAdmission.of_weaken reserve0 held fit
  obtain ⟨admitted, earlier⟩ := prepared.readingAndReference
  exact serve ι A admitted earlier

#print axioms windowPathServed_of_schedules
#print axioms windowComparisonGraphMarked_of_serving

end SheetGraph

end Square

end Hilbert16.CleanRoom
