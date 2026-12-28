import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
/-! # The comparison graph of the path marks

Serving the path-marked graph on every admitted family is the whole comparison contract: the
overlap of two servings holds for any working orders and any two families, because the marks are
functions of the free path and a mark carries one local sheet.
Source: `04-calculus.tex:36–77,223–241,662–694,795–1004`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {balls : RootBalls n k q} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}
  {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain}
  {real : RealSheetsSelected balls R B}

/-- The path-marked graph serves every finite request at the path marks.
Source: `04-calculus.tex:46–77,662–694,795–925,948–1004`. -/
def PathServed (balls : RootBalls n k q) (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    (L : OrdinaryImplicitLimit P) (products : GraphProductRoom R L.realDomain)
    (real : RealSheetsSelected balls R B) (broadOrder identify : ℕ)
    (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (last : (ℂ → Fin k → ℂ) → Bool → Tag) : Prop :=
  ∀ (demand : PacketRequest m n k b) (accuracy r : ℕ), OrdinaryRequirementsAtGerm demand →
    ∃ (W : PacketRequest m n k b) (N : ℕ),
      ComparisonRequestPrepared (pathMarkedGraph balls R B L products real) identify demand W accuracy N r ∧
      ∀ (ι : Type) (A : ControlledPacketTests F b W ι), AdmittedFamily B A →
        ∃ (far : RateThreshold m) (broadRadius C c : ℝ) (small : ℝ → VanishingModulus)
          (V : GraphEvaluationFamily R.problem.sourceDomain S.context.freeDomain A far),
          CommonFar A far ∧ 0 < broadRadius ∧ 0 < C ∧ 0 < c ∧
          ComparisonFamilyServed (pathMarkedGraph balls R B L products real) broadOrder N r V.actual far
            (fun i => (pathMarking F b S.context.firstBand old last).band (A.test i))
            (fun i => (pathMarking F b S.context.firstBand old last).terminal (A.test i))
            broadRadius C c small

/-- A served path-marked graph is a comparison graph at the path marks.
Source: `04-calculus.tex:223–241,662–694,795–1004,1068–1087`. -/
theorem comparisonGraphMarked_of_pathServed {previous broadOrder identify : ℕ}
    {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {last : (ℂ → Fin k → ℂ) → Bool → Tag}
    (context : S.contextData.coherenceOrder ≤ previous) (data : ∀ i, (P.data i).coherenceOrder ≤ previous)
    (margin : previous + 2 < broadOrder) (deep : broadOrder ≤ identify)
    (served : PathServed balls R B L products real broadOrder identify old last) :
    ComparisonGraphMarked (pathMarkedGraph balls R B L products real) previous broadOrder identify
      (pathMarking F b S.context.firstBand old last) := by
  refine ⟨context, data, margin, deep, fun accuracy r _ => ⟨fun _ => 1, fun _ => one_pos,
    fun demand domains _ _ => served demand accuracy r domains⟩, ?_⟩
  intro W W' N r N' r' _ _ _ _ ι A ι' A' _ _ far far' _ _ _ _ _ _ _ _ V V' _ _
  exact pathMarking_overlap (pathMarkedGraph balls R B L products real) rfl identify
    S.context.firstBand old last V.freeLog_eq V'.freeLog_eq

#print axioms comparisonGraphMarked_of_pathServed

end Hilbert16.CleanRoom
