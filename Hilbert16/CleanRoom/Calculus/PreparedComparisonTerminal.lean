import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AngularReadLeads
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LoweredFamily
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeNextFringe
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedComparisonAtCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalFamily
import Hilbert16.CleanRoom.Calculus.RecordedComparisonEvaluation
import Hilbert16.CleanRoom.Calculus.RecordedPathComparison
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Prepared comparison with either terminal join
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:34–77,795–812,971–996.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Hilbert16.Blueprint

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The prepared comparison uses the retained terminal join when demanded.
Otherwise it chooses the two terminal rooms in a fixed ratio, keeping the
reference inputs and every ready reference time. -/
theorem exists_preparedComparisonTerminal (G : SheetGraph X L weight) (weight0 : 0 ≤ weight)
    (reads : ∀ c, ChartReadLeads (S.tuple.core c) W.chart G.power G.old)
    {broad identify : ℕ} (broad0 : G.order + 3 ≤ broad) (identify0 : broad ≤ identify)
    (accuracy r T : ℕ) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧ ∃ reserve : ℝ, 0 ≤ reserve ∧
      ∀ demand : PacketRequest m n k b, OrdinaryRequirementsAtGerm demand →
        (∀ word ∈ demand.derivatives, word.length ≤ T) →
        (∀ j, demand.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (Q : PacketRequest m n k b) (N : ℕ),
          ComparisonRequestPrepared G.graph identify demand Q accuracy N r ∧ Q.backstep = demand.backstep ∧
          ∀ (ι : Type) (A : ControlledPacketTests F b Q ι), AdmittedFamily G.branch A →
            (∀ i, (A.test i).geometry.sidePower ≤ G.outer) → PreparedBefore A reserve →
            ∃ (far : RateThreshold m) (radius C c : ℝ) (small : ℝ → VanishingModulus)
              (eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far),
              CommonFar A far ∧ 0 < radius ∧ 0 < C ∧ 0 < c ∧
              ComparisonFamilyServed G.graph broad N r eval.actual far
                (fun i => G.comparisonMarking.band (A.test i))
                (fun i => G.comparisonMarking.terminal (A.test i)) radius C c small := by
  classical
  obtain ⟨ceiling, ceiling0, reserve, reserve0, chooseRequest⟩ :=
    G.exists_preparedComparisonAtCut_onFamily weight0 reads broad0 identify0 accuracy r T
  refine ⟨ceiling, ceiling0, reserve + 2, add_nonneg reserve0 (by norm_num), fun demand germ lengths angles => ?_⟩
  obtain ⟨Q, N, prepared, back, serve⟩ := chooseRequest demand germ lengths angles
  refine ⟨Q, N, prepared, back, fun ι A admitted powers reservePaid => ?_⟩
  obtain ⟨nonnegative, ⟨earlier⟩⟩ := reservePaid
  by_cases retained : ∀ j : Fin m, j.val + 1 = m → j ∈ Q.retainedJoins
  · let short := earlier.smallerReserve reserve0 (le_add_of_nonneg_right (by norm_num))
    obtain ⟨far, radius, C, c, small, common, rad0, C0, c0, served⟩ :=
      serve ι A admitted powers short (short.retainsFringe_of_terminal_retained retained)
    let eval : GraphEvaluationFamily G.actual.problem.sourceDomain S.context.freeDomain A far :=
      ⟨A, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_rfl,
        fun _ _ _ _ => rfl, fun _ _ target => target.1⟩
    exact ⟨far, radius, C, c, small, eval, common, rad0, C0, c0, served⟩
  · have unretained : ∀ j : Fin m, j.val + 1 = m → j ∉ Q.retainedJoins := by
      intro j last held
      apply retained
      intro l lastL
      have eq : l = j := Fin.ext (by omega)
      exact eq.symm ▸ held
    let shape := LeftSlack.blockShape_of_saturated S.contextData.regime.flag_saturated
    obtain ⟨gate, B, commonGate, admittedB, powersB, threshold, keeps, starts, preparedB, fringe, _⟩ :=
      earlier.exists_terminalFamily reserve0 shape admitted unretained
    obtain ⟨far, radius, C, c, small, common, rad0, C0, c0, served⟩ :=
      serve ι B admittedB (fun i => (powersB i).trans_le (powers i)) preparedB fringe
    obtain ⟨combined, eval, commonCombined, serves⟩ :=
      comparisonEvaluation_of_keeps (G := G) keeps threshold commonGate starts common served
    exact ⟨combined, radius, C, c, small, eval, commonCombined, rad0, C0, c0, serves⟩

#print axioms exists_preparedComparisonTerminal

end Hilbert16.CleanRoom.SheetGraph
