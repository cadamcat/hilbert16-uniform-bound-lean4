import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteListedOn
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.WindowComparisonNativeGraph
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawPullback
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Store
/-! # Regular graphs on the actual prepared evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.CleanRoom.PacketFormula

variable {Tag : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {A : PacketRegimeWitness (Y 0).core} {P : OrdinaryImplicitProblem Tag F n q b u}
  {S : RealSquarePacketSystem P}
  {oldLater : PacketRequest m (n + q) k (Fin.append b u) → PacketRequest m (n + q) k (Fin.append b u) → Prop}
  {newLater : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- One evaluated list is served on the literal restriction of the
stored chart, at its own selected power and finite-order rooms.
Source: `04-calculus.tex:34–77,210–241,663–694,1068–1087`. -/
structure PreparedEvaluationCut (oldLater : PacketRequest m (n + q) k (Fin.append b u) →
    PacketRequest m (n + q) k (Fin.append b u) → Prop)
    (V : ServedChart (Y 0).core) (order : ℕ) {s : ℕ} (formulas : Fin s → PacketFormula (d + 1) (n + q) m k)
    (A : PacketRegimeWitness (Y 0).core) where
  evaluation : PreparedEvaluation oldLater Y A formulas
  power : ℝ
  lower : 2 < power
  upper : power ≤ (V.restrict evaluation.context).power
  near : ℕ → Set (ComplexSpace (n + q))
  served : PreparedListedOn oldLater ((V.restrict evaluation.context).atPower power lower upper)
    near order (fun i => (evaluation.fields i).core)

/-- Fix the stored chart first. For each requested finite formula list,
the actual evaluation furnishes the cut used by the solve.
Source: `04-calculus.tex:34–77,210–241,663–694,1068–1087`. -/
structure PreparedEvaluationService (oldLater : PacketRequest m (n + q) k (Fin.append b u) →
    PacketRequest m (n + q) k (Fin.append b u) → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
    (A : PacketRegimeWitness (Y 0).core) where
  chart : ServedChart (Y 0).core
  near : ℕ → Set (ComplexSpace (n + q))
  order : ℕ
  stored : PreparedListedOn oldLater chart near order (fun i => (Y i).core)
  evaluate : ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k),
    (∀ i, Stage.wellFormed Y A (fs i)) → PreparedEvaluationCut (Y := Y) oldLater chart order fs A

/-- The fitted solver fixes one graph before carrying the formula lists.
Its numerical reader takes the actual selected evaluation with its
prepared replies and short windows.
Source: `04-calculus.tex:210–241,927–953,1018–1105`. -/
def SolvesPreparedCuts (oldLater : PacketRequest m (n + q) k (Fin.append b u) →
    PacketRequest m (n + q) k (Fin.append b u) → Prop)
    (newLater : PacketRequest m n k b → PacketRequest m n k b → Prop) (S : RealSquarePacketSystem P) : Prop :=
  ∀ d (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
    (A : PacketRegimeWitness (Y 0).core), S.context = (Y 0).core →
    CarriesEquations P Y → CarriesContext S Y →
    ∀ service : PreparedEvaluationService oldLater Y A,
      ∃ (R : PacketRealImplicitRoom S) (branch : RealOrdinaryBranch R.problem)
        (G : LiftedImplicitGraph S R branch), WindowComparisonGraph G ∧ PreparedStoredOn newLater G Y ∧
        ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y A (fs i)),
          let old := (service.evaluate s fs valid).evaluation.fields
          CarriesEquations P old → CarriesContext S old → PreparedRawLibrary newLater G old

/-- The stored list and the actual prepared evaluations are pulled back
on one selected graph. The carried equations and the context use the
literal recuts witnessed by each evaluation.
Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
theorem exists_preparedSolve_on_selectedEvaluations (context : S.context = (Y 0).core)
    (indices : Fin q → Fin (d + 1)) (equation : ∀ i, (Y (indices i)).core = P.equation i)
    (service : PreparedEvaluationService oldLater Y A) (solves : SolvesPreparedCuts oldLater newLater S) :
    ∃ (R : PacketRealImplicitRoom S) (branch : RealOrdinaryBranch R.problem) (G : LiftedImplicitGraph S R branch),
      WindowComparisonGraph G ∧ PreparedStoredOn newLater G Y ∧
        ∀ s (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (valid : ∀ i, Stage.wellFormed Y A (fs i)),
          PreparedRawLibrary newLater G (service.evaluate s fs valid).evaluation.fields := by
  have equations : CarriesEquations P Y := fun i => ⟨indices i, by
    rw [← equation i]
    exact ⟨inside_self _, (recut_self _ _).symm⟩⟩
  have initial : CarriesContext S Y := ⟨0, by
    rw [context]
    exact ⟨inside_self _, (recut_self _ _).symm⟩⟩
  obtain ⟨R, branch, G, comparison, stored, libraries⟩ := solves d Y A context equations initial service
  refine ⟨R, branch, G, comparison, stored, fun s fs valid => ?_⟩
  let evaluation := (service.evaluate s fs valid).evaluation
  have carriedEq : CarriesEquations P evaluation.fields := fun i =>
    ⟨Fin.castAdd s (indices i), equation i ▸ evaluation.stored_core (indices i)⟩
  have carriedContext : CarriesContext S evaluation.fields :=
    ⟨Fin.castAdd s 0, context.symm ▸ evaluation.stored_core 0⟩
  exact libraries s fs valid carriedEq carriedContext

/-- A pulled formula is the value of the previously evaluated expression
at the actual input of the same regular branch.
Source: `04-calculus.tex:191–241,943–953,1068–1087`. -/
theorem PreparedRawLibrary.read_formula {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
    {graph : LiftedImplicitGraph S R branch} {fs : Fin s → PacketFormula (d + 1) (n + q) m k}
    (evaluation : PreparedEvaluation oldLater Y A fs)
    (library : PreparedRawLibrary newLater graph evaluation.fields) (i : Fin s) (x : Space (n + k))
    (hx : x ∈ (library.slots (Stage.RawLibrary.index d s (Fin.natAdd (d + 1) i))).core.realDomain) :
    (library.slots (Stage.RawLibrary.index d s (Fin.natAdd (d + 1) i))).value x =
      value Y (fs i) (realOrdinaryGraphInput x (branch.value x)) := by
  let slot : Fin (d + 1 + s) := Fin.natAdd (d + 1) i
  have inCore : x ∈ (library.cores slot).realDomain := by
    change x ∈ (library.cores ((Stage.RawLibrary.index d s).symm (Stage.RawLibrary.index d s slot))).realDomain at hx
    simpa only [Equiv.symm_apply_apply] using hx
  have here := ((library.pulled slot).real x inCore).1
  have onContext := (evaluation.ready.2.2.2 slot).subset here
  exact (library.read slot x hx).trans (evaluation.result_value i onContext)

#print axioms exists_preparedSolve_on_selectedEvaluations
#print axioms PreparedRawLibrary.read_formula

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
