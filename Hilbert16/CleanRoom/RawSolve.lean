import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CalculatedArrays
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphAssembly
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OldList
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
import Hilbert16.LocalElimination.TestLaws
/-! # Old raw expressions on a fixed implicit graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m n k q d s : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space q}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (indices : Fin q → Fin (d + 1)) (reg : Stage.Regular Y indices)

/-- The positive old slots are followed by the results of a finite list
of raw expressions, evaluated once on their last common product.
In particular a differentiated operand is evaluated before imposing
the graph equation. Source: `04-calculus.tex:191–241,1068–1087`. -/
def oldList (_ : StageHistory source Y B) (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) :
    Fin (d + 1 + s) → RealPacketField Tag F (n + q) (Fin.append b u) :=
  Stage.oldList Y B fs ok

/-- Each result keeps the law, the value and the positivity of its own formula. -/
theorem oldList_raw (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) (i : Fin s) :
    Result (fun j => (Y j).core) B (H.value (fs i)) (H.oldList fs ok (Fin.natAdd (d + 1) i)) :=
  Stage.evaluatedList_result H.ready (Option.some_get ok).symm i

/-- A stored slot is read on the last common product, with its trees, raws and determinations. -/
theorem oldList_stored (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) (i : Fin (d + 1)) :
    ∃ inside : Inside (Y i).core (H.oldList fs ok (Fin.castAdd s i)).core.ordinaryDomain
        (H.oldList fs ok (Fin.castAdd s i)).core.freeDomain,
      (H.oldList fs ok (Fin.castAdd s i)).core = recut (Y i).core _ _ inside :=
  Stage.evaluatedList_stored_core _ i

/-- The empty list leaves the stored slots untouched. -/
theorem oldList_empty (fs : Fin 0 → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) (i : Fin (d + 1)) :
    H.oldList fs ok (Fin.castAdd 0 i) = Y i :=
  Stage.evaluatedList_empty (Option.some_get ok).symm i

/-- Every finite list is transported simultaneously on the same
fixed graph. The room may depend on the list.
The old raw inputs have no positivity requirement.
Source: `04-calculus.tex:210–241,971–1105`. -/
def PullsOldOn
    {room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg)}
    {branch : RealOrdinaryBranch room.problem}
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch)
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k)
    (ok : (Stage.evaluateList Y B fs).isSome) : Prop :=
  Stage.PullsOldOn Y B indices H.ready reg graph fs ok

/-- The regular branch is fixed before the finite list of old
expressions. Its comparison uses the prepared request. The stored
slots alone are also carried, with the calculated coefficients.
Source: `04-calculus.tex:210–241,663–673,839–855,943–1105`. -/
def RawSolve : Prop :=
  ∃ (room : PacketRealImplicitRoom (Stage.system Y indices H.ready reg))
    (branch : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (Stage.system Y indices H.ready reg) room branch),
    ComparisonGraph graph ∧
    (∀ (size : ℕ) (fs : Fin size → PacketFormula (d + 1) (n + q) m k)
      (ok : (Stage.evaluateList Y B fs).isSome), H.PullsOldOn indices reg graph fs ok) ∧
    Stage.StoredOn graph Y

/-- The selected graph with its coverage produces an actual
simultaneous calculation for the stored scalars. -/
theorem solve_of_raw (h : H.RawSolve indices reg) :
    (Stage.solveWithRaws Y B indices H.ready reg).isSome := by
  obtain ⟨room, branch, graph, forward, all, Z, listed, frame, slots, arrays, backgrounds, served, cofinal⟩ := h
  let J : Stage.Solution Y indices H.ready reg :=
    ⟨room, branch, graph, Z, Stage.common_of_graphSlots H.positive listed.complex frame slots,
      slots, forward⟩
  have h : ∃ J, Stage.carriesAll Y B indices H.ready reg J :=
    ⟨J, all, listed, ⟨fun i => arrays i (H.positive i), backgrounds⟩, served, cofinal⟩
  unfold Stage.solveWithRaws
  rw [dite_eq_left h]
  rfl

/-- The selected branch in the history carries each list, including
any old derivatives taken while the coordinates were independent. -/
theorem raws_of_solve (ok : (Stage.solveWithRaws Y B indices H.ready reg).isSome)
    (fs : Fin s → PacketFormula (d + 1) (n + q) m k) (formed : (Stage.evaluateList Y B fs).isSome) :
    H.PullsOldOn indices reg ((Stage.solveWithRaws Y B indices H.ready reg).get ok).2.2.1 fs formed :=
  Stage.selected_raws Y B indices H.ready reg ok s fs formed

/-- The selected solution, conversely, has all the data of the calculation.
Source: `04-calculus.tex:210–241,943–1105`. -/
theorem raw_of_solve (ok : (Stage.solveWithRaws Y B indices H.ready reg).isSome) :
    H.RawSolve indices reg := by
  let J := (Stage.solveWithRaws Y B indices H.ready reg).get ok
  refine ⟨J.1, J.2.1, J.2.2.1, J.comparison, fun size fs formed => H.raws_of_solve indices reg ok fs formed,
    J.2.2.2.val, (Stage.selected_ready Y B indices H.ready reg ok).1, ?_, J.2.2.2.property.2.1,
    fun i _ => (Stage.selected_calculated Y B indices H.ready reg ok).1 i,
    (Stage.selected_calculated Y B indices H.ready reg ok).2,
    Stage.selected_frame Y B indices H.ready reg ok, Stage.selected_cofinal Y B indices H.ready reg ok⟩
  have common := J.2.2.2.property.1
  exact fun i => ⟨(common.1 i).backgroundAtlas, (common.1 i).logarithm, common.2.1 i⟩

#print axioms oldList_raw
#print axioms RawSolve
#print axioms solve_of_raw
#print axioms raws_of_solve
#print axioms raw_of_solve

end Hilbert16.CleanRoom.StageHistory
