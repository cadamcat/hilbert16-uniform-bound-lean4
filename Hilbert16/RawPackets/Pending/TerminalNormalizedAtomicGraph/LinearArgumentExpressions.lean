import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite linear combinations of independent argument expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

def terminalLinearCombination {b D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (L : Space b →L[ℝ] ℝ) (f : Fin b → TerminalExpression P) : TerminalExpression P :=
  terminalSum ((List.finRange b).map fun j => .mul (.constant (L (Pi.single j 1))) (f j))

theorem terminalLinearCombination_regular {b D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (L : Space b →L[ℝ] ℝ) (f : Fin b → TerminalExpression P) (z : Space D)
    (hf : ∀ j, (f j).RegularAt z) : (terminalLinearCombination L f).RegularAt z := by
  apply (regularAt_terminalSum _ _).mpr
  intro e he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
  exact ⟨trivial, hf j⟩

theorem terminalLinearCombination_eval {b D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (L : Space b →L[ℝ] ℝ) (f : Fin b → TerminalExpression P) (z : Space D) :
    (terminalLinearCombination L f).eval z = L (fun j => (f j).eval z) := by
  have h := terminalLinearExpression_eval L (fun j => (f j).eval z)
  simpa only [terminalLinearCombination, terminalLinearExpression, eval_terminalSum,
    List.map_map, Function.comp_def, TerminalExpression.eval] using h

def terminalAdditiveArgumentDecode (s p : ℕ) : Space (3 + (s + (1 + p))) →L[ℝ] AdditiveAArguments s p :=
  let head := firstBlockCLM 3 (s + (1 + p))
  let tail := lastBlockCLM 3 (s + (1 + p))
  let rest := (lastBlockCLM s (1 + p)).comp tail
  ((ContinuousLinearMap.proj (0 : Fin 3)).comp head).prod
    (((ContinuousLinearMap.proj (1 : Fin 3)).comp head).prod
      (((ContinuousLinearMap.proj (2 : Fin 3)).comp head).prod
        (((firstBlockCLM s (1 + p)).comp tail).prod
          (((ContinuousLinearMap.proj (0 : Fin 1)).comp ((firstBlockCLM 1 p).comp rest)).prod
            ((lastBlockCLM 1 p).comp rest)))))

theorem terminalAdditiveArgumentDecode_append {s p : ℕ} (q Q δ : ℝ) (χ : Space s) (v : ℝ) (η : Space p) :
    terminalAdditiveArgumentDecode s p (Fin.append ![q, Q, δ] (Fin.append χ (Fin.append ![v] η))) =
      (q, Q, δ, χ, v, η) := by
  simp [terminalAdditiveArgumentDecode]

end Hilbert16.RawPackets
