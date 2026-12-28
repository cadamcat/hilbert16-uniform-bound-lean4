import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionDerivative
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Positivity of the finite sum defining the derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

theorem centerSum_admissible (H : StageHistory source Y B)
    (i : Fin (d+1)) (z : Fin N) (r L q : ℕ) :
    Stage.wellFormed Y B ((PacketFormula.base i).centerSum z r L q) := by
  induction q with
  | zero => trivial
  | succ q ih =>
    exact ⟨ih, PacketFormula.admissible_pow _ (PacketFormula.admissible_iterate_deriv
      (.base i) z trivial q) _⟩

open private PacketFormula.operation_done from Hilbert16.CleanRoom.PacketFormula

private theorem centerDerivative_positive (H : StageHistory source Y B) (i : Fin (d + 1)) (z : Fin N) :
    ∀ (r : ℕ) (past : (PacketFormula.CurrentState.initial Y B).Change) {out : past.next.Execution},
      PacketFormula.interpretOn Y ((PacketFormula.deriv z)^[r] (.base i)) past.next = some out →
        (out.result past.next).Positive
  | 0, past, out, ok => by
    change (out.result past.next).core.tree.array.IsPositive
    rw [PacketFormula.base_tree_on Y past i ok]
    exact H.positive i
  | r + 1, past, _, ok => by
    rw [Function.iterate_succ_apply', PacketFormula.interpretOn] at ok
    obtain ⟨arg, hArg, finish⟩ := PacketFormula.from_bind ok
    obtain ⟨last, hLast, final⟩ := PacketFormula.from_bind finish
    cases Option.some.inj final
    obtain ⟨Q, done, rfl, _⟩ := PacketFormula.operation_done hLast
    obtain ⟨law, eq⟩ := done.2.2.2.2
    change (((arg.change.next.append Q done).result arg.change.next).core.tree.array.IsPositive)
    rw [PacketFormula.CurrentState.append_result, Calculation.Done.field_core, eq]
    exact (Calculation.selectedDerivative _ law _).positive (centerDerivative_positive H i z r past hArg)

/-- All the factors of the center sum have nonnegative formal order,
including each independently differentiated factor. -/
theorem centerSum_positive (H : StageHistory source Y B)
    (i : Fin (d+1)) (z : Fin N) (r L q : ℕ)
    (g : Space N → ℝ) (an : AnalyticAt ℝ g c)
    (_ : ∀ sign, ((Y i).core.tree.array sign).coeff 0 = realCoefficientGerm g an)
    (ok : (H.packet ((PacketFormula.base i).centerSum z r L q)).isSome) :
    ((H.packet ((PacketFormula.base i).centerSum z r L q)).get ok).Positive := by
  let S := PacketFormula.CurrentState.initial Y B
  have positive : ∀ (q : ℕ) {out : S.Execution},
      PacketFormula.interpretOn Y ((PacketFormula.base i).centerSum z r L q) S = some out →
        (out.result S).Positive := by
    intro q
    induction q with
    | zero =>
      intro out computed
      exact PacketFormula.positive_const_on Y 0 computed
    | succ q ih =>
      intro out written
      obtain ⟨left, right, hLeft, hRight, formal⟩ := PacketFormula.add_read Y written
      have posRight := PacketFormula.positive_pow_on Y B (centerDerivative_positive H i z q)
        _ left.change hRight
      exact PacketFormula.positive_of_add formal (ih hLeft) posRight
  obtain ⟨out, computed, read⟩ := Option.map_eq_some_iff.mp (Option.some_get ok).symm
  exact read ▸ positive q computed

#print axioms centerSum_positive
#print axioms centerSum_admissible

end Hilbert16.CleanRoom.StageHistory
