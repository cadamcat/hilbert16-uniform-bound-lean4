import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarriedCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparison
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSubstitutionCost
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.PrefixSupport
/-! # Negative monomial occurrences in a replayed formula -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledReplayPair

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula

variable {R : ScheduledReplayPair D E} {B : ℕ → ℕ} {budget : ℕ} {used : Set (Space D.m)}

private theorem literal {d n m k : ℕ} (i : Fin d) (δ γ : Space m)
    (h : γ ∈ ((ScheduledCarried.reciprocal i δ).formula : PacketFormula d n m k).Monomials) :
    γ = δ := by
  simpa [ScheduledCarried.formula, unitInverse, Monomials] using h

theorem Names.factor_moderate (names : R.Names used) (formation : ScheduledPreparedFormationOn source)
    (ops : R.Operands B budget used) {γ : Space D.m} (mem : γ ∈ used)
    {δ : Space E.m} (whereUsed : δ ∈ (R.powers γ).Monomials)
    (neg : exponentOfCoordinates E.m δ < 0) : E.SourceModerate δ R.width := by
  obtain ⟨v, eq⟩ := names.power γ mem
  have valid := ops.2.1 γ mem
  have bound := ops.carried_growth mem
  rw [eq] at whereUsed valid bound
  cases v with
  | slot i => exact (notMem_empty _ whereUsed).elim
  | reciprocal i μ =>
    obtain rfl := literal i μ δ whereUsed
    exact reciprocal_charge formation R.uncut R.positive neg i valid bound

/-- Substitution introduces only monomial occurrences in the
carried reciprocals. The corresponding bounds are obtained at
the new position on its own independent product.
Source: `05-elimination.tex:264–281,295–317,436–461`. -/
theorem Names.lift_moderate (names : R.Names used) (formation : ScheduledPreparedFormationOn source)
    (ops : R.Operands B budget used) (f : PacketFormula (D.d+1) D.n D.m D.k)
    (listed : f.Monomials ⊆ used) (δ : Space E.m) (mem : δ ∈ (R.lift f).Monomials)
    (neg : exponentOfCoordinates E.m δ < 0) : E.SourceModerate δ R.width := by
  unfold lift at mem
  induction f with
  | base i =>
    rw [substitute, names.agrees] at mem
    exact (notMem_empty _ mem).elim
  | ordinary | const => exact (notMem_empty _ mem).elim
  | monomial γ =>
    exact names.factor_moderate formation ops (listed (show γ ∈ ({γ} : Set _) from rfl)) mem neg
  | add f g hf hg | mul f g hf hg =>
    rcases mem with h | h
    · exact hf (fun _ hz => listed (Or.inl hz)) h
    · exact hg (fun _ hz => listed (Or.inr hz)) h
  | deriv i f h | freeDeriv i f h => exact h listed mem
  | analytic l G U args ih =>
    rw [substitute, Monomials] at mem
    obtain ⟨i, hi⟩ := mem_iUnion.mp mem
    exact ih i (fun _ hz => listed (mem_iUnion.mpr ⟨i, hz⟩)) hi

#print axioms Names.factor_moderate
#print axioms Names.lift_moderate

end Hilbert16.CleanRoom.Route.ScheduledReplayPair
