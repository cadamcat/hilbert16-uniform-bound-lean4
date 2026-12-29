import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation
/-! # Formula induction on the selected scheduled chart -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation

namespace Hilbert16.CleanRoom.PacketFormula

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open private Hilbert16.CleanRoom.Route.scheduled_listed_congr from Hilbert16.CleanRoom.Calculus.ScheduledPreparedEvaluation

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {V : ServedChart (Y 0).core} {order : ℕ}

namespace ScheduledPreparedState

variable {S T U : ScheduledPreparedState Y B}

/-- A later product reads the same old fields at their retained slots
throughout its own room. Source: `04-calculus.tex:223–241,623–652`. -/
structure Retains (S T : ScheduledPreparedState Y B) where
  index : Fin (S.count + 1) → Fin (T.count + 1)
  domain : (T.fields 0).core.realDomain ⊆ (S.fields 0).core.realDomain
  values : ∀ i, EqOn (T.fields (index i)).value (S.fields i).value (T.fields 0).core.realDomain

def Retains.refl (S : ScheduledPreparedState Y B) : S.Retains S :=
  ⟨id, subset_rfl, fun _ _ _ => rfl⟩

def Retains.trans (old : S.Retains T) (new : T.Retains U) : S.Retains U :=
  ⟨new.index ∘ old.index, new.domain.trans old.domain,
    fun i _ hx => (new.values (old.index i) hx).trans (old.values i (new.domain hx))⟩

theorem Retains.read {v : Space (n + k) → ℝ} (change : S.Retains T) (i : Fin (S.count + 1))
    (old : EqOn (S.fields i).value v (S.fields 0).core.realDomain) :
    EqOn (T.fields (change.index i)).value v (T.fields 0).core.realDomain :=
  fun _ hx => (change.values i hx).trans (old (change.domain hx))

/-- The result has a selected slot in the last product of the calculation. -/
structure CalculationRead (S : ScheduledPreparedState Y B) (v : Space (n + k) → ℝ)
    extends ScheduledPreparedState.Reading Y B v where
  change : S.Retains next

def CalculationRead.after {v : Space (n + k) → ℝ} (before : S.Retains T) (out : T.CalculationRead v) :
    S.CalculationRead v :=
  ⟨out.toReading, before.trans out.change⟩

end ScheduledPreparedState

end Hilbert16.CleanRoom.PacketFormula

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination PacketFormula

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

end Hilbert16.CleanRoom.Route
