import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Choosing the required orders before the receiving chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {U V : ScheduledPreparedEndpoint source}

/-- A replay request fixes all the powers used by the remaining
calculation and a growth bound for the old operands. For a specified
output accuracy the input accuracy is chosen before the receiving
chart, including all its corrected monomial expressions.
Source: `05-elimination.tex:264–281,307–332,387–400`. -/
def ScheduledCanReplay (D U : ScheduledPreparedEndpoint source)
    (old : Space (U.n+U.k) → Space (D.n+D.k)) (index : ℕ → ℕ)
    (used : ∀ l : ℕ, Set (Space l)) : Prop :=
  ∀ (B : ℕ → ℕ) (requested : ℕ), ∃ budget : ℕ,
    ∀ {E : ScheduledPreparedEndpoint source} (R : ScheduledReplayPair D E)
      {extra : ℕ} (t : ℕ → ℕ), StrictMono t → R.clock = index ∘ t →
      R.Ready extra B budget (used D.m) →
      ∃ (W : ScheduledPreparedEndpoint source) (S : ScheduledReplayPair U W),
        Nonempty (S.Ready extra B requested (used U.m)) ∧
        Nonempty (ScheduledReplaySpan R S extra B budget requested old t)

namespace ScheduledCanReplay

variable {old : Space (U.n+U.k) → Space (D.n+D.k)} {index : ℕ → ℕ}
  {old' : Space (V.n+V.k) → Space (U.n+U.k)} {index' : ℕ → ℕ}
  {used : ∀ l : ℕ, Set (Space l)}

theorem refl (D : ScheduledPreparedEndpoint source) (used : ∀ l : ℕ, Set (Space l)) :
    ScheduledCanReplay D D id id used := by
  intro B requested
  refine ⟨requested, ?_⟩
  intro E R extra t ht tick ready
  have eq : R.clock = t := tick
  subst t
  exact ⟨E, R, ⟨ready⟩, ⟨.refl R extra B requested⟩⟩

theorem comp (grows : StrictMono index') (h : ScheduledCanReplay D U old index used)
    (h' : ScheduledCanReplay U V old' index' used) :
    ScheduledCanReplay D V (old ∘ old') (index ∘ index') used := by
  intro B requested
  obtain ⟨middle, next⟩ := h' B requested
  obtain ⟨budget, first⟩ := h B middle
  refine ⟨budget, ?_⟩
  intro E R extra t ht tick ready
  obtain ⟨W, S, ⟨state⟩, ⟨P⟩⟩ := first R (index' ∘ t) (grows.comp ht) tick ready
  obtain ⟨Z, J, done, ⟨Q⟩⟩ := next S (t ∘ P.clock) (ht.comp P.strict) P.indices state
  exact ⟨Z, J, done, ⟨P.comp (tick' := t) Q (by rw [state.size]; omega)⟩⟩

#print axioms refl
#print axioms comp

end ScheduledCanReplay


end Hilbert16.CleanRoom.Route
