import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotNext
/-! # The inherited numerical floor through a smaller-order request -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


open ScheduledEvenCenter.VisibleCall.Past

namespace Center

variable {U} {P₀ : V'.Past H.endpoint} {C : U.Center (alongFloor V'.width P₀.clock P₀.strict)}
    {E : ScheduledPreparedEndpoint source} {R : C.call.Past E} (J : R.Lift)

include J in
/-- In floor mode no later realization is used for the active
choice or for its conditioning. Source: `05-elimination.tex:790–816,984–1016`. -/
theorem next_floor (formation : ScheduledPreparedFormationOn source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i V'.width.value)
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor) :
    ∃ (D : ScheduledPreparedEndpoint source) (Q : V'.Past D) (h : Fin (D.d+1)),
      D.n ≤ n+1 ∧ Q.Request h V'.width.value ∧ ScheduledBelow D h p := by
  obtain ⟨a, _, paid⟩ := leading
  obtain ⟨b, _, bound⟩ := visible_width J formation
  obtain ⟨L, cost⟩ := floor_step J formation task.uncut
  refine next_request J (Or.inl rfl) formation all task (a := a) (e := b) ?_ ?_ cost
  · exact paid.mono fun _ h => h.trans_eq (abs_of_pos (Real.exp_pos _))
  · exact bound.mono fun _ h => h.trans_eq (abs_of_pos (Real.exp_pos _))

end Center

end ScheduledDirection

end Hilbert16.CleanRoom.Route
