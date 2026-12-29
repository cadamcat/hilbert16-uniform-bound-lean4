import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCarry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotPhysicalRead
/-! # The next conditioned input at an earlier equation -/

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

variable {U} {δ : NumericalWidth} {C : U.Center δ} {E : ScheduledPreparedEndpoint source}
    {R : C.call.Past E} (J : R.Lift)


variable {q N : ℕ} (P₀ : V'.Past H.endpoint) (S : Rows V' q)

set_option maxHeartbeats 1000000 in
/-- The actual new hit has a smaller leading order and the
earlier equation is retained with the inverse and all its
division costs. The scalar is read on a product around this
same hit. Source: `05-elimination.tex:383–400,784–816`. -/
theorem restart {rank : ℕ} (mode : rank = p ∨ J.reduced.limit.value J.result.b ≠ 0)
    (formation : ScheduledPreparedFormationOn source)
    (uncut : H.endpoint.NoCut) (rep : P₀.Represents i) {ρ : ℕ → ℝ} (old : P₀.Ready S ρ N)
    {a b L : ℕ} (leading : ∀ᶠ j in atTop, ρ j ^ a ≤ G.factor j)
    (lifted : ∀ᶠ j in atTop, ρ (selected J j) ^ b ≤ J.actual.value j)
    (cost : ScheduledPhysicalStep J.result H.endpoint (physical J) (selected J) (ρ ∘ selected J) L) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (Q : V'.Past (J.result.selectAnchors t ht))
      (h : Fin (J.result.d+1)), Q.clock = P₀.clock ∘ selected J ∘ t ∧
        Q.Ready S (ρ ∘ selected J ∘ t) (L+N) ∧ Q.Represents h ∧
        ScheduledBelow (J.result.selectAnchors t ht) h rank := by
  obtain ⟨β, K, paid, low⟩ := old.1
  obtain ⟨M, γ, k, price, bound, read⟩ := keep_parent J formation uncut P₀.mark
    paid low leading lifted
  obtain ⟨t, ht, Q, tick, eq, ready⟩ := P₀.finish_active S old cost (index J) M price bound read
  obtain ⟨h, slot, lower⟩ := smaller_slot J mode formation
  refine ⟨t, ht, Q, h, tick, ready, ?_, lower.select t ht⟩
  have moves := (selected_moves J.result J.actual.uncut t ht).2
  refine rep.comp Q (f := physical J) ((physical_moves J uncut).comp moves) ?_ (moves.eventually slot)
  rw [eq]
  exact moves.eventually (read.mono fun _ g => g.self_of_nhds)

end Center

end ScheduledDirection

end Hilbert16.CleanRoom.Route
