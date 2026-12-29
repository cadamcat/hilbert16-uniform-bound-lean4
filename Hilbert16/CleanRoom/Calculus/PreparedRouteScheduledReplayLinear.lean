import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMoveOperands
/-! # Affine changes in the chronological replay -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCanReplay

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable (used : ∀ l : ℕ, Set (Space l))

theorem affine (formation : ScheduledPreparedFormationOn source)
    (D : ScheduledPreparedEndpoint source) {c : Space D.n} {L : Space D.n ≃L[ℝ] Space D.n}
    (old : Move.ScheduledPreparedMove (.affine D.b c L) D.slots D.anchors) :
    ScheduledCanReplay D (D.chain.move (.affine D.b c L) old).endpoint (old.scalarMap 0).map old.clock used := by
  intro B requested
  refine ⟨requested, ?_⟩
  intro E R extra t ht tick ready
  obtain ⟨c', L', new, S, ord, next, lift⟩ := ScheduledReplayPair.affine ready.names old t ht tick
  let W := (E.chain.move (.affine E.b c' L') new).endpoint
  have graph : W.GraphRecipe := by
    simp only [W, ScheduledPreparedEndpoint.GraphRecipe, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
    exact ⟨ready.graph, True.intro⟩
  have fresh (i : Fin E.n) (small : i.val < extra) : i ∉ range R.ordinary := by
    rintro ⟨j, rfl⟩
    rw [ready.shift] at small
    omega
  have point (a : ℕ) : new.regime.point a =
      affinePacketInput E.k c' E.b L'.symm (E.anchors.point (new.clock a)) :=
    congrFun new.along.choose_spec a
  refine ⟨W, S.after, ⟨⟨ready.size, ?_, graph, S.afterNames, S.operands formation ready.bounds⟩⟩, ⟨{
    pull := new.scalarMap 0
    clock := new.clock
    strict := new.strict
    indices := congrArg (· ∘ new.clock) next
    initial := rfl
    index := rfl
    root := rfl
    count := rfl
    scale := rfl
    width := HEq.rfl
    free := HEq.rfl
    fixed := fun h => E.chain.fixedFreeAlong_comp (v := id) (t := new.clock) h new.strict
    maps := ScheduledMoves.sends new R.uncut
    node := fun _ => rfl
    original := fun _ => rfl
    samples := ?_
    extra_input := ?_
    extra_sample := ?_
    prior := fun p hp => List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    charges := fun _ h =>
      h.append (E := W) (i := (Move.affine E.b c' L').instruction) (f := (new.scalarMap 0).map)
        (hs := new.strict) rfl (.unchanged rfl)
    transfer := ?_
  }⟩⟩
  · intro i
    exact (congrArg (fun σ : Fin D.n ↪ Fin E.n => (σ i).val) ord).trans (ready.shift i)
  · intro a i j eq
    change Fin E.k at j
    obtain rfl : i = j := Fin.ext eq
    exact (congrFun (point a) _).trans (affinePacketInput_free _ _ _ _ _)
  · intro x i j eq small
    change Fin E.n at j
    obtain rfl : i = j := Fin.ext eq
    exact (affinePacketInput_ordinary (k := E.k) E.b c' L' x i).trans
      (lift.fixed (packetOrdinaryInput x) i (fresh i small))
  · intro a i j eq small
    change Fin E.n at j
    obtain rfl : i = j := Fin.ext eq
    exact (congrFun (point a) _).trans
      ((affinePacketInput_ordinary (k := E.k) c' E.b L'.symm (E.anchors.point (new.clock a)) i).trans
        (lift.inverse.fixed _ i (fresh i small)))
  · intro f g prior j a le
    exact S.transfer (fW := g) (fU := f) (gW := g ∘ (new.scalarMap 0).map)
      (gU := f ∘ (old.scalarMap 0).map) (fun _ _ => rfl) (fun _ _ => rfl) (prior j a le)

end Hilbert16.CleanRoom.Route.ScheduledCanReplay
