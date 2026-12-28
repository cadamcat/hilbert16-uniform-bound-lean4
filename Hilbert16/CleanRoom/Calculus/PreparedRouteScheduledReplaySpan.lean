import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Complete maps of a chronological replay -/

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

variable {U W V Z : ScheduledPreparedEndpoint source}

/-- A suffix of the receiving calculation between two compared
pairs. The physical inputs and passive records are read through
the complete map of that suffix. Each independent comparison at
the beginning propagates to the end at the requested accuracy.
Source: `05-elimination.tex:233–245,254–269,319–337,387–400`. -/
structure ScheduledReplaySpan (R : ScheduledReplayPair D E) (S : ScheduledReplayPair U W)
    (extra : ℕ) (B : ℕ → ℕ) (budget requested : ℕ)
    (old : Space (U.n+U.k) → Space (D.n+D.k)) (tick : ℕ → ℕ) where
  pull : RealPacketMap E.field W.field
  clock : ℕ → ℕ
  strict : StrictMono clock
  indices : S.clock = tick ∘ clock
  initial : W.chain.initial = E.chain.initial
  index : W.chain.index = E.chain.index ∘ clock
  root : W.chain.rootMap.map = E.chain.rootMap.map ∘ pull.map
  count : W.k = E.k
  scale : W.m = E.m
  width : HEq S.width R.width
  free : HEq S.free R.free
  fixed : E.chain.FixedFreeAlong id → W.chain.FixedFreeAlong id
  maps : W.SendsBalls E pull.map clock
  node : ∀ j, (pull.oldNode j).val = j.val
  original : ∀ j, (pull.oldFree j).val = j.val
  samples : ∀ a (i : Fin E.k) (j : Fin W.k), i.val = j.val →
    W.anchors.point a (Fin.natAdd W.n j) = E.anchors.point (clock a) (Fin.natAdd E.n i)
  extra_input : ∀ x (i : Fin E.n) (j : Fin W.n), i.val = j.val → i.val < extra →
    pull.map x (Fin.castAdd E.k i) = x (Fin.castAdd W.k j)
  extra_sample : ∀ a (i : Fin E.n) (j : Fin W.n), i.val = j.val → i.val < extra →
    W.anchors.point a (Fin.castAdd W.k j) = E.anchors.point (clock a) (Fin.castAdd E.k i)
  prior : ∀ p ∈ E.path, (⟨p.before, p.instruction, p.input ∘ pull.map,
    p.index ∘ clock, p.strict.comp strict⟩ : ScheduledPreparedPosition source (W.n + W.k)) ∈ W.path
  charges : ∀ start, ChargedSince E start R.width → ChargedSince W start S.width
  transfer : ∀ f g, R.Outputs B budget f g → S.Outputs B requested (f ∘ old) (g ∘ pull.map)

namespace ScheduledReplaySpan

variable {R : ScheduledReplayPair D E} {S : ScheduledReplayPair U W} {J : ScheduledReplayPair V Z}
  {extra budget middle requested : ℕ} {B : ℕ → ℕ}
  {old : Space (U.n+U.k) → Space (D.n+D.k)} {tick : ℕ → ℕ}
  {old' : Space (V.n+V.k) → Space (U.n+U.k)} {tick' : ℕ → ℕ}

def refl (R : ScheduledReplayPair D E) (extra : ℕ) (B : ℕ → ℕ) (budget : ℕ) :
    ScheduledReplaySpan R R extra B budget budget id R.clock where
  pull := (AnchoredPacketMap.identity E.field E.anchors).toRealPacketMap
  clock := id
  strict := strictMono_id
  indices := rfl
  initial := rfl
  index := rfl
  root := rfl
  count := rfl
  scale := rfl
  width := HEq.rfl
  free := HEq.rfl
  fixed := id
  maps := fun ε pos => ⟨ε, pos, Eventually.of_forall fun _ _ h => h⟩
  node := fun _ => rfl
  original := fun _ => rfl
  samples := by rintro a i j eq; obtain rfl := Fin.ext eq; rfl
  extra_input := by rintro x i j eq _; obtain rfl := Fin.ext eq; rfl
  extra_sample := by rintro a i j eq _; obtain rfl := Fin.ext eq; rfl
  prior := fun _ h => h
  charges := fun _ h => h
  transfer := fun _ _ h => h

def comp (P : ScheduledReplaySpan R S extra B budget middle old tick)
    (Q : ScheduledReplaySpan S J extra B middle requested old' (tick' ∘ P.clock))
    (size : extra ≤ W.n) :
    ScheduledReplaySpan R J extra B budget requested (old ∘ old') tick' where
  pull := P.pull.comp Q.pull
  clock := P.clock ∘ Q.clock
  strict := P.strict.comp Q.strict
  indices := Q.indices
  initial := Q.initial.trans P.initial
  index := Q.index.trans (congrArg (· ∘ Q.clock) P.index)
  root := Q.root.trans (congrArg (· ∘ Q.pull.map) P.root)
  count := Q.count.trans P.count
  scale := Q.scale.trans P.scale
  width := Q.width.trans P.width
  free := Q.free.trans P.free
  fixed := Q.fixed ∘ P.fixed
  maps := P.maps.comp Q.maps Q.strict
  node := fun j => (Q.node _).trans (P.node j)
  original := fun j => (Q.original _).trans (P.original j)
  samples := by
    intro a i j eq
    exact (Q.samples a (P.pull.oldFree i) j ((P.original i).trans eq)).trans
      (P.samples (Q.clock a) i _ (P.original i).symm)
  extra_input := by
    intro x i j eq small
    let l : Fin W.n := ⟨i.val, small.trans_le size⟩
    exact (P.extra_input (Q.pull.map x) i l rfl small).trans (Q.extra_input x l j eq small)
  extra_sample := by
    intro a i j eq small
    let l : Fin W.n := ⟨i.val, small.trans_le size⟩
    exact (Q.extra_sample a l j eq small).trans (P.extra_sample (Q.clock a) i l rfl small)
  prior := fun p hp => Q.prior _ (P.prior p hp)
  charges := fun start h => Q.charges start (P.charges start h)
  transfer := fun f g h => Q.transfer _ _ (P.transfer f g h)

#print axioms refl
#print axioms comp

end ScheduledReplaySpan


end Hilbert16.CleanRoom.Route
