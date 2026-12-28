import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.ClosedBlocks
import Hilbert16.CleanRoom.Tools.ClosedGrouping
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedReplay
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # A completed prefix replayed on a closed start, read change by change

A closed start of the end of a completed prefix replays the old changes on the
partner of the start of the prefix. Each old change has a partner change, and
the operations of the two are paired at the same offsets through closed stage
comparisons. The partners are in order, the prefixes before them are paired,
and every other new change is a quiet operation of the pairing.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Two operations paired through a closed stage comparison with the same
number of names. -/
def StepPair {X D : Endpoint source} (p : Retention X D) (s : ℕ → ℕ)
    (x : Position source (X.n+X.k)) (y : Position source (D.n+D.k)) : Prop :=
  ∃ (g : Retention x.before y.before) (t : ℕ → ℕ), Closed g t ∧ g.FrontRoom ∧
    p.StepVia s x y g t ∧ x.before.d = y.before.d

/-- The changes of `C` replay those of `B` through the pairing of `p`, the old
change `i` at the new change `σ i`: the pairs of their operations at the same
offsets, the paired prefixes, and the quiet changes which are no partner. -/
def ReplayedAlong {X I E J K : Endpoint source} (p : Retention E K) (s : ℕ → ℕ) (q : Retention I J)
    (B : Segment X I E) (C : Segment X J K) (σ : ℕ → ℕ) : Prop :=
  (∀ i j, i < j → j ≤ B.changes.length → σ i < σ j) ∧
    σ B.changes.length = C.changes.length ∧
    (∀ i (hi : i < B.changes.length), ∃ hj : σ i < C.changes.length,
      LiftedReplay source (K.n-E.n) q.free B.changes[i] C.changes[σ i] ∧
      ∀ r < B.changes[i].instructions.length, ∃ x y, E.path[B.boundary i + r]? = some x ∧
        K.path[C.boundary (σ i) + r]? = some y ∧ p.StepPair s x y) ∧
    (∀ i ≤ B.changes.length, PairedPaths (LiftedReplay source (K.n-E.n) q.free) Change.Quiet
      (B.changes.take i) (C.changes.take (σ i))) ∧
    (∀ j (hj : j < C.changes.length), (∀ i < B.changes.length, σ i ≠ j) → C.changes[j].Quiet ∧
      ∃ y, K.path[C.boundary j]? = some y ∧ C.changes[j].instructions = [y.instruction] ∧
        p.quietWithNames y.instruction)

/-- The changes of `C` replay those of `B` through the pairing of `p`. -/
def ReplayedBy {X I E J K : Endpoint source} (p : Retention E K) (s : ℕ → ℕ) (q : Retention I J)
    (B : Segment X I E) (C : Segment X J K) : Prop :=
  ∃ σ : ℕ → ℕ, p.ReplayedAlong s q B C σ

/-- Blocks of a replayed list give the replay change by change. -/
theorem replayedBy_of_blocks {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {q : Retention I J} {B : Segment X I E} {C : Segment X J K}
    {xbs : List (List (Position source (E.n+E.k)))} {ybs : List (List (Position source (K.n+K.k)))}
    (hxs : E.path.drop I.path.length = xbs.flatten) (hys : K.path.drop J.path.length = ybs.flatten)
    (lx : xbs.length = B.changes.length) (ly : C.changes.length = ybs.length)
    (rp : PairedPaths (fun (cx : Change I.m I.k × List (Position source (E.n+E.k)))
          (dy : Change J.m J.k × List (Position source (K.n+K.k))) =>
          LiftedReplay source (K.n-E.n) q.free cx.1 dy.1 ∧
            cx.2.map Position.instruction = cx.1.instructions ∧
            dy.2.map Position.instruction = dy.1.instructions ∧
            List.Forall₂ (fun x y => x ∈ E.path ∧ y ∈ K.path ∧ p.StepPair s x y) cx.2 dy.2)
        (fun dy => dy.1.Quiet ∧ dy.2.map Position.instruction = dy.1.instructions ∧
          ∃ y, dy.2 = [y] ∧ (y ∈ K.path ∧ p.quietWithNames y.instruction))
        (B.changes.zip xbs) (C.changes.zip ybs)) :
    p.ReplayedBy s q B C := by
  obtain ⟨σ, mono, last, rel, pre, qu⟩ := blocks_index Position.instruction Position.instruction
    Change.instructions Change.instructions lx ly rp
  have oldLen : I.instructions.length = I.path.length := List.length_map ..
  have newLen : J.instructions.length = J.path.length := List.length_map ..
  refine ⟨σ, ?_⟩
  unfold ReplayedAlong
  refine ⟨mono, last, fun i hi => ?_, pre, fun j hj ne => ?_⟩
  · obtain ⟨hj, rc, atR⟩ := rel i hi
    refine ⟨hj, rc, fun r hr => ?_⟩
    obtain ⟨x, y, hx, hy, _, _, st⟩ := atR r hr
    refine ⟨x, y, ?_, ?_, st⟩
    · rw [← hxs, List.getElem?_drop] at hx
      rw [Segment.boundary, oldLen, Nat.add_assoc]
      exact hx
    · rw [← hys, List.getElem?_drop] at hy
      rw [Segment.boundary, newLen, Nat.add_assoc]
      exact hy
  · obtain ⟨qd, y, hy, spell, _, qy⟩ := qu j hj ne
    refine ⟨qd, y, ?_, spell, qy⟩
    rw [← hys, List.getElem?_drop] at hy
    rw [Segment.boundary, newLen]
    exact hy

/-- A completed prefix replayed on a closed start of its end: the start of the
prefix has a closed start at its partner, and the old changes are replayed
there change by change, with quiet changes between.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,793–816`. -/
theorem Closed.replayed_blocks {E K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    (here : p.FrontStage s) (pairs : ClosedPairs p s true true E.path K.path)
    {X I : Endpoint source} (B : Segment X I E) :
    ∃ (J : Endpoint source) (later : J.Earlier K) (q : Retention I J) (t : ℕ → ℕ),
      q.Closed t ∧ q.FrontRoom ∧ p.sameInsertion q ∧ p.SlotsAlong q ∧
      (∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E B.earlier (s a)) ∧
      (p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E B.earlier (p.project z)) ∧
      (p.NoQuietStores → q.NoQuietStores) ∧
      ∀ {u : ℕ → ℕ}, (B.retention.compose q).Starts (B.clock ∘ u) →
        ∃ C : Segment X J K, C.retention = B.retention.compose q ∧ C.clock = B.clock ∘ u ∧
          C.earlier = later ∧ p.ReplayedBy s q B C := by
  obtain ⟨J, later, q, t, closed, room, ins, slots, clock, maps, suffix, quiet⟩ :=
    Closed.ancestor here pairs B.earlier
  obtain ⟨xbs, ybs, hxs, hys, lx, pp⟩ := ClosedPairs.blocks (xs₀ := E.path) (ys₀ := K.path)
    (R := fun x y => x ∈ E.path ∧ y ∈ K.path ∧ p.StepPair s x y)
    (Q := fun y => y ∈ K.path ∧ p.quietWithNames y.instruction)
    (fun x hx y hy g t cl rm st nm => ⟨hx, hy, g, t, cl, rm, st, nm⟩) (fun y hy q => ⟨hy, q⟩)
    _ B.changes le_rfl (List.drop_subset _ _) (List.drop_subset _ _) suffix
    B.suffix_instructions
  obtain ⟨ds, ly, rp⟩ := replay_blocks (e := K.n-E.n) (M := J.m) (K := J.k) q.free
    Position.instruction Position.instruction
    (fun x y r => by
      obtain ⟨hx, hy, _, _, _, _, st, nm⟩ := r
      exact st.lifted hx hy later nm)
    (fun y r => r.2.quietIn r.1 later) pp
  have spelled : ∀ dy ∈ ds.zip ybs, dy.2.map Position.instruction = dy.1.instructions := by
    intro dy hdy
    rcases rp.target_mem dy hdy with qd | ⟨_, _, r⟩
    · exact qd.2.1
    · exact r.2.2.1
  have build : ds.flatMap Change.instructions = K.instructions.drop J.path.length := by
    rw [flatMap_of_zip Change.instructions Position.instruction ds ybs ly spelled, ← hys,
      Endpoint.instructions, List.map_drop]
  have expands : J.instructions ++ ds.flatMap Change.instructions = K.instructions := by
    rw [build, ← later.instructions_eq, List.take_append_drop]
  refine ⟨J, later, q, t, closed, room, ins, slots, clock, maps, quiet rfl, fun {u} start => ?_⟩
  let flags : K.m = J.m := later.current.choose
  let free : J.k = K.k := (Endpoint.inputAt_free later).choose
  exact ⟨{ retention := B.retention.compose q
           clock := B.clock ∘ u
           initial := start
           earlier := later
           sameFlag := flags.symm
           sameFree := free
           changes := ds
           expands := expands }, rfl, rfl, rfl, replayedBy_of_blocks hxs hys lx ly rp⟩

/-- The whole old list is paired with the whole replayed list. -/
theorem ReplayedBy.pairs {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}
    {q : Retention I J} {B : Segment X I E} {C : Segment X J K} (h : p.ReplayedBy s q B C) :
    PairedPaths (LiftedReplay source (K.n-E.n) q.free) Change.Quiet B.changes C.changes := by
  obtain ⟨σ, _, last, _, pre, _⟩ := h
  have whole := pre B.changes.length le_rfl
  rwa [List.take_length, last, List.take_length] at whole

#print axioms replayedBy_of_blocks
#print axioms Closed.replayed_blocks
#print axioms ReplayedBy.pairs

end Hilbert16.CleanRoom.Retention
