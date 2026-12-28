import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
/-! # A strict closed pairing read as its front run and its pairs

A strict closed pairing pairs every old operation with a new one through a
closed stage comparison with the same number of names, and leaves the other
new operations quiet. Read with its front flag set, it is a front run of quiet
operations followed by such a pairing, each pair keeping its comparison.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A strict closed pairing past its front run is a pairing of its old and new
operations, each pair through its closed stage comparison, with quiet new
operations between. -/
theorem ClosedPairs.stepPairs {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {last : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairs p s false last xs ys →
      PairedPaths (p.StepPair s) (fun y => p.quietWithNames y.instruction) xs ys
  | _, _, .nil => .nil
  | _, _, .pair g t closed room _ _ step names rest =>
      .pair ⟨g, t, closed, room, step, names rfl⟩ (ClosedPairs.stepPairs rest)
  | _, _, .quiet extra _ rest => .quiet extra (ClosedPairs.stepPairs rest)

/-- A strict closed pairing read from its front: a front run of quiet new
operations and corrections, then the pairing with its closed stage comparisons. -/
theorem ClosedPairs.front_split {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {last : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairs p s true last xs ys →
      ∃ skip : ℕ, (∀ y ∈ ys.take skip, p.quietWithNames y.instruction ∨ y.instruction = .adjust) ∧
        PairedPaths (p.StepPair s) (fun y => p.quietWithNames y.instruction) xs (ys.drop skip)
  | _, _, .nil => ⟨0, by simp, .nil⟩
  | _, _, .pair g t closed room _ _ step names rest =>
      ⟨0, by simp, by simpa using
        (PairedPaths.pair ⟨g, t, closed, room, step, names rfl⟩ (ClosedPairs.stepPairs rest) :
          PairedPaths (p.StepPair s) (fun y => p.quietWithNames y.instruction) _ _)⟩
  | _, _, .quiet extra _ rest => by
      obtain ⟨skip, front, pairs⟩ := ClosedPairs.front_split rest
      refine ⟨skip + 1, fun y hy => ?_, by simpa using pairs⟩
      rw [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact .inl extra
      · exact front y hy
  | _, _, .frontAdjust correction rest => by
      obtain ⟨skip, front, pairs⟩ := ClosedPairs.front_split rest
      refine ⟨skip + 1, fun y hy => ?_, by simpa using pairs⟩
      rw [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact .inr correction
      · exact front y hy

#print axioms ClosedPairs.stepPairs
#print axioms ClosedPairs.front_split

end Hilbert16.CleanRoom.Retention
