import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedStartCore
/-! # Closed starts whose quiet cuts stand in the front run

A closed start whose pairing, and the pairing of every stage comparison in it,
lets a quiet product cut of the new chart stand only in the front run, before
the first paired operation. Quiet selections and stores stand where a closed
start allows them. It is carried beside the closed start and forgets to it.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- An operation which is a product cut. -/
def Instruction.IsCut : Instruction → Prop
  | .narrow .. => True
  | _ => False

/-- A front operation which is not a selection is a cut. -/
theorem Instruction.isCut_of_front {i : Instruction} (hF : i.Front) (hns : i ≠ .select) : i.IsCut := by
  cases i <;> simp_all [Instruction.Front, Instruction.IsCut]

namespace Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

mutual
/-- A closed start whose quiet cuts stand in the front run, at every pair. The
new charts may hold stores in a front run of the old ones only when the flag is
up. -/
inductive ClosedFront [flag : StoreFlag] : {X D : Endpoint source} → Retention X D → (ℕ → ℕ) → (strict : Bool := true) → Prop
  | unchanged (X : Endpoint source) {strict : Bool} : ClosedFront (Retention.identity X) id strict
  | stage {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
      (here : p.FrontStageAt flag.stored s)
      (pairs : ClosedPairsFront p s true true X.path D.path strict) : ClosedFront p s strict

/-- A closed pairing whose quiet cuts stand in the front run, at every pair. -/
inductive ClosedPairsFront [flag : StoreFlag] : {X D : Endpoint source} → Retention X D → (ℕ → ℕ) → Bool → Bool →
    List (Position source (X.n+X.k)) → List (Position source (D.n+D.k)) → (strict : Bool := true) → Prop
  | nil {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool} :
      ClosedPairsFront p s front last [] [] strict
  | pair {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool}
      {x : Position source (X.n+X.k)} {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      (g : Retention x.before y.before) (t : ℕ → ℕ) (closed : ClosedFront g t strict)
      (room : g.FrontRoomAt flag.stored)
      (old : x.before.Earlier X) (new : y.before.Earlier D)
      (step : p.StepVia s x y g t) (names : strict = true → x.before.d = y.before.d)
      (rest : ClosedPairsFront p s false last xs ys strict) :
      ClosedPairsFront p s front last (x :: xs) (y :: ys) strict
  | quiet {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {front last strict : Bool}
      {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      {cutRecord : QuietCut y}
      (extra : p.quietWithNames y.instruction)
      (placed : strict = true →
        front = true ∨ (last = true ∧ xs = []) ∨ ∃ x xs', xs = x :: xs' ∧ x.instruction.Opens)
      (inFront : y.instruction.IsCut → front = true)
      (rest : ClosedPairsFront p s front last xs ys strict) :
      ClosedPairsFront p s front last xs (y :: ys) strict
  | frontAdjust {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {last strict : Bool}
      {y : Position source (D.n+D.k)}
      {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
      (correction : y.instruction = .adjust)
      (rest : ClosedPairsFront p s true last xs ys strict) :
      ClosedPairsFront p s true last xs (y :: ys) strict
end

mutual
/-- A closed start whose quiet cuts stand in front is a closed start. -/
theorem ClosedFront.toClosed {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ} {strict : Bool}
    (h : p.ClosedFront s strict) : p.Closed s strict :=
  match h with
  | .unchanged X => .unchanged X
  | .stage here pairs => .stage here (ClosedPairsFront.toPairs pairs)
  termination_by structural h

/-- A closed pairing whose quiet cuts stand in front is a closed pairing. -/
theorem ClosedPairsFront.toPairs {flag : StoreFlag} {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairsFront p s front last xs ys strict) : ClosedPairs p s front last xs ys strict :=
  match h with
  | .nil => .nil
  | .pair g t c r o n st nm rest => .pair g t (ClosedFront.toClosed c) r o n st nm (ClosedPairsFront.toPairs rest)
  | .quiet (cutRecord := r) e placed inF rest =>
    .quiet (cutRecord := r) (cutPlaced := fun hF hns _ => .inl (inF (Instruction.isCut_of_front hF hns))) e placed
      (ClosedPairsFront.toPairs rest)
  | .frontAdjust c rest => .frontAdjust c (ClosedPairsFront.toPairs rest)
  termination_by structural h
end

#print axioms ClosedFront.toClosed
#print axioms ClosedPairsFront.toPairs

end Retention

end Hilbert16.CleanRoom
