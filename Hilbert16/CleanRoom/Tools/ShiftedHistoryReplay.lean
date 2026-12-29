import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # A calculation replayed with its first ordinary inputs moved

The first `e` ordinary inputs of the anchors of every stage are moved by a
sequence of that stage, every other input of the anchors is kept. The sequence
changes only at a correction, which is replayed with its offset less the change.
Every other instruction is replayed with its own data on the moved anchors: a
store, a cut and a selection at the readings of the moved end, a move and a solve
directly. An affine
move is replayed when its linear part keeps the first `e` ordinary inputs. The
replay has the literal fields, instructions and input maps of the calculation.
Source: `05-elimination.tex:35–58,138–155,383–401,636–659`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The first `e` ordinary inputs moved by `ε`, every other input fixed. -/
def firstShift {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) : Space (n + k) :=
  Fin.append (fun i : Fin n => if i.val < e then ε i.val else 0) (fun _ : Fin k => 0)

@[simp] theorem firstShift_left {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (i : Fin n) :
    (firstShift (k := k) e ε) (Fin.castAdd k i) = if i.val < e then ε i.val else 0 := by
  simp [firstShift]

@[simp] theorem firstShift_right {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (j : Fin k) :
    (firstShift (n := n) e ε) (Fin.natAdd n j) = 0 := by
  simp [firstShift]

namespace Instruction

end Instruction

namespace Move

variable {N l K : ℕ} {c : Space N} {b' : Space l}

end Move

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d l q : ℕ} {G : FlagSignature M K} {c : Space N} {b' : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

end StageHistory

namespace StageHistory

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

end StageHistory

namespace Endpoint

variable {I I' E : Endpoint source}

end Endpoint

end Hilbert16.CleanRoom
