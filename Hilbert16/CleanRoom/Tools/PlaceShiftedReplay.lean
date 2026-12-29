import Hilbert16.CleanRoom.Tools.ShiftedHistoryReplay
/-! # A calculation replayed with its first ordinary inputs and some free inputs moved

As the replay with the first ordinary inputs moved, the shift of every stage now
also moves free inputs: the free input at position `j` by the entry `e + j` of
the sequence of the stage. Moves, solves, stores, cuts and selections carry the
free part as they are, since they keep the free inputs. A correction is replayed
with its offset less the change, which must leave the original free inputs.
Source: `05-elimination.tex:35–58,84–98,138–155,383–401,636–659`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The first `e` ordinary inputs moved by the first entries of `ε`, and the free
input at position `j` by the entry `e + j`. -/
def placeShift {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) : Space (n + k) :=
  Fin.append (fun i : Fin n => if i.val < e then ε i.val else 0) (fun j : Fin k => ε (e + j.val))

@[simp] theorem placeShift_left {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (i : Fin n) :
    (placeShift (k := k) e ε) (Fin.castAdd k i) = if i.val < e then ε i.val else 0 := by
  simp [placeShift]

@[simp] theorem placeShift_right {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (j : Fin k) :
    (placeShift (n := n) e ε) (Fin.natAdd n j) = ε (e + j.val) := by
  simp [placeShift]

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
