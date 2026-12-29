import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
/-!
# Cap dependence of a prepared map's side demand

The side demand of a prepared map need not be determined by the request
with its join caps erased. Even the identity evaluation admits a side
demand that reads a join cap. The numerical transport remains the identity
transport on the same evaluations and source bounds.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Replace only the join caps by one positive constant. -/
def withUniformCaps (R : PacketRequest m n k b) (ε : ℝ) (hε : 0 < ε) :
    PacketRequest m n k b :=
  { R with
    maximumJoinEpsilon := fun _ => ε
    maximumJoinEpsilon_positive := fun _ => hε }

end Hilbert16.PacketCalculus.SourceDemand
