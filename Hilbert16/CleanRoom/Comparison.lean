import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
/-!
# Comparing chronological calculations at common independent inputs

Positions are selected by actual structural changes. In a thickness
lift the new explicit parameter is omitted in the projection to the
center. Every other independent coordinate is retained. The comparisons
of the defining equations take place before the corresponding solve.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}

/-- Reverse Taylor polynomial in the independent transverse
coordinate, before substituting the current width.
Source: `05-elimination.tex:264–281`. -/
def PacketFormula.reverseTaylor {d : ℕ} (f : PacketFormula d n m k) (w : Fin n) :
    ℕ → PacketFormula d n m k
  | 0 => .const 0
  | j + 1 => .add (reverseTaylor f w j)
      (.mul (.mul (.const ((j.factorial : ℝ)⁻¹))
        ((PacketFormula.mul (.const (-1)) (.ordinary w)).pow j))
        ((PacketFormula.deriv w)^[j] f))

/-- Select the common independent coordinates of the two evaluations.
This includes the free scales, with no displacement of the old ones.
Source: `05-elimination.tex:241–245,319–332`. -/
structure CommonInputs (U V : Endpoint source) (extra : ℕ) where
  ordinary : Fin U.n ↪ Fin V.n
  count : V.n = U.n + extra
  base : ∀ i, V.b (ordinary i) = U.b i
  free : V.k = U.k

namespace LiftRequest

variable {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E}

end LiftRequest
end Hilbert16.CleanRoom
