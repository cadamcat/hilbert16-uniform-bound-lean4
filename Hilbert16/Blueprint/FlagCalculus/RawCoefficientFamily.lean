import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Original raw families for finite coefficient formulas

A finite Taylor coefficient uses the original tree and smooth local raw
functions. This common projection applies to full packets and later tails
without adding a central holomorphic function to a smooth tail.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Exactly the original data read by a finite raw Taylor formula. -/
structure RawCoefficientFamily (Tag : Type) (m n k : ℕ) (b : Space n) where
  tree : PacketTree m n b
  raw : Bool → PacketLabel m → LiftedFunction Tag (n + k)

def PacketAtlas.coefficientFamily (C : PacketAtlas Tag F n b) : RawCoefficientFamily Tag m n k b :=
  ⟨C.tree, C.raw⟩

def LaterTailAtlas.coefficientFamily {start : Fin (m + 1)}
    (V : LaterTailAtlas Tag F n b start) : RawCoefficientFamily Tag m n k b :=
  ⟨V.tree, V.raw⟩

#print axioms PacketAtlas.coefficientFamily
#print axioms LaterTailAtlas.coefficientFamily

end Hilbert16.Blueprint
