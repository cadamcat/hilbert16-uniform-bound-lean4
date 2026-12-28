import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Identity normalization of formally zero residuals -/

namespace Hilbert16.Blueprint

open Elimination

/-- Both zero arrays already have no negative coefficients. -/
theorem PairedArray.IsZero.positive {m n : ℕ} {b : Space n} {A : PairedArray m n b}
    (hzero : A.IsZero) : A.IsPositive := fun sign ν _ => hzero sign ν

/-- A formally zero residual needs no division and no nonzero leading
coefficient. Its identity monomial gives the exact positive normalization.
Source: 11-counting.tex:872–879. -/
theorem RealPacketField.zero_array_identity_normalization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (P : RealPacketField Tag F n b)
    (hzero : P.core.tree.array.IsZero) :
    P.Positive ∧ ∀ x, P.value x = P.monomial 0 x * P.value x := by
  refine ⟨hzero.positive, ?_⟩
  intro x
  have hcoordinates : exponentCoordinates m (0 : Retest.FlagExponent m) = 0 := by
    simpa only [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
  simp [RealPacketField.monomial, hcoordinates]

#print axioms PairedArray.IsZero.positive
#print axioms RealPacketField.zero_array_identity_normalization

end Hilbert16.Blueprint
