import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.CleanRoom.InsertedFloor
import Hilbert16.CleanRoom.Tools.AffineAddedRows
/-! A numerical scalar insertion with its conserved independent
dimension and affine ordinary background rows still recorded.
Source: `02-flags.tex:159–188`, `05-elimination.tex:836–845`. -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open scoped Topology

/-- The selected flag before separating its old ordinary slots
from the possibly new bounded residual. -/
structure RawBalancedFloor {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth) where
  extension : RetainingExtension A
  saturated : Saturated extension.flag.sequence
  free : Fin k ↪o Fin extension.freeCount
  preserves : ∀ i, extension.oldNode (F.freeNode i) = extension.signature.freeNode (free i)
  balance : extension.ordinaryCount + extension.freeCount = n + k + 1
  rows : extension.AddedAffineRows
  exponent : Space extension.scaleCount
  strict : 0 < exponentOfCoordinates extension.scaleCount exponent
  residual : Space extension.ordinaryCount →L[ℝ] ℝ
  constant : ℝ
  recovery : ∀ a, δ.value (extension.subsequence a) = Real.exp
    (-(∑ j, exponent j * extension.flag.sequence.scale a j) -
      (residual (extension.flag.ordinary a) + constant))

variable {m n k : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n) (δ : NumericalWidth)

end Hilbert16.CleanRoom.FloorPromotion
