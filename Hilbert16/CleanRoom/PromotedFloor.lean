import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationNumerics.LocalInverse
/-! # Constructing a floor by promoting its numerical values -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPromotion

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences

variable {m k n : ℕ} {F : FlagSignature m k} (A : OrdinaryFlag F n)
  (δ : NumericalWidth)

/-- Include the numerical floor among the bounded coordinates
before promotion. Source: `02-flags.tex:94–105,159–188`,
`05-elimination.tex:593–605,836–845`. -/
def withFloor := addOrdinary A δ.value 0 δ.tends_zero

variable (R : OrdinaryPromotion (withFloor A δ) (Fin.last n) true)

end Hilbert16.CleanRoom.FloorPromotion
