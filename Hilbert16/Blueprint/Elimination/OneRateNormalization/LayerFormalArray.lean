import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint

/-!
# `LayerFormalArray`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

abbrev LayerFormalArray (S : LayerSpec) :=
  ℕ → LayerFastIndex S → OneRatePoint S.ordinaryDimension → ℂ
