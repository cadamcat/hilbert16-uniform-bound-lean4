import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FormalGraphFixed
import Hilbert16.MixedLayers.Pending.FormalInputConstant
import Hilbert16.MixedLayers.Pending.FormalInputNormalization
import Hilbert16.MixedLayers.Pending.FormalInputSuccessor
/-! # Coefficient equations of the formal graph and normalized input -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The concrete inverse-slope recurrences solve the graph and input coefficient equations.
Source: `08-mixed.tex:836–870,1084–1110`. -/
theorem fastFormalRecurrenceIdentities (S : MixedSpec) (O : FastFormalOperatorBounds S) :
    FastFormalRecurrenceIdentities S := by
  refine ⟨fastFormalGraph_fixed S, fastFormalInput_constant_equation S O, ?_, ?_, ?_, ?_⟩
  · intro g q
    exact fastFormalInput_successor_equation S O g (fastFormalInput_constant_equation S O g) q
  · intro g
    exact (fastFormalInput_normalization S O g).1
  · intro g q
    exact (fastFormalInput_normalization S O g).2.1 q
  · intro g q
    exact (fastFormalInput_normalization S O g).2.2 q

end Hilbert16.MixedLayers
