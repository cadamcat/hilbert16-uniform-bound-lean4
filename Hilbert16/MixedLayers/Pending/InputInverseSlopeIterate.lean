import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

Induct on k as equality of coefficient arrays. Zero is literal. At the successor unfold inverseSlopeInputIter, apply hstep, rewrite the previous array by induction and use Function.iterate_succ_apply'. The supplied step equality is the only bridge to the canonical c recursion.
Constants: exact finite iteration at every depth, with an explicit hstep input. -/
theorem inverseSlopeInputIter_eq (S : MixedSpec)
    (hstep : ∀ (h : ℂ), h ≠ 0 → ∀ eta u p,
      inverseSlopeInputStep S h eta u p = fastInputStep S h⁻¹ eta u p)
    (k : ℕ) (h : ℂ) (hh : h ≠ 0) (eta : ComplexSpace S.ordinaryDimension) :
    inverseSlopeInputIter S k h eta = (fastInputStep S h⁻¹ eta)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext p
      simp only [inverseSlopeInputIter, Function.iterate_succ_apply']
      calc
        inverseSlopeInputStep S h eta (inverseSlopeInputIter S k h eta) p =
            fastInputStep S h⁻¹ eta (inverseSlopeInputIter S k h eta) p :=
          hstep h hh eta _ p
        _ = fastInputStep S h⁻¹ eta ((fastInputStep S h⁻¹ eta)^[k] 0) p := by rw [ih]

end Hilbert16.MixedLayers
