import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Openness of the one-rate complex boxes
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. The box is the intersection of three preimages under the
continuous projections `x ↦ x.1`, `x ↦ x.2.1`, `x ↦ x.2.2`: the time slice
`⋃ t ∈ Icc 0 1, Metric.ball (t : ℂ) timeRadius` is a union of open balls
(`isOpen_biUnion`, `Metric.isOpen_ball`, `dist_eq_norm`), and the other two are
open balls about `(stateCenter : ℂ)` and `complexify parameterCenter`. -/
/-- The one-rate complex boxes are open. -/
theorem oneRateBox_isOpen {p : ℕ} (stateCenter : ℝ) (parameterCenter : Space p)
    (timeRadius stateRadius parameterRadius : ℝ) :
    IsOpen (oneRateBox stateCenter parameterCenter timeRadius stateRadius parameterRadius) := by
  let timeSlice : Set ℂ :=
    ⋃ t : {r : ℝ // r ∈ Icc (0 : ℝ) 1}, Metric.ball (t.val : ℂ) timeRadius
  have hTimeOpen : IsOpen timeSlice :=
    isOpen_iUnion fun _ => Metric.isOpen_ball
  have hTimeEq : timeSlice =
      {s : ℂ | ∃ t ∈ Icc (0 : ℝ) 1, ‖s - (t : ℂ)‖ < timeRadius} := by
    ext s
    simp only [timeSlice, mem_iUnion]
    constructor
    · rintro ⟨t, hs⟩
      refine ⟨t.val, t.property, ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hs
    · rintro ⟨t, ht, hs⟩
      refine ⟨⟨t, ht⟩, ?_⟩
      simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hStateOpen : IsOpen (Metric.ball (stateCenter : ℂ) stateRadius) :=
    Metric.isOpen_ball
  have hParameterOpen : IsOpen (Metric.ball (complexify parameterCenter) parameterRadius) :=
    Metric.isOpen_ball
  have hBoxEq :
      oneRateBox stateCenter parameterCenter timeRadius stateRadius parameterRadius =
        (Prod.fst : OneRatePoint p → ℂ) ⁻¹' timeSlice ∩
          (Prod.fst ∘ Prod.snd : OneRatePoint p → ℂ) ⁻¹'
              Metric.ball (stateCenter : ℂ) stateRadius ∩
            (Prod.snd ∘ Prod.snd : OneRatePoint p → ComplexSpace p) ⁻¹'
              Metric.ball (complexify parameterCenter) parameterRadius := by
    ext x
    simp [oneRateBox, hTimeEq, Metric.mem_ball, dist_eq_norm, and_assoc, Function.comp_def]
  rw [hBoxEq]
  exact ((hTimeOpen.preimage continuous_fst).inter
    (hStateOpen.preimage (continuous_fst.comp continuous_snd))).inter
      (hParameterOpen.preimage (continuous_snd.comp continuous_snd))

end Hilbert16.OneRateLayers
