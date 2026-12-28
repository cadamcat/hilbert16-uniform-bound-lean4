import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PolygonArgsContinuous
/-!
# Continuity of the polygon field along a continuous curve
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As in `continuousOn_layerPolygonField_comp` (ComplexPassage.lean): at `σ ∈ Icc 0 1`, the argument `((polygonPoint q j σ / q, u σ, w.2.2.2), layerFastProfile S q (polygonPoint q j σ) w)` lies in the domain of `R.field_analytic` (`htime`, `huΩ`, `hη`, `hfast`), so `R.field` is continuous at it; compose with `continuousOn_polygonArguments S j` (at `(q, w)`, `0 < q.re`) and `huc`, and multiply by the constant `polygonVelocity q j`. -/
/-- The rectified field along a polygon segment is continuous along every continuous curve of states in the state room. -/
theorem continuousOn_layerPolygonField_along {S : LayerSpec} (R : LayerRectification S)
    (j : Fin 3) {q : ℂ} (hq : 0 < q.re) {w : LayerBoundedPoint S}
    (htime : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1,
      ‖polygonPoint q j σ / q - (t : ℂ)‖ < R.timeRadius)
    (hfast : ∀ σ ∈ Icc (0 : ℝ) 1, ‖layerFastProfile S q (polygonPoint q j σ) w‖ < R.fastRadius)
    (hη : ‖w.2.2.2 - complexify S.base.parameterCenter‖ < R.parameterRadius)
    {u : ℝ → ℂ} (huc : ContinuousOn u (Icc 0 1))
    (huΩ : ∀ σ ∈ Icc (0 : ℝ) 1, ‖u σ - (S.base.stateCenter : ℂ)‖ < R.stateRadius) :
    ContinuousOn (fun σ => layerPolygonField R j (q, w) σ (u σ)) (Icc 0 1) := by
  intro σ hσ
  set p : ℂ × LayerBoundedPoint S := (q, w)
  have hΦ : ContinuousWithinAt (fun σ : ℝ => (polygonVelocity p.1 j, polygonPoint p.1 j σ / p.1,
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)) (Icc 0 1) σ := by
    have h := (continuousOn_polygonArguments S j).comp (s := Icc (0 : ℝ) 1)
      (f := fun σ : ℝ => (p, σ)) (continuous_const.prodMk continuous_id).continuousOn
      (fun σ _ => (hq : 0 < ((p, σ) : (ℂ × LayerBoundedPoint S) × ℝ).1.1.re))
    exact h σ hσ
  have hmem' : ((polygonPoint p.1 j σ / p.1, u σ, p.2.2.2.2),
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2) ∈
      {y : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) |
        y.1 ∈ rectBox R ∧ ‖y.2‖ < R.fastRadius} := ⟨⟨htime σ hσ, huΩ σ hσ, hη⟩, hfast σ hσ⟩
  have hF := (R.field_analytic _ hmem').continuousAt
  have harg : ContinuousWithinAt (fun σ : ℝ => ((polygonPoint p.1 j σ / p.1, u σ, p.2.2.2.2),
      layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)) (Icc 0 1) σ :=
    ((continuous_fst.comp continuous_snd).continuousAt.comp_continuousWithinAt hΦ |>.prodMk
      ((huc σ hσ).prodMk continuousWithinAt_const)).prodMk
      ((continuous_snd.comp continuous_snd).continuousAt.comp_continuousWithinAt hΦ)
  exact (continuous_fst.continuousAt.comp_continuousWithinAt hΦ).mul
    (ContinuousAt.comp_continuousWithinAt (g := R.field) hF harg)

end Hilbert16.OneRateLayers
