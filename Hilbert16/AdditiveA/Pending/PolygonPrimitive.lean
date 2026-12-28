import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.AdditiveA.Pending.PolygonStar
import Hilbert16.AdditiveA.Pending.StarPrimitive
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
/-! # Primitives on a lateral polygon -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Apply `exists_star_primitive` with the trivial parameter space `E = ℂ`,
`V = univ`, `W` the polygon (open and star-shaped about the apex by `polygon_facts`),
`s` the apex and `f p w = f w`; the joint analyticity is `hf` composed with `Prod.snd`
(`AnalyticAt.comp`, `analyticAt_snd`). Take `F w = F₀ 0 w`. -/
/-- An analytic function on a lateral polygon has a primitive there. -/
theorem exists_polygon_primitive (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : 0 < q) (hR : 4 * q < R) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)) :
    ∃ F : ℂ → ℂ, ∀ ζ ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper,
      HasDerivAt F (f ζ) ζ := by
  let P := additivePolygon G.factor G.slope G.obstacle G.tilt q R upper
  obtain ⟨hPopen, hs, hstar, -, -⟩ := polygon_facts G upper hq hR
  have hf_joint : AnalyticOnNhd ℂ
      (fun y : ℂ × ℂ => (fun (_ : ℂ) (w : ℂ) => f w) y.1 y.2) (univ ×ˢ P) := by
    intro y hy
    exact (hf y.2 hy.2).comp analyticAt_snd
  obtain ⟨F₀, _, hderiv, _⟩ :=
    exists_star_primitive (E := ℂ) (f := fun (_ : ℂ) (w : ℂ) => f w)
      isOpen_univ hPopen hs hstar hf_joint
  refine ⟨fun ζ => F₀ 0 ζ, ?_⟩
  intro ζ hζ
  simpa using hderiv 0 (mem_univ 0) ζ hζ

end Hilbert16.AdditiveA
