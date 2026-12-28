import Hilbert16.AdditiveA.Pending.LogAgree
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAArguments
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAEquation
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALinearSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAStateSlope
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profiles and lateral equations of neighboring anchors agree -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. By `lateral_logarithm_agree` at `x.1` and at `x.2.1`, the logarithms in
`lateralSlowProfiles` coincide (`funext i; simp only [lateralSlowProfiles]; rw [h1, h2]`).
All other functions depend on the anchor only through `lateralSlowProfiles`
(`additiveAArguments`, then `additiveAFieldValue`, `additiveAEquation`, `additiveAStateSlope`,
`additiveALinearSlope`): unfold and rewrite. -/
/-- On the polygon of the smaller anchor, the lateral profiles, field values,
equations and slopes of two neighboring anchors coincide. -/
theorem lateral_profiles_agree (G : AdditiveLateralGeometry) (S : AdditiveASpec)
    (upper : Bool) {q R R' : ℝ} (hq : G.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R')
    {x : AdditiveLateralPoint S}
    (h1 : x.1 ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (h2 : x.2.1 ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    lateralSlowProfiles G S.slow upper q R x = lateralSlowProfiles G S.slow upper q R' x ∧
    additiveAFieldValue G S upper q R x = additiveAFieldValue G S upper q R' x ∧
    additiveAEquation G S upper q R x = additiveAEquation G S upper q R' x ∧
    additiveAStateSlope G S upper q R x = additiveAStateSlope G S upper q R' x ∧
    additiveALinearSlope G S upper q R x = additiveALinearSlope G S upper q R' x := by
  have hlog₁ : G.logarithm upper q R x.1 = G.logarithm upper q R' x.1 :=
    lateral_logarithm_agree G upper hq hR hRR h1
  have hlog₂ : G.logarithm upper q R x.2.1 = G.logarithm upper q R' x.2.1 :=
    lateral_logarithm_agree G upper hq hR hRR h2
  have hprof : lateralSlowProfiles G S.slow upper q R x =
      lateralSlowProfiles G S.slow upper q R' x := by
    funext i
    simp only [lateralSlowProfiles]
    rw [hlog₂, hlog₁]
  have hslow :
      (fun i => lateralSlowProfiles G S.slow upper q R x (Fin.castAdd 1 i)) =
        (fun i => lateralSlowProfiles G S.slow upper q R' x (Fin.castAdd 1 i)) := by
    funext i
    exact congrFun hprof (Fin.castAdd 1 i)
  have hargs (v : ℂ) : additiveAArguments G S upper q R x v =
      additiveAArguments G S upper q R' x v := by
    unfold additiveAArguments
    rw [hslow]
  have hfield : additiveAFieldValue G S upper q R x =
      additiveAFieldValue G S upper q R' x := by
    funext v
    change S.field.value (additiveAArguments G S upper q R x v) =
      S.field.value (additiveAArguments G S upper q R' x v)
    rw [hargs v]
  have hequation : additiveAEquation G S upper q R x =
      additiveAEquation G S upper q R' x := by
    funext v
    simp only [additiveAEquation]
    rw [hprof, hfield]
  have hstate : additiveAStateSlope G S upper q R x =
      additiveAStateSlope G S upper q R' x := by
    change deriv (additiveAFieldValue G S upper q R x) =
      deriv (additiveAFieldValue G S upper q R' x)
    exact congrArg deriv hfield
  have hlinear : additiveALinearSlope G S upper q R x =
      additiveALinearSlope G S upper q R' x := by
    funext v
    simp only [additiveALinearSlope]
    rw [hprof, hstate]
  exact ⟨hprof, hfield, hequation, hstate, hlinear⟩

end Hilbert16.AdditiveA
