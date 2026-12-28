import Hilbert16.AdditiveA.Pending.LogAgree
import Hilbert16.AdditiveB.ComparisonDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.PrimitiveModels
/-! # Profiles and composition coefficients of two anchors agree on the smaller polygon -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `Hilbert16.AdditiveA.lateral_logarithm_agree G upper hq hR hRR` gives
`G.logarithm upper q R = G.logarithm upper q R'` at `x.1.1` and at `x.1.2.1` (both in the
polygon of `R`). Then `lateralSlowProfiles` agree (`funext i; simp only [lateralSlowProfiles];
rw [h₁, h₂]`), as in `Hilbert16.AdditiveA.lateral_profiles_agree`
(AdditiveA/Pending/ProfilesAgree.lean). `additiveBFieldValue` reads the anchor only through the
profiles, hence so do `additiveBFieldTaylor` and `additiveBCompositionCoefficient` (unfold and
rewrite). -/
/-- On the polygon of the smaller anchor, the lateral profiles, the field's Taylor coefficients
and every composition coefficient of two anchors `R ≤ R'` coincide.
Source: `06-additive.tex:193–213,696–726`. -/
theorem residual_anchor_agree (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool)
    {q R R' : ℝ} (hq : G.threshold < q) (hR : 4 * q < R) (hRR : R ≤ R') {x : AdditiveBPoint S}
    (h₁ : x.1.1 ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper)
    (h₂ : x.1.2.1 ∈ additivePolygon G.factor G.slope G.obstacle G.tilt q R upper) :
    lateralSlowProfiles G S.slow upper q R x.1 = lateralSlowProfiles G S.slow upper q R' x.1 ∧
      (∀ α, additiveBFieldTaylor G S upper q R x α = additiveBFieldTaylor G S upper q R' x α) ∧
      ∀ (t : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S),
        additiveBCompositionCoefficient G S upper q R t μ x =
          additiveBCompositionCoefficient G S upper q R' t μ x := by
  have hlog₁ : G.logarithm upper q R x.1.1 = G.logarithm upper q R' x.1.1 :=
    Hilbert16.AdditiveA.lateral_logarithm_agree G upper hq hR hRR h₁
  have hlog₂ : G.logarithm upper q R x.1.2.1 = G.logarithm upper q R' x.1.2.1 :=
    Hilbert16.AdditiveA.lateral_logarithm_agree G upper hq hR hRR h₂
  have hprof : lateralSlowProfiles G S.slow upper q R x.1 =
      lateralSlowProfiles G S.slow upper q R' x.1 := by
    funext i
    simp only [lateralSlowProfiles]
    rw [hlog₂, hlog₁]
  have hfastProfiles :
      (fun i => lateralSlowProfiles G S.slow upper q R x.1 (Fin.castAdd 1 i)) =
        (fun i => lateralSlowProfiles G S.slow upper q R' x.1 (Fin.castAdd 1 i)) := by
    funext i
    exact congrFun hprof (Fin.castAdd 1 i)
  have hvalue (fast : ComplexSpace (S.left.count + S.right.count)) (v : ℂ) :
      additiveBFieldValue G S upper q R x fast v =
        additiveBFieldValue G S upper q R' x fast v := by
    unfold additiveBFieldValue
    rw [hfastProfiles]
  have hinput :
      (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        additiveBFieldValue G S upper q R x
          (fun i => y (Fin.castAdd 1 i)) (x.2 + y (Fin.last _))) =
        (fun y => additiveBFieldValue G S upper q R' x
          (fun i => y (Fin.castAdd 1 i)) (x.2 + y (Fin.last _))) := by
    funext y
    exact hvalue (fun i => y (Fin.castAdd 1 i)) (x.2 + y (Fin.last _))
  have hTaylor (α : Fin (S.left.count + S.right.count + 1) → ℕ) :
      additiveBFieldTaylor G S upper q R x α =
        additiveBFieldTaylor G S upper q R' x α := by
    unfold additiveBFieldTaylor
    rw [hinput]
  have hTaylorFun : additiveBFieldTaylor G S upper q R x =
      additiveBFieldTaylor G S upper q R' x := by
    funext α
    exact hTaylor α
  have hcomposition (t : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S) :
      additiveBCompositionCoefficient G S upper q R t μ x =
        additiveBCompositionCoefficient G S upper q R' t μ x := by
    unfold additiveBCompositionCoefficient
    rw [hTaylorFun]
  exact ⟨hprof, hTaylor, hcomposition⟩

end Hilbert16.AdditiveB
