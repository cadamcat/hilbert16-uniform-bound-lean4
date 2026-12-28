import Hilbert16.AdditiveA.NeighborDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveAParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralPoint
import Hilbert16.Blueprint.PrimitiveModels
/-! # The fiber change along a curve of states -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open Filter in
private theorem comp_hasDerivAt_aux {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {g : E → ℂ} {g' : E →L[ℂ] ℂ} {f : ℂ → E}
    {f' : E} {x : ℂ} (hg : HasFDerivAt g g' (f x)) (hf : HasDerivAt f f' x) :
    HasDerivAt (g ∘ f) (g' f') x := by
  have hfF : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ f') x := hf.hasFDerivAt
  have hfPair : HasFDerivAtFilter f (ContinuousLinearMap.toSpanSingleton ℂ f')
      (𝓝 x ×ˢ pure x) := hfF.hasFDerivAtFilter le_rfl
  have hgPair : HasFDerivAtFilter g g' (𝓝 (f x) ×ˢ pure (f x)) :=
    hg.hasFDerivAtFilter le_rfl
  have hmap : Tendsto (Prod.map f f) (𝓝 x ×ˢ pure x) (𝓝 (f x) ×ˢ pure (f x)) :=
    hfF.continuousAt.tendsto.prodMap (tendsto_pure_pure ..)
  have hcomp : HasFDerivAtFilter (g ∘ f)
      (g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f'))
      (𝓝 x ×ˢ pure x) := by
    refine .of_isLittleOTVS <| calc
      (fun p ↦ (g ∘ f) p.1 - (g ∘ f) p.2 -
          (g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f')) (p.1 - p.2))
        = fun p ↦ (g (f p.1) - g (f p.2) - g' (f p.1 - f p.2)) +
            g' (f p.1 - f p.2 - ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)) := by
          ext p
          simp
      _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := .add ?_ ?_
    case _ =>
      calc
        (fun p ↦ g (f p.1) - g (f p.2) - g' (f p.1 - f p.2))
            =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ f p.1 - f p.2) :=
          hgPair.isLittleOTVS.comp_tendsto hmap
        _ =O[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := hfPair.isBigOTVS_sub
    case _ =>
      calc
        (fun p ↦ g' (f p.1 - f p.2 -
          ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)))
            =O[ℂ; 𝓝 x ×ˢ pure x]
              (fun p ↦ f p.1 - f p.2 -
                ContinuousLinearMap.toSpanSingleton ℂ f' (p.1 - p.2)) :=
          g'.isBigOTVS_comp
        _ =o[ℂ; 𝓝 x ×ˢ pure x] (fun p ↦ p.1 - p.2) := hfPair.isLittleOTVS
  change HasFDerivAtFilter (g ∘ f)
    (ContinuousLinearMap.toSpanSingleton ℂ (g' f'))
    (𝓝 x ×ˢ pure x)
  have hderiv : ContinuousLinearMap.toSpanSingleton ℂ (g' f') =
      g'.comp (ContinuousLinearMap.toSpanSingleton ℂ f') := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  rw [hderiv]
  exact hcomp

/- Proof sketch. `H y = L.transform upper q R y.1 y.2` is analytic at
`y₀ = ((z, ζ, a), c ζ)` (`L.transform_analytic`), so it has a Fréchet derivative `H'`.
The curve `ξ ↦ ((z, ξ, a), c ξ)` has derivative `((0, 1, 0), c')`
(`HasDerivAt.prod`, constants, `hasDerivAt_id`); `HasFDerivAt.comp_hasDerivAt` gives the
derivative `H' ((0,1,0), c')`. By linearity it is `H' ((0,1,0),0) + c' • H' ((0,0,0),1)`,
and these two are the partial derivatives `deriv (fun w => H ((z,w,a), c ζ)) ζ` and
`deriv (fun u => H ((z,ζ,a), u)) (c ζ)` (same chain rule with the curves `w ↦ ((z,w,a), c ζ)`
and `u ↦ ((z,ζ,a), u)`, then `HasDerivAt.deriv`). -/
/-- Chain rule for the fiber change along a holomorphic curve of states. -/
theorem transform_curve_hasDerivAt {S : AdditiveASpec} (L : AdditiveALateralLinearization S)
    {upper : Bool} {q R : ℝ} (hq : L.geometry.threshold < q) (hR : 4 * q < R)
    {z ζ c' : ℂ} {a : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)} {c : ℂ → ℂ}
    (hx : (z, ζ, a) ∈
      additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R)
    (hc : ‖c ζ‖ < L.stateRadius) (hcd : HasDerivAt c c' ζ) :
    HasDerivAt (fun ξ => L.transform upper q R (z, ξ, a) (c ξ))
      (deriv (fun w => L.transform upper q R (z, w, a) (c ζ)) ζ +
        deriv (L.transform upper q R (z, ζ, a)) (c ζ) * c') ζ := by
  let H : AdditiveLateralPoint S × ℂ → ℂ := fun y =>
    L.transform upper q R y.1 y.2
  have hmem : ((z, ζ, a), c ζ) ∈
      {y : AdditiveLateralPoint S × ℂ | y.1 ∈
        additiveAParameterDomain L.geometry S L.profileRadius L.parameterRadius upper q R ∧
          ‖y.2‖ < L.stateRadius} := ⟨hx, hc⟩
  have hH : HasFDerivAt H (fderiv ℂ H ((z, ζ, a), c ζ)) ((z, ζ, a), c ζ) := by
    exact ((L.transform_analytic upper q R hq hR) ((z, ζ, a), c ζ) hmem).differentiableAt.hasFDerivAt
  let dH := fderiv ℂ H ((z, ζ, a), c ζ)
  have hparam : HasDerivAt (fun ξ : ℂ => (z, ξ, a)) (0, 1, 0) ζ :=
    (hasDerivAt_const ζ z).prodMk
      ((hasDerivAt_id ζ).prodMk (hasDerivAt_const ζ a))
  have hcurve : HasDerivAt (fun ξ : ℂ => ((z, ξ, a), c ξ)) ((0, 1, 0), c') ζ :=
    hparam.prodMk hcd
  have hfirstCurve : HasDerivAt (fun w : ℂ => ((z, w, a), c ζ)) ((0, 1, 0), 0) ζ :=
    hparam.prodMk (hasDerivAt_const ζ (c ζ))
  have hsecondCurve : HasDerivAt (fun u : ℂ => ((z, ζ, a), u)) ((0, 0, 0), 1) (c ζ) :=
    (hasDerivAt_const (c ζ) (z, ζ, a)).prodMk (hasDerivAt_id (c ζ))
  have htotal := comp_hasDerivAt_aux (g := H)
    (f := fun ξ : ℂ => ((z, ξ, a), c ξ)) (x := ζ) hH hcurve
  have hfirst := comp_hasDerivAt_aux (g := H)
    (f := fun w : ℂ => ((z, w, a), c ζ)) (x := ζ) hH hfirstCurve
  have hsecond := comp_hasDerivAt_aux (g := H)
    (f := fun u : ℂ => ((z, ζ, a), u)) (x := c ζ) hH hsecondCurve
  have htotalD : deriv (fun ξ : ℂ => L.transform upper q R (z, ξ, a) (c ξ)) ζ =
      dH ((0, 1, 0), c') := by
    simpa [H, Function.comp_def] using htotal.deriv
  have hfirstD : deriv (fun w : ℂ => L.transform upper q R (z, w, a) (c ζ)) ζ =
      dH ((0, 1, 0), 0) := by
    simpa [H, Function.comp_def] using hfirst.deriv
  have hsecondD : deriv (L.transform upper q R (z, ζ, a)) (c ζ) =
      dH ((0, 0, 0), 1) := by
    simpa [H, Function.comp_def] using hsecond.deriv
  have hlinear : dH ((0, 1, 0), c') =
      dH ((0, 1, 0), 0) + c' * dH ((0, 0, 0), 1) := by
    have hv : (((0, 1, 0), c') : AdditiveLateralPoint S × ℂ) =
        ((0, 1, 0), 0) + c' • ((0, 0, 0), 1) := by
      ext <;> simp
    calc
      dH ((0, 1, 0), c') =
          dH (((0, 1, 0), 0) + c' • ((0, 0, 0), 1)) := by rw [hv]
      _ = dH ((0, 1, 0), 0) + c' • dH ((0, 0, 0), 1) := by rw [map_add, map_smul]
      _ = dH ((0, 1, 0), 0) + c' * dH ((0, 0, 0), 1) := by simp
  have hsum : deriv (fun ξ : ℂ => L.transform upper q R (z, ξ, a) (c ξ)) ζ =
      deriv (fun w : ℂ => L.transform upper q R (z, w, a) (c ζ)) ζ +
        deriv (L.transform upper q R (z, ζ, a)) (c ζ) * c' := by
    calc
      _ = dH ((0, 1, 0), c') := htotalD
      _ = dH ((0, 1, 0), 0) + c' * dH ((0, 0, 0), 1) := hlinear
      _ = _ := by rw [← hfirstD, ← hsecondD, mul_comm]
  rw [hsum.symm, htotalD]
  simpa [H, Function.comp_def] using htotal

end Hilbert16.AdditiveA
