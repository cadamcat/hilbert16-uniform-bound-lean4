import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
/-!
# Taylor coefficients after a diagonal scaling
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditivePrimitives
open scoped Topology

private def coordinateScaleCLM {m : ℕ} (c : Fin m → ℂ) :
    ComplexSpace m →L[ℂ] ComplexSpace m :=
  ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj i

@[simp] private theorem coordinateScaleCLM_apply {m : ℕ} (c : Fin m → ℂ)
    (X : ComplexSpace m) : coordinateScaleCLM c X = fun i => c i * X i := by
  funext i
  simp [coordinateScaleCLM]

private theorem coordinateScaleCLM_single {m : ℕ} (c : Fin m → ℂ) (i : Fin m) :
    coordinateScaleCLM c (Pi.single i 1) = c i • Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst h
    simp [coordinateScaleCLM]
  · simp [coordinateScaleCLM, h]

private def coordinateWordScale {m : ℕ} (c : Fin m → ℂ) (word : List (Fin m)) : ℂ :=
  (word.map c).prod

private theorem complexProfileJet_comp_coordinateScale {m : ℕ}
    {U V : Set (ComplexSpace m)} (hU : IsOpen U) {f : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f V) (c : Fin m → ℂ)
    (hmaps : ∀ y ∈ U, coordinateScaleCLM c y ∈ V) :
    ∀ (word : List (Fin m)) {z : ComplexSpace m}, z ∈ U →
      complexProfileJet word (fun y => f (coordinateScaleCLM c y)) z =
        coordinateWordScale c word * complexProfileJet word f (coordinateScaleCLM c z)
  | [], _, _ => by simp [coordinateWordScale, complexProfileJet]
  | i :: word, z, hz => by
      rw [complexProfileJet_cons, complexProfileJet_cons, coordDeriv]
      have heq : complexProfileJet word (fun y => f (coordinateScaleCLM c y)) =ᶠ[𝓝 z]
          fun y => coordinateWordScale c word *
            complexProfileJet word f (coordinateScaleCLM c y) := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact complexProfileJet_comp_coordinateScale hU hf c hmaps word hy
      rw [heq.fderiv_eq]
      have hd : DifferentiableAt ℂ (complexProfileJet word f) (coordinateScaleCLM c z) :=
        (Hilbert16.AdditivePrimitives.analyticOnNhd_jet hf word _ (hmaps z hz)).differentiableAt
      have hcomp : HasFDerivAt
          (fun y => complexProfileJet word f (coordinateScaleCLM c y))
          ((fderiv ℂ (complexProfileJet word f) (coordinateScaleCLM c z)).comp
            (coordinateScaleCLM c)) z :=
        hd.hasFDerivAt.comp z (coordinateScaleCLM c).hasFDerivAt
      rw [fderiv_const_mul hcomp.differentiableAt, hcomp.fderiv]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        coordinateScaleCLM_single, map_smul, smul_eq_mul, coordinateWordScale,
        List.map_cons, List.prod_cons, coordDeriv]
      ring

private theorem prod_map_flatMap_replicate {ι β : Type*} [Monoid β] (l : List ι)
    (n : ι → ℕ) (f : ι → β) :
    ((l.flatMap fun i => List.replicate (n i) i).map f).prod =
      (l.map fun i => f i ^ n i).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append,
        List.map_replicate, List.prod_replicate, List.map_cons]
      rw [ih, List.prod_cons]

private theorem coordinateWordScale_multiIndex {m : ℕ} (c : Fin m → ℂ)
    (α : Fin m → ℕ) :
    coordinateWordScale c ((List.finRange m).flatMap fun i => List.replicate (α i) i) =
      ∏ i, c i ^ α i := by
  classical
  change (((List.finRange m).flatMap fun i => List.replicate (α i) i).map c).prod = _
  rw [prod_map_flatMap_replicate]
  rw [Fin.prod_univ_def]

/- Proof sketch. Let `D X = fun i => c i * X i` (a continuous linear map `ContinuousLinearMap.pi fun i => c i • proj i`). By induction on the word, for `X` in the ball of radius `ρ'`: `complexProfileJet w (f ∘ D) X = (∏ over the letters i of w of c i) * complexProfileJet w f (D X)`: the step uses `fderiv (g ∘ D) X (Pi.single i 1) = fderiv g (D X) (D (Pi.single i 1)) = c i * fderiv g (D X) (Pi.single i 1)` (`fderiv_comp`, `D (Pi.single i 1) = c i • Pi.single i 1`), with eventual equality on the open ball (`Filter.EventuallyEq.fderiv_eq`) and analyticity of jets (`Hilbert16.AdditivePrimitives.analyticOnNhd_jet`). For the word `(finRange m).flatMap (fun i => replicate (α i) i)` the letter product is `∏ i, c i ^ α i` (`List.prod_flatMap`/`List.prod_replicate`). Evaluate at `X = 0` (`D 0 = 0`). -/
/-- Scaling the coordinates by `c` multiplies the Taylor coefficient of multi-index `α` by `∏ c i ^ α i`. -/
theorem multiTaylorCoefficient_comp_scale {m : ℕ} {ρ ρ' : ℝ} (hρ' : 0 < ρ')
    {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f (Metric.ball 0 ρ)) (c : Fin m → ℂ)
    (hc : ∀ X : ComplexSpace m, ‖X‖ < ρ' → ‖(fun i => c i * X i)‖ < ρ) (α : Fin m → ℕ) :
    multiTaylorCoefficient (fun X => f (fun i => c i * X i)) α =
      (∏ i, c i ^ α i) * multiTaylorCoefficient f α := by
  let D := coordinateScaleCLM c
  have hmaps : ∀ X ∈ Metric.ball (0 : ComplexSpace m) ρ', D X ∈ Metric.ball 0 ρ := by
    intro X hX
    have hX' : ‖X‖ < ρ' := by simpa using hX
    have hscaled := hc X hX'
    simpa [D, coordinateScaleCLM_apply] using hscaled
  have hword := coordinateWordScale_multiIndex c α
  have hjet : complexProfileJet ((List.finRange m).flatMap fun i => List.replicate (α i) i)
      (fun X => f (fun i => c i * X i)) 0 =
        (∏ i, c i ^ α i) *
          complexProfileJet ((List.finRange m).flatMap fun i => List.replicate (α i) i) f 0 := by
    have hcomp := complexProfileJet_comp_coordinateScale Metric.isOpen_ball hf c hmaps
      ((List.finRange m).flatMap fun i => List.replicate (α i) i)
      (z := 0) (Metric.mem_ball_self hρ')
    have hD0 : coordinateScaleCLM c (0 : ComplexSpace m) = 0 := by
      ext i
      simp [coordinateScaleCLM_apply]
    rw [hD0, hword] at hcomp
    simpa only [coordinateScaleCLM_apply] using hcomp
  unfold multiTaylorCoefficient
  rw [hjet, mul_div_assoc]

end Hilbert16.OneRateLayers
