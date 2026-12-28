import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Remainder.Defs
/-!
# The remainder value is analytic
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Metric

/-
Proof sketch:
Composition. `mkArgC` is continuous linear in its three blocks (`analyticAt_pi_iff`, `Fin.addCases`),
and `argOrdC`, the last coordinate and `setStateC` are linear, so `y ↦ remBase Ξ y` is analytic at `y`
(from `hΞ`), then `y ↦ Z (remBase Ξ y)` (from `hZ`) and `y ↦ remPoint Ξ Z y`. `bbar / b` is analytic at
the point (`hbbar`, `hb`, `hbne`, `AnalyticAt.div`). For `rateEuler rt lin = Σ_j r_j X_j coordDeriv _ lin`:
`coordDeriv i lin = fun x => fderiv ℂ lin x (Pi.single i 1)` is analytic at the point by
`AnalyticAt.fderiv` (from `hlin`) and evaluation at a fixed vector; the profile coordinates are linear.
-/

private theorem analyticAt_argOrdC {k r : ℕ} (y : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (argOrdC : ComplexSpace (k + r + 1) → ComplexSpace k) y := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  dsimp only [argOrdC]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ)
    (Fin.castAdd 1 (Fin.castAdd r i))).analyticAt y

private theorem analyticAt_argProfC {k r : ℕ} (y : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (argProfC : ComplexSpace (k + r + 1) → ComplexSpace r) y := by
  refine analyticAt_pi_iff.mpr fun j => ?_
  dsimp only [argProfC]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ)
    (Fin.castAdd 1 (Fin.natAdd k j))).analyticAt y

private theorem analyticAt_lastCoord {k r : ℕ} (y : ComplexSpace (k + r + 1)) :
    AnalyticAt ℂ (fun w : ComplexSpace (k + r + 1) => w (Fin.last _)) y :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (k + r + 1) => ℂ)
    (Fin.last _)).analyticAt y

private theorem analyticAt_mkArgC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {k r : ℕ}
    {ω : E → ComplexSpace k} {X : E → ComplexSpace r} {z : E → ℂ} {x : E}
    (hω : AnalyticAt ℂ ω x) (hX : AnalyticAt ℂ X x) (hz : AnalyticAt ℂ z x) :
    AnalyticAt ℂ (fun y => mkArgC (ω y) (X y) (z y)) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun t => ?_) i
  · simp only [mkArgC, Fin.append_left]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hω) a
    · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hX) b
  · simpa only [mkArgC, Fin.append_right] using hz

private theorem analyticAt_setStateC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {k r : ℕ} {f : E → ComplexSpace (k + r + 1)} {ζ : E → ℂ} {x : E}
    (hf : AnalyticAt ℂ f x) (hζ : AnalyticAt ℂ ζ x) :
    AnalyticAt ℂ (fun y => setStateC (f y) (ζ y)) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases hi : i = Fin.last _
  · subst hi
    simpa only [setStateC, Function.update_self] using hζ
  · simp only [setStateC, Function.update_of_ne hi]
    exact (analyticAt_pi_iff.mp hf) i

private theorem analyticAt_coordDeriv {m : ℕ} {f : ComplexSpace m → ℂ} {x : ComplexSpace m}
    (hf : AnalyticAt ℂ f x) (i : Fin m) : AnalyticAt ℂ (coordDeriv i f) x := by
  let v : ComplexSpace m := Pi.single i (1 : ℂ)
  have h :=
    ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt (fderiv ℂ f x)).comp hf.fderiv
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp [coordDeriv, v, Function.comp_apply, ContinuousLinearMap.apply_apply]

private theorem analyticAt_rateEuler {k r : ℕ} (rt : Fin r → ℚ)
    {F : ComplexSpace (k + r + 1) → ℂ} {x : ComplexSpace (k + r + 1)}
    (hF : AnalyticAt ℂ F x) : AnalyticAt ℂ (rateEuler rt F) x := by
  unfold rateEuler
  rw [← Finset.sum_fn (s := Finset.univ) (g := fun j w =>
    (rt j : ℂ) * argProfC w j * coordDeriv (Fin.castAdd 1 (Fin.natAdd k j)) F w)]
  exact Finset.univ.analyticAt_sum fun j _ =>
    (analyticAt_const.mul ((analyticAt_pi_iff.mp (analyticAt_argProfC x)) j)).mul
      (analyticAt_coordDeriv hF _)

/-- The remainder value is analytic where its ingredients are. -/
theorem remValue_analyticAt {k r : ℕ} (rt : Fin r → ℚ) {b bbar lin : ComplexSpace (k + r + 1) → ℂ}
    {Ξ : ComplexSpace (k + r + 1) → ComplexSpace r} {Z : ComplexSpace (k + r + 1) → ℂ}
    {y : ComplexSpace (k + r + 1)} (hΞ : AnalyticAt ℂ Ξ y) (hZ : AnalyticAt ℂ Z (remBase Ξ y))
    (hb : AnalyticAt ℂ b (remPoint Ξ Z y)) (hbne : b (remPoint Ξ Z y) ≠ 0)
    (hbbar : AnalyticAt ℂ bbar (remPoint Ξ Z y)) (hlin : AnalyticAt ℂ lin (remPoint Ξ Z y)) :
    AnalyticAt ℂ (remValue rt b bbar lin Ξ Z) y := by
  have hBase : AnalyticAt ℂ (remBase Ξ) y := by
    unfold remBase
    exact analyticAt_mkArgC (analyticAt_argOrdC y) hΞ (analyticAt_lastCoord y)
  have hZc : AnalyticAt ℂ (Z ∘ remBase Ξ) y := hZ.comp hBase
  have hPt : AnalyticAt ℂ (remPoint Ξ Z) y := by
    unfold remPoint
    exact analyticAt_setStateC hBase hZc
  have hQuot : AnalyticAt ℂ (fun w => bbar (remPoint Ξ Z w) / b (remPoint Ξ Z w)) y :=
    (hbbar.comp hPt).div (hb.comp hPt) hbne
  have hRate : AnalyticAt ℂ (rateEuler rt lin ∘ remPoint Ξ Z) y :=
    (analyticAt_rateEuler rt hlin).comp hPt
  unfold remValue
  exact hQuot.mul hRate

end Hilbert16.BoxKernels
