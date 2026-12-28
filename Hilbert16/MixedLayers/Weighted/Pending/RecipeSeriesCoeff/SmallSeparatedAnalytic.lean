import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.SmallBasic
/-!
# Holomorphy of the residue coefficients of the small-damping series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The slice `w ↦ Φ (w, y)` of a function holomorphic on an open set: its `j`-th derivative at `z` is the `j`-th
Fréchet derivative of `Φ` at `(z, y)` restricted to the first factor. -/
private theorem iteratedFDeriv_slice_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : ℂ × E → ℂ} {O : Set (ℂ × E)} (hO : IsOpen O) {N : WithTop ℕ∞} (hΦ : ContDiffOn ℂ N Φ O)
    {z : ℂ} {y : E} (hzy : (z, y) ∈ O) {j : ℕ} (hj : (j : WithTop ℕ∞) ≤ N) :
    iteratedFDeriv ℂ j (fun w => Φ (w, y)) z =
      (iteratedFDeriv ℂ j Φ (z, y)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℂ ℂ E) := by
  set a : ℂ × E := (0, y)
  set f : ℂ × E → ℂ := fun p => Φ (p + a)
  set S' : Set (ℂ × E) := (fun p => p + a) ⁻¹' O
  have hS' : IsOpen S' := hO.preimage (continuous_id.add continuous_const)
  have hf : ContDiffOn ℂ N f S' :=
    hΦ.comp (contDiff_id.add contDiff_const).contDiffOn (fun p hp => hp)
  set W : Set ℂ := (ContinuousLinearMap.inl ℂ ℂ E) ⁻¹' S'
  have hW : IsOpen W := hS'.preimage (ContinuousLinearMap.inl ℂ ℂ E).continuous
  have hzW : z ∈ W := by
    show (z, (0 : E)) + a ∈ O
    simpa [a] using hzy
  have hslice : (fun w => Φ (w, y)) = f ∘ (ContinuousLinearMap.inl ℂ ℂ E) := by
    funext w
    simp [f, a]
  rw [hslice, ← iteratedFDerivWithin_of_isOpen j hW hzW,
    (ContinuousLinearMap.inl ℂ ℂ E).iteratedFDerivWithin_comp_right hf hS'.uniqueDiffOn
      hW.uniqueDiffOn hzW hj, iteratedFDerivWithin_of_isOpen j hS' hzW, iteratedFDeriv_comp_add_right]
  simp [a]

/-- The `j`-th derivative in the first variable at the origin of a function holomorphic on an open set is holomorphic
in the second variable, when the origin slice lies in the set. -/
private theorem analyticAt_iteratedFDeriv_slice_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Φ : ℂ × E → ℂ} {O : Set (ℂ × E)} (hO : IsOpen O) (hΦ : AnalyticOnNhd ℂ Φ O) (j : ℕ) {y : E}
    (hy : (0, y) ∈ O) :
    AnalyticAt ℂ (fun x : E => iteratedFDeriv ℂ j Φ (0, x) (fun _ => (1, 0))) y := by
  have hD : AnalyticOnNhd ℂ (iteratedFDeriv ℂ j Φ) O := hΦ.iteratedFDeriv_of_isOpen hO j
  have hinr : AnalyticAt ℂ (fun x : E => ((0 : ℂ), x)) y :=
    (ContinuousLinearMap.inr ℂ ℂ E).analyticAt y
  have hT : AnalyticAt ℂ (fun x : E => iteratedFDeriv ℂ j Φ (0, x)) y :=
    (hD (0, y) hy).comp hinr
  have hev : AnalyticAt ℂ (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin j => ℂ × E) ℂ => T (fun _ => (1, 0)))
      (iteratedFDeriv ℂ j Φ (0, y)) :=
    (ContinuousMultilinearMap.apply ℂ (fun _ : Fin j => ℂ × E) ℂ (fun _ => (1, 0))).analyticAt _
  exact AnalyticAt.comp (f := fun x : E => iteratedFDeriv ℂ j Φ (0, x)) hev hT

/-- The residue coefficients of the small-damping series on the slow-exponential lattice are holomorphic on the
coefficient room. Source: `08-mixed.tex:691–705,737–753`. -/
theorem smallSeparatedSum_analyticOnNhd (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (ν : ℝ) (hν : 0 ≤ ν)
    (l : ℕ) (e : ℤ) (m' : ℕ) :
    AnalyticOnNhd ℂ (mixedTreeSeparatedSum (S := S) 0 ν (mixedSmallSlopeIndex S ν m') l e)
      (smallSeriesCoefficientRoom G) := by
  have hΩ : IsOpen (mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S))) :=
    I.charges.room_open
  have hF : AnalyticOnNhd ℂ (mixedSmallDampingSeries S ν l e)
      (mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S))) :=
    I.charges.analytic ν hν l e
  have hO : IsOpen (smallSeriesCoefficientRoom G) := I.normal.room_open
  have hΦ : ContDiffOn ℂ (m' : WithTop ℕ∞) (mixedSmallDampingSeries S ν l e)
      (mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S))) :=
    hF.contDiffOn hΩ.uniqueDiffOn
  have hP : AnalyticOnNhd ℂ (fun x : MixedCoefficientPoint S =>
      ((m'.factorial : ℂ))⁻¹ *
        iteratedFDeriv ℂ m' (mixedSmallDampingSeries S ν l e) (0, x) (fun _ => (1, 0)))
      (smallSeriesCoefficientRoom G) := by
    intro x hx
    have h0 : (0, x) ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
      ⟨by norm_num, hx⟩
    exact analyticAt_const.mul (analyticAt_iteratedFDeriv_slice_zero hΩ hF m' h0)
  refine AnalyticOnNhd.congr hO hP ?_
  intro x hx
  have hx' : x ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) := hx
  have h0 : (0, x) ∈ mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    ⟨by norm_num, hx'⟩
  have hc := I.charges.coefficient ν hν l e x hx' m'
  have hs : iteratedDeriv m' (fun z => mixedSmallDampingSeries S ν l e (z, x)) 0 =
      iteratedFDeriv ℂ m' (mixedSmallDampingSeries S ν l e) (0, x) (fun _ => (1, 0)) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_slice_first hΩ hΦ h0 (le_refl _)]
    simp
  dsimp only
  rw [← hc, ← hs, div_eq_inv_mul]

end Hilbert16.MixedLayers
