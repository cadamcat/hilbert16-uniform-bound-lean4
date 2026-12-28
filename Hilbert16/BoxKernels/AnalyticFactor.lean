import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnalyticInverse
import Hilbert16.TerminalModels.AnalyticStateFactor
import Hilbert16.TerminalModels.StateCoordinateLinear
import Hilbert16.TerminalModels.StateEuler
/-!
# Analytic division along a transverse level

If an analytic scalar vanishes on the zero set of another analytic scalar,
and that second scalar has a nonzero partial derivative, then the first is
the product of the second by an analytic factor.
Source: 10-terminal.tex:764–831; 11-counting.tex:447–473.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels
open Filter
open scoped Topology

/-- An analytic function that vanishes where a transverse analytic scalar
vanishes is an analytic multiple of that scalar. -/
theorem analytic_factor_of_vanish_on_level {n : ℕ} (f g : Space n → ℝ) (c : Space n)
    (j : Fin n) (hf : AnalyticAt ℝ f c) (hg : AnalyticAt ℝ g c) (hgc : g c = 0)
    (hpartial : fderiv ℝ g c (Pi.single j 1) ≠ 0)
    (hvanish : ∀ᶠ x in 𝓝 c, g x = 0 → f x = 0) :
    ∃ u : Space n → ℝ, AnalyticAt ℝ u c ∧ ∀ᶠ x in 𝓝 c, f x = g x * u x := by
  let δ : Space n →L[ℝ] ℝ := fderiv ℝ g c
  let Φ : Space n → Space n := fun x => zeroStateLinear j x + g x • Pi.single j 1
  have hcoord (x : Space n) : (Φ x) j = g x := by
    simp [Φ, zeroStateLinear_apply, zeroState, Pi.single_eq_same]
  have hΦ : AnalyticAt ℝ Φ c := by
    apply AnalyticAt.add
    · exact (zeroStateLinear (𝕜 := ℝ) j).analyticAt c
    · exact hg.smul analyticAt_const
  have hderiv : HasFDerivAt Φ (stateCoordinateLinear (𝕜 := ℝ) j δ) c := by
    have hzero : HasFDerivAt (fun x : Space n => zeroStateLinear (𝕜 := ℝ) j x)
        (zeroStateLinear (𝕜 := ℝ) j) c :=
      (zeroStateLinear (𝕜 := ℝ) j).hasFDerivAt
    have hsmul : HasFDerivAt (fun x : Space n => g x • Pi.single j (1 : ℝ))
        (δ.smulRight (Pi.single j 1)) c :=
      hg.differentiableAt.hasFDerivAt.smul_const _
    have hsum := hzero.add hsmul
    have hlin : zeroStateLinear (𝕜 := ℝ) j + δ.smulRight (Pi.single j (1 : ℝ)) =
        stateCoordinateLinear (𝕜 := ℝ) j δ := by
      ext w i
      rw [stateCoordinateLinear_apply]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, zeroStateLinear_apply]
      classical
      by_cases hi : i = j
      · subst hi
        simp [zeroState, Pi.single_eq_same]
      · simp [zeroState, hi]
    exact hlin ▸ hsum
  let i := stateCoordinateEquiv (𝕜 := ℝ) j δ hpartial
  have hi : fderiv ℝ Φ c = (i : Space n →L[ℝ] Space n) := by
    rw [hderiv.fderiv]
    change stateCoordinateLinear (𝕜 := ℝ) j δ =
      (stateCoordinateEquiv (𝕜 := ℝ) j δ hpartial : Space n →L[ℝ] Space n)
    unfold stateCoordinateEquiv
    simp [ContinuousLinearEquiv.toContinuousLinearMap_equivOfInverse]
  obtain ⟨ψ, hψ, hψc, hleft, hright⟩ := analytic_inverse_at Φ c hΦ i hi
  let b : Space n := Φ c
  have hb0 : b j = 0 := by simpa [b, hgc] using hcoord c
  let F : Space n → ℝ := fun y => f (ψ (b + y))
  have hF : AnalyticAt ℝ F 0 := by
    have hshift : AnalyticAt ℝ (fun y : Space n => b + y) 0 :=
      analyticAt_const.add ((ContinuousLinearMap.id ℝ (Space n)).analyticAt 0)
    have hinnerRaw := hψ.comp_of_eq hshift (by simp [b])
    rw [Function.comp_def] at hinnerRaw
    have houter : AnalyticAt ℝ f (ψ b) := by simpa [b, hψc] using hf
    have hraw := houter.comp_of_eq hinnerRaw (by simp [b])
    rw [Function.comp_def] at hraw
    simpa [F] using hraw
  have hslice : Tendsto (fun y : Space n => b + zeroState j y) (𝓝 0) (𝓝 b) := by
    have hcont : Continuous (fun y : Space n => b + zeroStateLinear j y) :=
      continuous_const.add (zeroStateLinear j).continuous
    simpa [zeroStateLinear_apply, zeroState] using hcont.tendsto 0
  have hrightSlice := hslice.eventually hright
  have hψSlice : Tendsto (fun y : Space n => ψ (b + zeroState j y)) (𝓝 0) (𝓝 c) := by
    have hψt : Tendsto ψ (𝓝 b) (𝓝 c) := by simpa [b, hψc] using hψ.continuousAt.tendsto
    exact hψt.comp hslice
  have hvanishSlice := hψSlice.eventually hvanish
  have hFzero : ∀ᶠ y in 𝓝 0, F (zeroState j y) = 0 := by
    filter_upwards [hrightSlice, hvanishSlice] with y hyΦ hyvan
    have hgz : g (ψ (b + zeroState j y)) = 0 := by
      have hgj := hcoord (ψ (b + zeroState j y))
      rw [hyΦ] at hgj
      simpa [zeroState, hb0] using hgj.symm
    exact hyvan hgz
  obtain ⟨u0, hu0, hid, -⟩ := analytic_state_factor F j hF hFzero
  have hback : ∀ᶠ x in 𝓝 c, f x = F (Φ x - b) := by
    filter_upwards [hleft] with x hx
    simp [F, hx, b]
  have hΦ0 : Tendsto (fun x : Space n => Φ x - b) (𝓝 c) (𝓝 0) := by
    have hsub : ContinuousAt (fun x : Space n => Φ x - b) c := hΦ.continuousAt.sub continuousAt_const
    simpa [b, sub_self] using hsub.tendsto
  refine ⟨fun x => u0 (Φ x - b), ?_, ?_⟩
  · have hmap : AnalyticAt ℝ (fun x : Space n => Φ x - b) c := hΦ.sub analyticAt_const
    have hraw := hu0.comp_of_eq hmap (by simp [b])
    rw [Function.comp_def] at hraw
    simpa using hraw
  · filter_upwards [hback, hΦ0.eventually hid] with x hx hdiv
    have hlast : (Φ x - b) j = g x := by
      rw [Pi.sub_apply, hcoord x, hb0, sub_zero]
    rw [hx, hdiv, hlast]

#print axioms analytic_factor_of_vanish_on_level

end Hilbert16.BoxKernels
