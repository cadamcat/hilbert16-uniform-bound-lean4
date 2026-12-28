import Hilbert16.TerminalModels.AnalyticRootChart
import Hilbert16.TerminalModels.MovingRootCoordinates
import Hilbert16.TerminalModels.RootLinearization
import Hilbert16.TerminalModels.StateEuler
/-! # Exact linearization in the original moving-root coordinates -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

variable {n : ℕ}

theorem state_fderiv_comp (f : (Fin n → ℝ) → ℝ)
    (T : (Fin n → ℝ) → (Fin n → ℝ)) (j : Fin n) (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ f (T x)) (hT : DifferentiableAt ℝ T x)
    (he : fderiv ℝ T x (Pi.single j 1) = Pi.single j 1) :
    fderiv ℝ (fun z => f (T z)) x (Pi.single j 1) =
      fderiv ℝ f (T x) (Pi.single j 1) := by
  have hd : HasFDerivAt (fun z => f (T z))
      ((fderiv ℝ f (T x)).comp (fderiv ℝ T x)) x :=
    hf.hasFDerivAt.comp x hT.hasFDerivAt
  rw [hd.fderiv]
  simp [he]

/-- The linearizer is pulled back to the original independent slots of the
actual field. Its rate is the actual state derivative at the actual moving
root, and its state derivative is one on that root chart.
Source: 10-terminal.tex:199–218. -/
theorem analytic_moving_root_linearization (f : (Fin n → ℝ) → ℝ)
    (j : Fin n) (c : Fin n → ℝ) (hf : AnalyticAt ℝ f c) (hfc : f c = 0)
    (hsimple : fderiv ℝ f c (Pi.single j 1) ≠ 0) :
    ∃ root ψ : (Fin n → ℝ) → ℝ,
      AnalyticAt ℝ root c ∧ AnalyticAt ℝ ψ c ∧ root c = c j ∧
      (∀ x, root (zeroState j x) = root x) ∧
      (∀ x, ψ x = 0 ↔ x j = root x) ∧
      ∀ᶠ x in 𝓝 c,
        f (Function.update x j (root x)) = 0 ∧
        fderiv ℝ ψ x (Pi.single j 1) * f x =
          fderiv ℝ f (Function.update x j (root x)) (Pi.single j 1) * ψ x ∧
        fderiv ℝ ψ x (Pi.single j 1) ≠ 0 ∧
        (x j = root x → fderiv ℝ ψ x (Pi.single j 1) = 1) := by
  obtain ⟨root, hr, hrc, hignore, hroot⟩ := analytic_moving_root f j c hf hfc hsimple
  let T := rootTranslate j root c
  let S := rootUntranslate j root c
  let F := fun y => f (T y)
  have hT0 : T 0 = c := rootTranslate_zero j root c hrc
  have hSc : S c = 0 := rootUntranslate_center j root c hrc
  have hT : AnalyticAt ℝ T 0 := analyticAt_rootTranslate j root c hr
  have hS : AnalyticAt ℝ S c := analyticAt_rootUntranslate j root c hr
  have hF : AnalyticAt ℝ F 0 := by
    apply AnalyticAt.comp (g := f) (f := T)
    · simpa only [hT0] using hf
    · exact hT
  have ht : Tendsto T (𝓝 0) (𝓝 c) := by
    simpa only [hT0] using hT.continuousAt.tendsto
  have hs : Tendsto S (𝓝 c) (𝓝 0) := by
    simpa only [hSc] using hS.continuousAt.tendsto
  have harg : Tendsto (fun y : Fin n → ℝ => c + y) (𝓝 0) (𝓝 c) := by
    have ha : AnalyticAt ℝ (fun y : Fin n → ℝ => c + y) 0 :=
      analyticAt_const.add analyticAt_id
    simpa only [add_zero] using ha.continuousAt.tendsto
  have hFzero : ∀ᶠ y in 𝓝 0, F (zeroState j y) = 0 := by
    filter_upwards [harg.eventually hroot] with y hy
    change f (rootTranslate j root c (zeroState j y)) = 0
    rw [rootTranslate_zero_slice j root hignore]
    exact hy.1
  have hFstate : ∀ᶠ y in 𝓝 0,
      fderiv ℝ F y (Pi.single j 1) = fderiv ℝ f (T y) (Pi.single j 1) := by
    filter_upwards [harg.eventually hr.eventually_analyticAt,
      ht.eventually hf.eventually_analyticAt, hT.eventually_analyticAt] with y hry hfy hTy
    exact state_fderiv_comp f T j y hfy.differentiableAt hTy.differentiableAt
      (rootTranslate_fderiv j root hignore c y hry.differentiableAt).2
  have hFsimple : fderiv ℝ F 0 (Pi.single j 1) ≠ 0 := by
    rw [hFstate.self_of_nhds, hT0]
    exact hsimple
  obtain ⟨ψ₀, hψ₀, hψzero, hlinear⟩ := analytic_root_linearization F j hF hFzero hFsimple
  let ψ := fun x => ψ₀ (S x)
  have hψ : AnalyticAt ℝ ψ c := by
    apply AnalyticAt.comp (g := ψ₀) (f := S)
    · simpa only [hSc] using hψ₀
    · exact hS
  have hψstate : ∀ᶠ x in 𝓝 c,
      fderiv ℝ ψ x (Pi.single j 1) = fderiv ℝ ψ₀ (S x) (Pi.single j 1) := by
    filter_upwards [hr.eventually_analyticAt, hS.eventually_analyticAt,
      hs.eventually hψ₀.eventually_analyticAt] with x hrx hSx hψx
    exact state_fderiv_comp ψ₀ S j x hψx.differentiableAt hSx.differentiableAt
      (rootUntranslate_fderiv j root hignore c x hrx.differentiableAt).2
  have hSstate (x : Fin n → ℝ) : S x j = x j - root x := by
    dsimp [S, rootUntranslate]
    simp
  have hzero : ∀ x, ψ x = 0 ↔ x j = root x := by
    intro x
    change ψ₀ (S x) = 0 ↔ x j = root x
    rw [hψzero, hSstate, sub_eq_zero]
  have hzs : Tendsto (fun x => zeroState j (S x)) (𝓝 c) (𝓝 0) := by
    have hz : Tendsto (zeroState (𝕜 := ℝ) j) (𝓝 0) (𝓝 0) := by
      simpa [zeroState] using (continuous_zeroState (𝕜 := ℝ) j).continuousAt.tendsto (x := 0)
    exact hz.comp hs
  refine ⟨root, ψ, hr, hψ, hrc, hignore, hzero, ?_⟩
  filter_upwards [hroot, hψstate, hs.eventually hlinear, hzs.eventually hFstate]
    with x hrootx hdx hlinx hratex
  have hFval : F (S x) = f x := by
    change f (rootTranslate j root c (rootUntranslate j root c x)) = f x
    rw [rootTranslate_untranslate j root hignore]
  have hrate : fderiv ℝ F (zeroState j (S x)) (Pi.single j 1) =
      fderiv ℝ f (Function.update x j (root x)) (Pi.single j 1) := by
    rw [hratex]
    change fderiv ℝ f (rootTranslate j root c (zeroState j (rootUntranslate j root c x)))
      (Pi.single j 1) = _
    rw [rootTranslate_zero_inverse_slice j root hignore]
  refine ⟨hrootx.1, ?_, ?_, ?_⟩
  · rw [hdx]
    change fderiv ℝ ψ₀ (S x) (Pi.single j 1) * f x =
      fderiv ℝ f (Function.update x j (root x)) (Pi.single j 1) * ψ₀ (S x)
    simpa only [hFval, hrate] using hlinx.1
  · rw [hdx]
    exact hlinx.2.1
  · intro hxroot
    rw [hdx]
    exact hlinx.2.2 (by rw [hSstate, hxroot, sub_self])

#print axioms analytic_moving_root_linearization

end Hilbert16.TerminalModels
