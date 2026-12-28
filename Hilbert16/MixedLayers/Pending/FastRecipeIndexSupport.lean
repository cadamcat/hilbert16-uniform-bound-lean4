import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastAdmissibilityDefs
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.FastChargeUnit
import Hilbert16.MixedLayers.Pending.FastTerminalIndexVanish
import Hilbert16.MixedLayers.TerminalRecipe
/-! # Charge bounds for the balanced exponential degree -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {S : MixedSpec}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- A uniform positive charge unit bounds the balanced exponential degree of every nonzero recipe term.
Source: `08-mixed.tex:1011–1022,1368–1374`. -/
theorem fastRecipe_index_supported (h : S.damped = true) (C : MixedCertificate K S) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ sign p,
      (¬ ∃ t, mixedFastRecipeNumbering t = p ∧ fastRecipeIndexAllowed S delta t) →
      (mixedFastRecipe C).coefficient sign p = fun _ _ _ => 0 := by
  obtain ⟨delta, hdelta, hleft, hright⟩ := exists_fastChargeUnit h
  refine ⟨delta, hdelta, ?_⟩
  intro sign p hunsupported
  classical
  funext xb oL oW
  dsimp [mixedFastRecipe]
  by_cases hnumber : ∃ t, mixedFastRecipeNumbering t = p
  · let t := hnumber.choose
    have hnumbering : mixedFastRecipeNumbering t = p := hnumber.choose_spec
    have hforbidden : ¬ fastRecipeIndexAllowed S delta t := by
      intro hallowed
      exact hunsupported ⟨t, hnumbering, hallowed⟩
    have hzero := fastTerminalCoefficient_eq_zero_of_index
      h delta hdelta hleft hright t hforbidden
    simp only [dif_pos hnumber]
    rw [hzero]
  · simp only [dif_neg hnumber]

end Hilbert16.MixedLayers
