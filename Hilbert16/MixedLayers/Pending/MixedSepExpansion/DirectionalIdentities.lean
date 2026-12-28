import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Pending.MixedSepExpansion.DirectionalCauchy
/-! # Local identities for words of complex directional derivatives -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem directionalJet_congr {v : ι → E} {f g : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hfg : EqOn f g U) (word : List ι) :
    EqOn (directionalJet v word f) (directionalJet v word g) U := by
  induction word with
  | nil => exact hfg
  | cons j rest ih =>
    intro q hq
    have hh : directionalJet v rest f =ᶠ[𝓝 q] directionalJet v rest g := by
      filter_upwards [hU.mem_nhds hq] with y hy using ih hy
    exact congrArg (fun D : E →L[ℂ] ℂ => D (v j)) hh.fderiv_eq

theorem directionalJet_sub {v : ι → E} {f g : E → ℂ} {U : Set E}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (word : List ι) :
    EqOn (directionalJet v word (fun x => f x - g x))
      (fun x => directionalJet v word f x - directionalJet v word g x) U := by
  induction word with
  | nil => intro q hq; rfl
  | cons j rest ih =>
    intro q hq
    have hh : directionalJet v rest (fun x => f x - g x) =ᶠ[𝓝 q]
        (fun x => directionalJet v rest f x - directionalJet v rest g x) := by
      filter_upwards [hU.mem_nhds hq] with y hy using ih hy
    change fderiv ℂ (directionalJet v rest (fun x => f x - g x)) q (v j) = _
    rw [hh.fderiv_eq, fderiv_fun_sub
      ((directionalJet_analytic hf rest) q hq).differentiableAt
      ((directionalJet_analytic hg rest) q hq).differentiableAt]
    rfl

theorem directionalJet_eq_family {v : ι → E} {F : List ι → E → ℂ} {U : Set E}
    (hU : IsOpen U)
    (hstep : ∀ word j q, q ∈ U → fderiv ℂ (F word) q (v j) = F (j :: word) q)
    (word : List ι) : EqOn (directionalJet v word (F [])) (F word) U := by
  induction word with
  | nil => intro q hq; rfl
  | cons j rest ih =>
    intro q hq
    have hh : directionalJet v rest (F []) =ᶠ[𝓝 q] F rest := by
      filter_upwards [hU.mem_nhds hq] with y hy using ih hy
    change fderiv ℂ (directionalJet v rest (F [])) q (v j) = _
    rw [hh.fderiv_eq]
    exact hstep rest j q hq

theorem mixedComplexJet_eq_directionalJet {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}
    {G : MixedTreeCoefficients S} {c₀ : ℝ} (P : MixedComparablePassage G c₀)
    (C : MixedCertificate K S) (word : List (Fin a)) :
    mixedComplexJet P C word = directionalJet
      (fun j => mixedDirection (C.layout (Pi.single j 1))) word (Function.uncurry P.output) := by
  induction word with
  | nil => rfl
  | cons j rest ih => simp only [mixedComplexJet, directionalJet, ih]

end Hilbert16.MixedLayers.MixedSepExpansion
