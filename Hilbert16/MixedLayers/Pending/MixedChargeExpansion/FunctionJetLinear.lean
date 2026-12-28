import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.FunctionJets
/-! # Linearity of analytic word jets on open sets -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

theorem functionJet_sub {S : MixedSpec} {d : ℕ} {K : ScalarKernel d}
    (C : MixedCertificate K S) (word : List (Fin d))
    {f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ}
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    EqOn (functionJet C word (fun z => f z - g z))
      (fun z => functionJet C word f z - functionJet C word g z) U := by
  induction word with
  | nil => intro z hz; rfl
  | cons j rest ih =>
    intro z hz
    have he : functionJet C rest (fun w => f w - g w) =ᶠ[𝓝 z]
        (fun w => functionJet C rest f w - functionJet C rest g w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih hw)
    change fderiv ℂ (functionJet C rest (fun w => f w - g w)) z _ = _
    rw [he.fderiv_eq, fderiv_fun_sub
      ((functionJet_analytic C rest f U hf) z hz).differentiableAt
      ((functionJet_analytic C rest g U hg) z hz).differentiableAt]
    rfl

theorem functionJet_sum {S : MixedSpec} {d : ℕ} {K : ScalarKernel d} {ι : Type*}
    (C : MixedCertificate K S) (word : List (Fin d)) (s : Finset ι)
    (f : ι → ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    (hf : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U) :
    EqOn (functionJet C word (fun z => ∑ i ∈ s, f i z))
      (fun z => ∑ i ∈ s, functionJet C word (f i) z) U := by
  induction word with
  | nil => intro z hz; rfl
  | cons j rest ih =>
    intro z hz
    have he : functionJet C rest (fun w => ∑ i ∈ s, f i w) =ᶠ[𝓝 z]
        (fun w => ∑ i ∈ s, functionJet C rest (f i) w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) (fun w hw => ih hw)
    change fderiv ℂ (functionJet C rest (fun w => ∑ i ∈ s, f i w)) z _ = _
    rw [he.fderiv_eq, fderiv_fun_sum
      (fun i hi => ((functionJet_analytic C rest (f i) U (hf i hi)) z hz).differentiableAt)]
    simp only [ContinuousLinearMap.sum_apply, functionJet]

end Hilbert16.MixedLayers.MixedChargeExpansion
