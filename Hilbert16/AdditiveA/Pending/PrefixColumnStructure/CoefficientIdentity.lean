import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ComplexExtension.StrongUnit
/-! # Identity of ordinary coefficient representatives -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/-- Restrict both analytic functions to `V`. The two real germ equalities
give eventual equality along real points near `b`. Choose a small ball
inside `V` on which this real equality holds. Apply
`Hilbert16.ComplexExtension.analytic_eq_of_real_eq` on that ball, converting
the real and complex sup norms coordinatewise, to get complex eventual
equality. Finally use
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` on `V`.
Source: `06-additive.tex:1713–1748`; `04-calculus.tex:90–109,245–277`. -/
theorem ordinaryCoefficient_eqOn_of_realGerm {n : ℕ} {b : Space n}
    {c : ComplexOrdinaryGerm b} (C : OrdinaryCoefficient n b c)
    {U V : Set (ComplexSpace n)} {f : ComplexSpace n → ℂ}
    (hVopen : IsOpen V) (hVconnected : IsPreconnected V)
    (hbV : complexify b ∈ V) (hVU : V ⊆ U) (hVC : V ⊆ C.domain)
    (hf : AnalyticOnNhd ℂ f U)
    (hfgerm : ((fun t : Space n => f (complexify t)) : Germ (𝓝 b) ℂ) = c.val) :
    EqOn C.value f V := by
  have hrealGerm :
      ((fun t : Space n => C.value (complexify t)) : Germ (𝓝 b) ℂ) =
        ((fun t : Space n => f (complexify t)) : Germ (𝓝 b) ℂ) :=
    C.coefficient_germ.trans hfgerm.symm
  have hreal : ∀ᶠ t in 𝓝 b, C.value (complexify t) = f (complexify t) :=
    Germ.coe_eq.mp hrealGerm
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hreal
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hbV)
  let r : ℝ := min ε ρ
  have hr : 0 < r := lt_min hε hρ
  have hballV : Metric.ball (complexify b) r ⊆ V :=
    (Metric.ball_subset_ball (min_le_right ε ρ)).trans hρsub
  have hCball : AnalyticOnNhd ℂ C.value (Metric.ball (complexify b) r) :=
    C.analytic.mono (hballV.trans hVC)
  have hfball : AnalyticOnNhd ℂ f (Metric.ball (complexify b) r) :=
    hf.mono (hballV.trans hVU)
  have hrealOn : ∀ x : Space n, (∀ i, ‖(x i : ℂ) - (b i : ℂ)‖ < r) →
      C.value (complexify x) = f (complexify x) := by
    intro x hx
    have hxnorm : ‖x - b‖ < r := by
      rw [← Hilbert16.ComplexExtension.norm_realIntoComplex_sub x b, pi_norm_lt_iff hr]
      intro i
      simpa [Hilbert16.ComplexExtension.realIntoComplex, Pi.sub_apply] using hx i
    exact hεsub (Metric.ball_subset_ball (min_le_left ε ρ)
      (Metric.mem_ball.mpr (by rwa [dist_eq_norm])))
  have hcomplexOn : ∀ z : ComplexSpace n, (∀ i, ‖z i - (b i : ℂ)‖ < r) →
      C.value z = f z :=
    Hilbert16.ComplexExtension.analytic_eq_of_real_eq b hr le_rfl hCball hfball hrealOn
  have hev : C.value =ᶠ[𝓝 (complexify b)] f := by
    filter_upwards [Metric.ball_mem_nhds (complexify b) hr] with z hz
    apply hcomplexOn z
    have hznorm : ‖z - complexify b‖ < r := by
      simpa [Metric.mem_ball, dist_eq_norm] using hz
    intro i
    have hi : ‖(z - complexify b) i‖ < r := (pi_norm_lt_iff hr).mp hznorm i
    simpa [complexify, Pi.sub_apply] using hi
  exact (C.analytic.mono hVC).eqOn_of_preconnected_of_eventuallyEq
    (hf.mono hVU) hVconnected hbV hev

end Hilbert16.AdditiveA
