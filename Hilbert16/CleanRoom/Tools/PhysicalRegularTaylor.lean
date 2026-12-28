import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.NormalizedDirectionalComposite
import Hilbert16.CleanRoom.Tools.NormalizedRegularInverse
import Hilbert16.CleanRoom.Tools.NormalizedWidthDivision
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # The finite Taylor jet through the regular derivative inverse -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Function Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology ContDiff

set_option maxHeartbeats 6000000 in
/-- The nonzero top directional derivative determines the normalized
jet of the regular inverse. Combining it with the lower scalar's
normalized physical directional jet and the pure width jet yields
the finite Taylor coefficients of the actual normalized scalar.
Higher-power nondirectional errors do not affect these limits. -/
theorem normalized_regular_taylor {N : ℕ}
    (G : Space N → ℝ) (g : ℕ → ℝ → Space N) (w : ℕ → ℝ → ℝ)
    (ξ : Fin N) (σ : ℕ → ℝ) (p order accuracy : ℕ)
    (hp : 0 < p) (depth : order ≤ p) (large : p < accuracy)
    (pos : ∀ a, 0 < σ a) (decay : Tendsto σ atTop (𝓝 0))
    (wPos : ∀ a, 0 < w a 0)
    (gAn : ∀ a, AnalyticAt ℝ (g a) 0) (wAn : ∀ a, AnalyticAt ℝ (w a) 0)
    (GAn : ∀ a, AnalyticAt ℝ G (g a 0))
    (top : ℝ) (nonzero : top ≠ 0) (γ : ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (direction : ∀ q ≤ order, Tendsto (fun a =>
      ambientJet (List.replicate q ξ) G (g a 0) / σ a ^ (p-q)) atTop (𝓝 (γ q)))
    (topLimit : Tendsto (fun a => ambientJet (List.replicate p ξ) G (g a 0)) atTop (𝓝 top))
    (boundedG : ∀ᶠ a in atTop, ∀ q ≤ order, ‖iteratedFDeriv ℝ q G (g a 0)‖ ≤ K)
    (boundedF : ∀ᶠ a in atTop, ∀ q ≤ order,
      ‖iteratedFDeriv ℝ q (ambientJet (List.replicate (p-1) ξ) G) (g a 0)‖ ≤ K)
    (front : ∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedDeriv q (ambientJet (List.replicate (p-1) ξ) G ∘ g a) 0 / σ a)
        atTop (𝓝 (if q=1 then 1 else 0)))
    (other : ∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (g a) 0 ξ • Pi.single ξ 1‖ ≤ K * σ a ^ accuracy)
    (width : Tendsto (fun a => w a 0 / σ a) atTop (𝓝 1))
    (widthJets : ∀ q, 0 < q → q ≤ order → Tendsto (fun a => iteratedDeriv q (w a) 0 / σ a)
      atTop (𝓝 0)) :
    ∀ q ≤ order, Tendsto (fun a =>
      iteratedDeriv q (fun t => G (g a t) / w a t ^ p) 0) atTop (𝓝 (γ q * (top⁻¹)^q)) := by
  let F₀ := ambientJet (List.replicate (p-1) ξ) G
  let v : Space N := Pi.single ξ 1
  let h (a : ℕ) (t : ℝ) := g a t ξ - g a 0 ξ
  let L : Space N →L[ℝ] ℝ := ContinuousLinearMap.proj ξ
  have hAn (a : ℕ) : AnalyticAt ℝ (h a) 0 :=
    ((L.analyticAt _).comp (gAn a)).sub analyticAt_const
  have base (a : ℕ) : h a 0 = 0 := sub_self _
  have read (a q : ℕ) (hq : 0 < q) : iteratedDeriv q (h a) 0 = iteratedDeriv q (g a) 0 ξ := by
    have equality : h a = fun t => -g a 0 ξ + (L ∘ g a) t := by
      funext t
      change g a t ξ - g a 0 ξ = -g a 0 ξ + g a t ξ
      ring
    rw [equality,iteratedDeriv_const_add hq,iteratedDeriv_linear_postcomp (g a) L q (gAn a).contDiffAt]
    rfl
  have small : ∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v‖ ≤ K * σ a ^ accuracy := by
    filter_upwards [other] with a ha q hq le
    rw [read a q hq]
    exact ha q hq le
  have vanishing (q : ℕ) (hq : 0 < q) (le : q ≤ order) :
      Tendsto (fun a => (σ a)⁻¹ • (iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v))
        atTop (𝓝 0) := by
    have limit : Tendsto (fun a => K * σ a ^ (accuracy-1)) atTop (𝓝 0) := by
      simpa only [zero_pow (show accuracy-1 ≠ 0 by omega),mul_zero] using (decay.pow (accuracy-1)).const_mul K
    refine squeeze_zero_norm' ?_ limit
    filter_upwards [small] with a ha
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (pos a)]
    calc (σ a)⁻¹ * ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • v‖
        ≤ (σ a)⁻¹ * (K * σ a ^ accuracy) := mul_le_mul_of_nonneg_left (ha q hq le) (inv_nonneg.mpr (pos a).le)
      _ = K * σ a ^ (accuracy-1) := by
        have eq : σ a ^ accuracy = σ a ^ (accuracy-1) * σ a := by
          rw [← pow_succ,show accuracy-1+1=accuracy by omega]
        rw [eq]
        calc (σ a)⁻¹ * (K * (σ a ^ (accuracy-1) * σ a)) =
            K * σ a^(accuracy-1) * ((σ a)⁻¹ * σ a) := by ring
          _ = _ := by rw [inv_mul_cancel₀ (pos a).ne',mul_one]
  have FAn (a : ℕ) : AnalyticAt ℝ F₀ (g a 0) := analyticAt_ambientJet (GAn a) _
  have derivative (a : ℕ) : fderiv ℝ F₀ (g a 0) v = ambientJet (List.replicate p ξ) G (g a 0) := by
    have eq : p = (p-1)+1 := by omega
    conv_rhs => rw [eq,List.replicate_succ]
    rfl
  have inverse := normalized_regular_inverse_jets F₀ g h σ v order top nonzero pos decay
    (fun a => (FAn a).contDiffAt) (fun a => (gAn a).contDiffAt)
    (fun q hq le => ⟨K,hK,boundedF.mono fun a h => h q le⟩)
    (topLimit.congr fun a => (derivative a).symm) front vanishing
  have scalar := normalized_directional_composite G g h v σ p order accuracy depth large pos decay
    base gAn hAn GAn γ top⁻¹ K hK
    (fun q le => (direction q le).congr fun a => by rw [ambientJet_replicate (GAn a)])
    boundedG inverse small
  exact normalized_width_division (fun a => G ∘ g a) w σ p order pos wPos
    (fun a => (GAn a).comp (gAn a)) wAn (fun q => γ q * (top⁻¹)^q) width widthJets scalar

#print axioms normalized_regular_taylor

end Hilbert16.CleanRoom
