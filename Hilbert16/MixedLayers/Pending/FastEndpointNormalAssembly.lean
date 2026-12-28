import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.InverseSlopePower
import Hilbert16.MixedLayers.Pending.InverseSlopeProduct
import Hilbert16.MixedLayers.Pending.InverseSlopeTensor
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Inverse-slope normality of the graph, the balanced detuning, the substituted output fiber and the
substituted input coordinate gives that of the endpoint factors.
Source: `08-mixed.tex:918–927,938–940,1009–1022,1094–1118`. -/
private lemma fastInfinityExtension_eventuallyEq_germ_local {f g : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : AnalyticAt ℂ g 0)
    (hagree : ∀ h ∈ Metric.ball (0 : ℂ) ρ, h ≠ 0 → g h = f h⁻¹) :
    fastInfinityExtension f =ᶠ[𝓝 0] g := by
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ), ?_⟩
  intro h hh
  by_cases h0 : h = 0
  · subst h0
    simp only [fastInfinityExtension]
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) ρ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have heq : g =ᶠ[𝓝[≠] (0 : ℂ)] fun z => f z⁻¹ := by
      filter_upwards [eventually_mem_nhdsWithin, hball] with z hz hzb
      exact hagree z hzb (by simpa using hz)
    have hlim : Filter.Tendsto (fun z => f z⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    exact hlim.limUnder_eq
  · simp only [fastInfinityExtension, if_neg h0]
    exact (hagree h hh h0).symm

private lemma iteratedDeriv_congr_of_eventuallyEq_local {f g : ℂ → ℂ} {x : ℂ}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) : iteratedDeriv n f x = iteratedDeriv n g x := by
  induction n generalizing x with
  | zero => simpa [iteratedDeriv_zero] using h.eq_of_nhds
  | succ n ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have h2 : ∀ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] g := eventually_eventually_nhds.mpr h
      exact EventuallyEq.deriv_eq (h2.mono fun z hz => ih hz)

private lemma fastInfinityExtension_const (a : ℂ) :
    fastInfinityExtension (fun _ : ℂ => a) = fun _ => a := by
  funext h
  by_cases hh : h = 0
  · subst h
    simp only [fastInfinityExtension, if_pos rfl]
    exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq
  · simp [fastInfinityExtension, hh]

private theorem inverseSlopeNormal_zeroFamily (S : MixedSpec) {ι : Type} {d : ι → ℕ}
    (rE rv reta : ℝ) :
    InverseSlopeNormal S d rE rv reta (fun _ _ _ => (0 : ℂ)) := by
  constructor
  · intro i
    refine ⟨1, by norm_num, fun _ => 0, analyticOnNhd_const, ?_⟩
    intro h y hh hh0 hy
    rfl
  · intro p
    have hs : Summable (fun i : ι => (0 : ℝ) * rE ^ d i) := by
      simpa using (summable_zero : Summable (fun _ : ι => (0 : ℝ)))
    refine ⟨fun _ => 0, (fun _ => le_rfl), hs, ?_⟩
    intro i y hy
    rw [fastInfinityExtension_const]
    simp

private theorem inverseSlopeNormal_deltaAtZero (S : MixedSpec) {rE rv reta : ℝ}
    (hE : 0 ≤ rE) :
    InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun (μ : MixedFastIndex S) (_ : ℂ) (_ : FastEndpointOrdinaryPoint S) =>
        if μ = 0 then (1 : ℂ) else 0) := by
  classical
  constructor
  · intro μ
    refine ⟨1, by norm_num,
      fun _ : ℂ × FastEndpointOrdinaryPoint S => if μ = 0 then 1 else 0,
      analyticOnNhd_const, ?_⟩
    intro h y hh hh0 hy
    rfl
  · intro p
    by_cases hp : p = 0
    · subst p
      refine ⟨(fun μ : MixedFastIndex S => if μ = 0 then 1 else 0),
        (fun μ => by by_cases hμ : μ = 0 <;> simp [hμ]), ?_, ?_⟩
      · have hs : Summable (fun μ : MixedFastIndex S =>
            (if μ = 0 then (1 : ℝ) else 0) * rE ^ additiveFastDegree μ) := by
          apply summable_of_hasFiniteSupport
          refine (Set.finite_singleton (0 : MixedFastIndex S)).subset ?_
          intro μ hμ
          change (if μ = 0 then (1 : ℝ) else 0) * rE ^ additiveFastDegree μ ≠ 0 at hμ
          by_cases hμ0 : μ = 0
          · simpa [hμ0]
          · simp [hμ0] at hμ
        exact hs
      · intro μ y hy
        have hext : fastInfinityExtension (fun _ : ℂ => if μ = 0 then (1 : ℂ) else 0) =
            fun _ => if μ = 0 then (1 : ℂ) else 0 := fastInfinityExtension_const _
        rw [hext]
        by_cases hμ : μ = 0 <;> simp [hμ, iteratedDeriv_const]
    · have hs : Summable (fun μ : MixedFastIndex S =>
          (0 : ℝ) * rE ^ additiveFastDegree μ) := by
        simpa using (summable_zero : Summable (fun _ : MixedFastIndex S => (0 : ℝ)))
      refine ⟨(fun _ => 0), (fun _ => le_rfl), hs, ?_⟩
      intro μ y hy
      have hext : fastInfinityExtension (fun _ : ℂ => if μ = 0 then (1 : ℂ) else 0) =
          fun _ => if μ = 0 then (1 : ℂ) else 0 := fastInfinityExtension_const _
      rw [hext]
      by_cases hμ : μ = 0 <;> simp [hp, hμ, iteratedDeriv_const]

private theorem InverseSlopeNormal.const_mul {S : MixedSpec} {ι : Type} {d : ι → ℕ}
    {rE rv reta : ℝ} {f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (hf : InverseSlopeNormal S d rE rv reta f) (a : ℂ) :
    InverseSlopeNormal S d rE rv reta (fun i c y => a * f i c y) := by
  classical
  rcases hf with ⟨hgerm, hcoeff⟩
  constructor
  · intro i
    rcases hgerm i with ⟨ρ, hρ, G, hG, hGeq⟩
    refine ⟨ρ, hρ, fun p => a * G p, ?_, ?_⟩
    · have ha : AnalyticOnNhd ℂ
          (fun _ : ℂ × FastEndpointOrdinaryPoint S => a)
          (Metric.ball (0 : ℂ) ρ ×ˢ fastEndpointOrdinaryRoom S rv reta) := analyticOnNhd_const
      simpa using ha.mul hG
    · intro h y hh hh0 hy
      change a * G (h, y) = a * f i h⁻¹ y
      rw [hGeq h y hh hh0 hy]
  · intro p
    rcases hcoeff p with ⟨B, hBnn, hBsum, hBbound⟩
    refine ⟨fun i => ‖a‖ * B i, (fun i => mul_nonneg (norm_nonneg _) (hBnn i)), ?_, ?_⟩
    · simpa [mul_assoc] using hBsum.mul_left (‖a‖ : ℝ)
    · intro i y hy
      rcases hgerm i with ⟨ρ, hρ, G, hG, hGeq⟩
      have hslice : AnalyticAt ℂ (fun h : ℂ => G (h, y)) 0 := by
        have h0 := hG (0, y) ⟨Metric.mem_ball_self hρ, hy⟩
        have hid : AnalyticAt ℂ (fun z : ℂ => (z, y)) 0 :=
          (analyticAt_id (𝕜 := ℂ)).prod analyticAt_const
        simpa [Function.comp_def] using h0.comp (f := fun z : ℂ => (z, y)) hid
      have hext : fastInfinityExtension (fun c => f i c y) =ᶠ[𝓝 0]
          (fun h => G (h, y)) :=
        fastInfinityExtension_eventuallyEq_germ_local hρ hslice
          (fun h hh hh0 => hGeq h y hh hh0 hy)
      have hextScaled : fastInfinityExtension (fun c => a * f i c y) =ᶠ[𝓝 0]
          (fun h => a * G (h, y)) :=
        fastInfinityExtension_eventuallyEq_germ_local hρ
          (analyticAt_const.mul hslice)
          (fun h hh hh0 => by rw [hGeq h y hh hh0 hy])
      have hderiv := iteratedDeriv_congr_of_eventuallyEq_local hext p
      have hderivScaled := iteratedDeriv_congr_of_eventuallyEq_local hextScaled p
      have hscale : iteratedDeriv p (fun h : ℂ => a * G (h, y)) 0 =
          a * iteratedDeriv p (fun h : ℂ => G (h, y)) 0 := by
        simpa using (iteratedDeriv_const_mul_field (n := p) (c := a)
          (f := fun h : ℂ => G (h, y)) (x := (0 : ℂ)))
      calc
        ‖iteratedDeriv p (fastInfinityExtension (fun c => a * f i c y)) 0 /
            (p.factorial : ℂ)‖
            = ‖a‖ * ‖iteratedDeriv p (fastInfinityExtension (fun c => f i c y)) 0 /
                (p.factorial : ℂ)‖ := by
                  rw [hderivScaled, hscale, hderiv, norm_div, norm_mul, norm_div]
                  ring
        _ ≤ ‖a‖ * B i := mul_le_mul_of_nonneg_left (hBbound i y hy) (norm_nonneg _)

theorem fastEndpointFactor_inverseSlopeNormal_of_blocks (S : MixedSpec) (degree ell : ℕ) {rE rv reta : ℝ}
    (hE : 0 ≤ rE)
    (hG : InverseSlopeNormal S additiveFastDegree rE rv reta (fun μ c y => fastGraph S μ (c, 0, y.2)))
    (hB : InverseSlopeNormal S additiveFastDegree rE rv reta (fun μ c y => fastBeta S μ (c, 0, y.2)))
    (hD : InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun μ c y => mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (c, 0, y.2) μ))
    (hI : InverseSlopeNormal S additiveFastDegree rE rv reta
      (fun μ c y => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S) (fastBeta S)
        (c, 0, y.2) y.1 μ)) :
    InverseSlopeNormal S
      (fun μ : MixedFastIndex S × MixedFastIndex S => additiveFastDegree μ.1 + additiveFastDegree μ.2)
      rE rv reta (fun μ c y => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c) := by
  classical
  by_cases hdegree : degree = 0
  · subst degree
    by_cases hell : ell = 0
    · subst ell
      let delta : MixedFastIndex S → ℂ := fun μ => if μ = 0 then 1 else 0
      have hdelta : InverseSlopeNormal S additiveFastDegree rE rv reta
          (fun μ c y => delta μ) := inverseSlopeNormal_deltaAtZero S hE
      have htensor := InverseSlopeNormal.tensor hE hG hdelta
      have hfactor : (fun (μ : MixedFastIndex S × MixedFastIndex S) (c : ℂ)
          (y : FastEndpointOrdinaryPoint S) => fastEndpointFactor S 0 0 μ.1 μ.2 y.2 y.1 c) =
          (fun (μ : MixedFastIndex S × MixedFastIndex S) (c : ℂ)
            (y : FastEndpointOrdinaryPoint S) => fastGraph S μ.1 (c, 0, y.2) * delta μ.2) := by
        funext μ c y
        simp [fastEndpointFactor, delta]
      rw [hfactor]
      exact htensor
    · have hz := inverseSlopeNormal_zeroFamily (S := S)
        (d := fun μ : MixedFastIndex S × MixedFastIndex S =>
          additiveFastDegree μ.1 + additiveFastDegree μ.2) rE rv reta
      have hfactor : (fun (μ : MixedFastIndex S × MixedFastIndex S) (c : ℂ)
          (y : FastEndpointOrdinaryPoint S) => fastEndpointFactor S 0 ell μ.1 μ.2 y.2 y.1 c) =
          (fun (_ : MixedFastIndex S × MixedFastIndex S) (_ : ℂ)
            (_ : FastEndpointOrdinaryPoint S) => (0 : ℂ)) := by
        funext μ c y
        simp [fastEndpointFactor, hell]
      rw [hfactor]
      exact hz
  · let beta : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ :=
      fun μ c y => fastBeta S μ (c, 0, y.2)
    let detune : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ :=
      fun μ c y => mixedDetuningSubstitution S (fastFiber S degree) (fastBeta S) (c, 0, y.2) μ
    let input : MixedFastIndex S → ℂ → FastEndpointOrdinaryPoint S → ℂ :=
      fun μ c y => mixedInputDetuningSubstitution S (fastInputLog S) (fastConstant S)
        (fastBeta S) (c, 0, y.2) y.1 μ
    have hBPow : InverseSlopeNormal S additiveFastDegree rE rv reta
        (fun μ c y => fastCoefficientPower (fun ν => beta ν c y) ell μ) :=
      InverseSlopeNormal.coefficientPower hE hB ell
    have hProd : InverseSlopeNormal S additiveFastDegree rE rv reta
        (fun μ c y => mixedCoefficientProduct
          (fun ν => fastCoefficientPower (fun κ => beta κ c y) ell ν)
          (fun ν => detune ν c y) μ) :=
      InverseSlopeNormal.coefficientProduct hE hBPow hD
    have hIPow : InverseSlopeNormal S additiveFastDegree rE rv reta
        (fun μ c y => fastCoefficientPower (fun ν => input ν c y) degree μ) :=
      InverseSlopeNormal.coefficientPower hE hI degree
    have hTensor := InverseSlopeNormal.tensor hE hProd hIPow
    let a : ℂ := (degree : ℂ) ^ ell / (ell.factorial : ℂ)
    have hScaled := InverseSlopeNormal.const_mul hTensor a
    have hfactor : (fun (μ : MixedFastIndex S × MixedFastIndex S) (c : ℂ)
          (y : FastEndpointOrdinaryPoint S) => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c) =
        (fun (μ : MixedFastIndex S × MixedFastIndex S) (c : ℂ)
          (y : FastEndpointOrdinaryPoint S) => a * (
          (mixedCoefficientProduct
            (fun ν => fastCoefficientPower (fun κ => beta κ c y) ell ν)
            (fun ν => detune ν c y) μ.1) *
          fastCoefficientPower (fun ν => input ν c y) degree μ.2)) := by
      funext μ c y
      simp [fastEndpointFactor, hdegree, a, beta, detune, input]
      <;> ring
    rw [hfactor]
    exact hScaled

end Hilbert16.MixedLayers
