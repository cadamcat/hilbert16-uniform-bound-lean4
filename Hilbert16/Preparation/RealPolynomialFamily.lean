import Hilbert16.Preparation.RealPolynomialFactor
import Hilbert16.Preparation.Statements
/-!
# Reality of prepared polynomial families

Joint agreement with a real-valued germ supplies real-axis agreement on
every sufficiently small real parameter fiber. Uniqueness of the monic
prepared factor then fixes each such polynomial under conjugation.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Prepared polynomial factors are conjugation-fixed at nearby real parameters. -/
theorem prepared_family_fixed_by_conj_of_real_slice {n : ℕ}
    {W : (Fin n → ℂ) → Polynomial ℂ}
    {F U : ((Fin n → ℂ) × ℂ) → ℂ} {f : Space n × ℝ → ℝ}
    {A : Set (Fin n → ℂ)} {r : ℝ}
    (hr : 0 < r) (hA : IsOpen A) (hA0 : (0 : Fin n → ℂ) ∈ A)
    (hW : ∀ a ∈ A, (W a).Monic ∧
      ∀ t, (W a).IsRoot t → t ∈ Metric.ball (0 : ℂ) r)
    (hU : AnalyticOnNhd ℂ U (A ×ˢ Metric.ball 0 r))
    (hUnz : ∀ z ∈ A ×ˢ Metric.ball (0 : ℂ) r, U z ≠ 0)
    (hfactor : Set.EqOn F (fun z => (W z.1).eval z.2 * U z)
      (A ×ˢ Metric.ball 0 r))
    (hext : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      F ((fun j => (z.1 j : ℂ)), (z.2 : ℂ)) = (f z : ℂ)) :
    ∀ᶠ x : Space n in 𝓝 0,
      (W (fun j => (x j : ℂ))).map (starRingEnd ℂ) =
        W (fun j => (x j : ℂ)) := by
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hext
  let C : Space n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ))
  have hCtend : Tendsto C (𝓝 (0 : Space n)) (𝓝 (0 : Fin n → ℂ)) := by
    simpa only [map_zero] using C.continuous.tendsto (0 : Space n)
  have hCA : ∀ᶠ x : Space n in 𝓝 0, C x ∈ A :=
    hCtend.eventually (hA.mem_nhds hA0)
  have hparam : ∀ᶠ x : Space n in 𝓝 0, x ∈ S := hS
  have hcoord : ∀ᶠ t : ℝ in 𝓝 0, t ∈ T := hT
  filter_upwards [hparam, hCA] with x hx ha
  have hUa : AnalyticOnNhd ℂ (fun t => U (C x, t)) (Metric.ball 0 r) := by
    intro t ht
    exact (hU (C x, t) ⟨ha, ht⟩).comp (analyticAt_const.prod analyticAt_id)
  have hPa : AnalyticOnNhd ℂ (W (C x)).eval (Metric.ball 0 r) := by
    intro t _
    exact AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (W (C x)) t (Set.mem_univ t)
  have hfactora : Set.EqOn (fun t => F (C x, t))
      (fun t => (W (C x)).eval t * U (C x, t)) (Metric.ball 0 r) := by
    intro t ht
    exact hfactor ⟨ha, ht⟩
  have hFa : AnalyticOnNhd ℂ (fun t => F (C x, t)) (Metric.ball 0 r) :=
    AnalyticOnNhd.congr Metric.isOpen_ball (hPa.mul hUa) hfactora.symm
  have hUnza : ∀ t ∈ Metric.ball (0 : ℂ) r, U (C x, t) ≠ 0 := by
    intro t ht
    exact hUnz (C x, t) ⟨ha, ht⟩
  have hexta : ∀ᶠ t : ℝ in 𝓝 0, F (C x, (t : ℂ)) = (f (x, t) : ℂ) := by
    filter_upwards [hcoord] with t ht
    exact hST (show (x, t) ∈ S ×ˢ T from ⟨hx, ht⟩)
  exact monic_factor_fixed_by_conj_of_real_slice hr (hW (C x) ha).1
    (hW (C x) ha).2 hFa hUa hUnza hfactora hexta

end Hilbert16.Preparation
