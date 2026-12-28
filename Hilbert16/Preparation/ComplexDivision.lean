import OAI.Analysis.PathSelection.JointPreparation
/-!
# Local complex analytic polynomial division

A polynomial family normalized to a coordinate power at the base parameter
divides any holomorphic germ with a holomorphic quotient and a polynomial
remainder of lower degree. A sufficiently small contour lies within the
dividend's analytic neighborhood and avoids every nearby divisor zero.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- Division by a normalized analytic polynomial family exists as a germ. -/
theorem AnalyticAt.exists_complex_polynomial_division {n d : ℕ}
    {G : ((Fin n → ℂ) × ℂ) → ℂ} {W : (Fin n → ℂ) → Polynomial ℂ}
    {A : Set (Fin n → ℂ)} (hG : AnalyticAt ℂ G 0)
    (hA : IsOpen A) (hA0 : (0 : Fin n → ℂ) ∈ A)
    (hW0 : W 0 = Polynomial.X ^ d)
    (hdegree : ∀ a ∈ A, (W a).natDegree = d)
    (hcoeff : ∀ k, AnalyticOnNhd ℂ (fun a => (W a).coeff k) A)
    (hWeval : AnalyticOnNhd ℂ (fun z => (W z.1).eval z.2) (A ×ˢ Set.univ)) :
    ∃ (Q : ((Fin n → ℂ) × ℂ) → ℂ) (R : (Fin n → ℂ) → Polynomial ℂ),
      AnalyticAt ℂ Q 0 ∧
      (∀ k, AnalyticAt ℂ (fun a => (R a).coeff k) 0) ∧
      (∀ᶠ a in 𝓝 (0 : Fin n → ℂ), (R a).degree < d) ∧
      ∀ᶠ z in 𝓝 (0 : (Fin n → ℂ) × ℂ),
        G z = (W z.1).eval z.2 * Q z + (R z.1).eval z.2 := by
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hG.eventually_analyticAt
  obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨r, hr, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ := exists_between hρ
  have hballT : Metric.closedBall (0 : ℂ) r ⊆ T := by
    intro z hz
    exact hρT (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrρ))
  have hWnz0 : ∀ z ∈ Metric.sphere (0 : ℂ) r, (W 0).eval z ≠ 0 := by
    intro z hz
    simpa only [hW0, Polynomial.eval_pow, Polynomial.eval_X] using
      pow_ne_zero d (Metric.ne_of_mem_sphere hz (ne_of_gt hr))
  have hev : ∀ᶠ a in 𝓝 (0 : Fin n → ℂ),
      ∀ z ∈ Metric.sphere (0 : ℂ) r, (W a).eval z ≠ 0 := by
    apply (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro z hz
    exact (hWeval (0, z) ⟨hA0, Set.mem_univ z⟩).continuousAt.eventually_ne (hWnz0 z hz)
  have hSN : ∀ᶠ a in 𝓝 (0 : Fin n → ℂ), a ∈ S := hS
  have hAN : ∀ᶠ a in 𝓝 (0 : Fin n → ℂ), a ∈ A := hA.mem_nhds hA0
  have hSA : ∀ᶠ a in 𝓝 (0 : Fin n → ℂ), a ∈ S ∧ a ∈ A ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) r, (W a).eval z ≠ 0 :=
    hSN.and (hAN.and hev)
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hSA
  let B : Set (Fin n → ℂ) := Metric.ball 0 δ
  have hB : IsOpen B := Metric.isOpen_ball
  have hB0 : (0 : Fin n → ℂ) ∈ B := Metric.mem_ball_self hδ
  have hBA : B ⊆ A := fun a ha => (hδs ha).2.1
  have hGB : AnalyticOnNhd ℂ G (B ×ˢ Metric.closedBall 0 r) := by
    intro z hz
    exact hST (show z ∈ S ×ˢ T from ⟨(hδs hz.1).1, hballT hz.2⟩)
  have hWB : AnalyticOnNhd ℂ (fun z => (W z.1).eval z.2)
      (B ×ˢ Metric.sphere (0 : ℂ) r) := by
    intro z hz
    exact hWeval z ⟨hBA hz.1, Set.mem_univ z.2⟩
  have hdiv := OAI.PathSelection.JointPreparation.joint_fixed_contour_division
    hB hr hGB hWB (fun k => (hcoeff k).mono hBA)
    (fun a ha => hdegree a (hBA ha)) (fun a ha => (hδs ha).2.2)
  dsimp only at hdiv
  obtain ⟨hQ, hR, hRdeg, hidentity⟩ := hdiv
  let Q : ((Fin n → ℂ) × ℂ) → ℂ := fun z =>
    OAI.PathSelection.Preparation.divisionQuotient (fun t => G (z.1, t)) (W z.1) r z.2
  let R : (Fin n → ℂ) → Polynomial ℂ := fun a =>
    OAI.PathSelection.Preparation.divisionRemainder (fun t => G (a, t)) (W a) r
  have hprod0 : (0 : (Fin n → ℂ) × ℂ) ∈ B ×ˢ Metric.ball 0 r :=
    ⟨hB0, Metric.mem_ball_self hr⟩
  refine ⟨Q, R, hQ 0 hprod0, (fun k => hR k 0 hB0), ?_, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hδ] with a ha
    exact hRdeg a ha
  · have hnbhd : ∀ᶠ z : (Fin n → ℂ) × ℂ in 𝓝 0,
        z ∈ B ×ˢ Metric.ball (0 : ℂ) r :=
      (hB.prod Metric.isOpen_ball).mem_nhds hprod0
    filter_upwards [hnbhd] with z hz
    exact hidentity hz

end Hilbert16.Preparation
