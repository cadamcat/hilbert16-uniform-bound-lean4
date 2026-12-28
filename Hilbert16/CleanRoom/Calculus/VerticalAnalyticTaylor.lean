import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.CleanRoom.Calculus.VerticalTaylorJet
/-! # The vertical Taylor polynomial of a real reference germ -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

/-- A holomorphic germ agreeing with a real reference has the initial
signed vertical jets of the reference's finite Taylor polynomial.
Source: `04-calculus.tex:825–839,856–869`. -/
theorem analytic_verticalJet_matches_realTaylor {f : ℂ → ℂ} {g : ℝ → ℂ} {u : ℝ}
    (analytic : AnalyticAt ℂ f (u : ℂ))
    (real : (fun x : ℝ => f (x : ℂ)) =ᶠ[𝓝 u] g)
    (sign : Bool) {N a : ℕ} (order : a ≤ N) :
    realJet a (fun v => f (atHeight sign u v)) 0 =
      realJet a (fun v => realTaylor N g u (lateralSign sign * v)) 0 := by
  obtain ⟨r, hr, room⟩ := analytic.exists_ball_analyticOnNhd
  let c := Complex.I * (lateralSign sign : ℂ)
  have center : (u : ℂ) + ((0 : ℝ) : ℂ) * c ∈ Metric.ball (u : ℂ) r := by
    simpa using (Metric.mem_ball_self hr : (u : ℂ) ∈ Metric.ball (u : ℂ) r)
  have vertical (v : ℝ) : atHeight sign u v = (u : ℂ) + (v : ℂ) * c := by
    simp only [atHeight, c]
    ring
  have horizontal : ((0 : ℂ) + (u : ℂ) * 1) ∈ Metric.ball (u : ℂ) r := by
    simpa using (Metric.mem_ball_self hr : (u : ℂ) ∈ Metric.ball (u : ℂ) r)
  have jet := holomorphicLine_realJet Metric.isOpen_ball room 0 c (u : ℂ) a center
  have realJetEq := holomorphicLine_realJet Metric.isOpen_ball room u 1 0 a horizontal
  have atReal : realJet a (fun x : ℝ => f (x : ℂ)) u = realJet a g u := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using real.iteratedDeriv_eq a
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at jet
  simp only [one_pow, mul_one, zero_add, one_mul] at realJetEq
  simp_rw [vertical]
  rw [jet, ← realJetEq, atReal, realTaylor_signedJet N a order]

#print axioms analytic_verticalJet_matches_realTaylor

end Hilbert16.CleanRoom
