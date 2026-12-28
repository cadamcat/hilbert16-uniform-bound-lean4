import Mathlib.Topology.Connected.TotallyDisconnected
import Hilbert16.Preparation.RootCountStability
import Hilbert16.Preparation.Statements
/-!
# Constant root counts on preconnected parameter sets

An analytic polynomial family has the same number of roots in a compact
window throughout a preconnected parameter set when all those roots are
simple and interior to the window.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Simple interior compact-window roots have equal counts on a preconnected parameter set. -/
theorem analyticPolynomialFamily_ncard_roots_eq_on_preconnected {n d : ℕ}
    {P : Space n → Polynomial ℝ} {S : Set (Space n)} {K : Set ℝ}
    (hS : IsPreconnected S)
    (hcoeff : ∀ k, AnalyticOnNhd ℝ (fun x => (P x).coeff k) S)
    (hdeg : ∀ a ∈ S, ∀ᶠ x in 𝓝 a, (P x).natDegree ≤ d)
    (hne : ∀ a ∈ S, P a ≠ 0) (hK : IsCompact K)
    (hsimple : ∀ a ∈ S, ∀ b ∈ K,
      (P a).eval b = 0 → (P a).derivative.eval b ≠ 0)
    (hinterior : ∀ a ∈ S, ∀ b ∈ K,
      (P a).eval b = 0 → b ∈ interior K)
    {a b : Space n} (ha : a ∈ S) (hb : b ∈ S) :
    {t : ℝ | t ∈ K ∧ (P a).eval t = 0}.ncard =
      {t : ℝ | t ∈ K ∧ (P b).eval t = 0}.ncard := by
  let c : Space n → ℕ := fun x => {t : ℝ | t ∈ K ∧ (P x).eval t = 0}.ncard
  have hcont : ContinuousOn c S := by
    intro x hx
    have hlocal : ∀ᶠ y in 𝓝 x, c y = c x :=
      (analyticPolynomialFamily_eventually_ncard_roots_eq
        (fun k => hcoeff k x hx) (hdeg x hx) (hne x hx) hK
        (hsimple x hx) (hinterior x hx)).mono fun _ hy => hy.2
    have heq : c =ᶠ[𝓝 x] (fun _ => c x) := hlocal
    exact (continuousAt_const.congr heq.symm).continuousWithinAt
  exact hS.constant hcont ha hb

end Hilbert16.Preparation
