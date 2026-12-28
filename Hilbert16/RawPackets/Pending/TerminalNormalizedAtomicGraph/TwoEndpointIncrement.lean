import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExponentialTailLimit
/-! # State increments controlled by two endpoint layers -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric
open scoped Topology

/-- Exponential envelopes control the integrated forcing without replacing
an endpoint layer by its maximum on the entire interval.
Source: 10-terminal.tex:973–1029. -/
theorem scalar_two_endpoint_increment (z f : ℝ → ℝ) (B N q A u : ℝ)
    (hB : 0 ≤ B) (hN : 0 ≤ N) (hq : 0 < q) (hA : 0 ≤ A) (hAu : A ≤ u) (hu : u ≤ q)
    (hd : ∀ t ∈ Icc (0 : ℝ) q, HasDerivAt z (f t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) q, |f t| ≤ B / q + N * (Real.exp (-t) + Real.exp (t - q))) :
    |z u - z A| ≤ (B / q) * u + N * (Real.exp (-A) + Real.exp (u - q)) := by
  let H := fun t => (B / q) * t - N * Real.exp (-t) + N * Real.exp (t - q)
  have hH (t : ℝ) : HasDerivAt H (B / q + N * (Real.exp (-t) + Real.exp (t - q))) t := by
    have hl : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa [id_eq] using (hasDerivAt_id t).neg.exp
    have hr : HasDerivAt (fun t : ℝ => Real.exp (t - q)) (Real.exp (t - q)) t := by
      simpa [id_eq] using ((hasDerivAt_id t).sub_const q).exp
    convert (((hasDerivAt_id t).const_mul (B / q)).sub (hl.const_mul N)).add (hr.const_mul N) using 1 <;>
      first | rfl | ring
  have hcont : ContinuousOn z (Icc (0 : ℝ) q) := HasDerivAt.continuousOn hd
  have hHcont : Continuous H := continuous_iff_continuousAt.mpr fun t => (hH t).continuousAt
  have hm : MonotoneOn (fun t => z t + H t) (Icc 0 q) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 q) (hcont.add hHcont.continuousOn)
      (fun t ht => ((hd t (interior_subset ht)).add (hH t)).hasDerivWithinAt)
    intro t ht
    have h := (abs_le.mp (hb t (interior_subset ht))).1
    linarith
  have ha : AntitoneOn (fun t => z t - H t) (Icc 0 q) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 q) (hcont.sub hHcont.continuousOn)
      (fun t ht => ((hd t (interior_subset ht)).sub (hH t)).hasDerivWithinAt)
    intro t ht
    have h := (abs_le.mp (hb t (interior_subset ht))).2
    linarith
  have hAmem : A ∈ Icc (0 : ℝ) q := ⟨hA, hAu.trans hu⟩
  have humem : u ∈ Icc (0 : ℝ) q := ⟨hA.trans hAu, hu⟩
  have hmau := hm hAmem humem hAu
  have haau := ha hAmem humem hAu
  calc
    |z u - z A| ≤ H u - H A := abs_le.mpr ⟨by linarith, by linarith⟩
    _ ≤ _ := by
      have hBA := mul_nonneg (div_nonneg hB hq.le) hA
      have hleft := mul_nonneg hN (Real.exp_nonneg (-u))
      have hright := mul_nonneg hN (Real.exp_nonneg (A - q))
      dsimp [H]
      nlinarith

end Hilbert16.RawPackets
