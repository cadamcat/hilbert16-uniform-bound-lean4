import Mathlib.Analysis.Complex.CauchyIntegral
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

private theorem realJet_succ (r : ℕ) (f : ℝ → ℂ) :
    realJet (r + 1) f = deriv (realJet r f) :=
  Function.iterate_succ_apply' deriv r f

private theorem differentiableOn_iteratedDeriv {g : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    ∀ r : ℕ, DifferentiableOn ℂ (iteratedDeriv r g) U := by
  intro r
  induction r with
  | zero => simpa using hg
  | succ r ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv hU

/- Proof sketch. Induction on `r`, generalizing `t`. `realJet (r + 1) f = deriv (realJet r f)`
(`realJet` is `deriv^[r]`, `Function.iterate_succ_apply'`). The set `S := {t : ℝ | z₀ + d * t ∈ U}` is
open; on `S` the induction hypothesis gives `realJet r (…) =ᶠ[𝓝 t] fun s => d ^ r * iteratedDeriv r g
(z₀ + d * s)` (`Filter.EventuallyEq.deriv_eq`). `iteratedDeriv r g` is complex differentiable on `U`
(`(hg.analyticOnNhd hU).iteratedDeriv`, or `DifferentiableOn.iteratedDeriv`-type lemmas on open sets),
so by the chain rule (`HasDerivAt.comp_ofReal`-type: `HasDerivAt (fun s : ℝ => G (z₀ + d * s))
(G' * d) t`) the derivative is `d ^ r * (iteratedDeriv (r + 1) g (z₀ + d t) * d)`
(`iteratedDeriv_succ`). -/
/-- Real jets of a holomorphic function along a real line are its complex derivatives. -/
theorem realJet_comp_line {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (z₀ d : ℂ) (r : ℕ) (t : ℝ) (ht : z₀ + d * t ∈ U) :
    realJet r (fun w : ℝ => g (z₀ + d * w)) t = d ^ r * iteratedDeriv r g (z₀ + d * t) := by
  induction r generalizing t with
  | zero => simp [realJet]
  | succ r ih =>
      rw [realJet_succ]
      let S : Set ℝ := {s | z₀ + d * s ∈ U}
      have hS : IsOpen S := by
        change IsOpen ((fun s : ℝ => z₀ + d * s) ⁻¹' U)
        exact hU.preimage (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      have htn : S ∈ 𝓝 t := hS.mem_nhds ht
      have heq : realJet r (fun w : ℝ => g (z₀ + d * w)) =ᶠ[𝓝 t]
          fun s => d ^ r * iteratedDeriv r g (z₀ + d * s) := by
        filter_upwards [htn] with s hs
        exact ih s hs
      rw [heq.deriv_eq]
      have hG : DifferentiableAt ℂ (iteratedDeriv r g) (z₀ + d * t) :=
        (differentiableOn_iteratedDeriv hU hg r) (z₀ + d * t) ht |>.differentiableAt
          (hU.mem_nhds ht)
      have hline : HasDerivAt (fun s : ℝ => z₀ + d * s) d t := by
        have h := ((hasDerivAt_id t).ofReal_comp).const_mul d
        simpa using h.const_add z₀
      have hcomp := (hG.hasDerivAt.comp t hline).const_mul (d ^ r)
      calc
        deriv (fun s : ℝ => d ^ r * iteratedDeriv r g (z₀ + d * s)) t =
            d ^ r * (deriv (iteratedDeriv r g) (z₀ + d * t) * d) := by
          simpa only [Function.comp_apply] using hcomp.deriv
        _ = d ^ (r + 1) * iteratedDeriv (r + 1) g (z₀ + d * t) := by
          rw [← iteratedDeriv_succ]
          ring

end Hilbert16.OneRateLayers.PathSupply
