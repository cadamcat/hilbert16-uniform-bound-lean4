import Hilbert16.AdditiveA.LateralParts
import Hilbert16.AdditiveA.LateralPaths
import Hilbert16.AdditiveA.Pending.LateralChain
import Hilbert16.AdditiveA.Pending.LegBound
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
/-! # The zero-data inverse of the damped lateral equation is bounded -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Take the chain `p` of `lateral_monotone_chain` for `w`. Then
`H w = H (p 3) - H (p 0) = Σ_{j < 3} (H (p (j+1)) - H (p j))` (`h0`, `Fin.sum_univ_three`),
multiply by `exp (ε k w)`, use the triangle inequality and `lateral_leg_bound` on each leg
(with `Ω = G.domain upper q R`). -/
/-- The primitive with zero data at the vertex `ε · factor · R` of `exp (-ε k w) h`,
multiplied back by `exp (ε k w)`, is bounded by `12 e ^ (k / 8) / k` times the bound
of `h` on the standard extended polygon. Source: `06-additive.tex:206–234,351–356`. -/
theorem lateral_kernel_bound (G : AdditiveLateralGeometry) (hG : StandardGeometry G)
    (upper : Bool) (q R : ℝ) (hq : G.threshold < q) (hR : 4 * q < R) {k ε : ℝ}
    (hk : 1 ≤ k) (hε : ε = -1 ∨ ε = 1) {h H : ℂ → ℂ} {M : ℝ}
    (hh : ContinuousOn h (G.domain upper q R)) (hM : ∀ w ∈ G.domain upper q R, ‖h w‖ ≤ M)
    (hH : ∀ w ∈ G.domain upper q R,
      HasDerivAt H (Complex.exp (-((ε * k : ℝ) : ℂ) * w) * h w) w)
    (h0 : H ((ε * (G.factor * R) : ℝ) : ℂ) = 0) (w : ℂ) (hw : w ∈ G.domain upper q R) :
    ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) * H w‖ ≤ 12 * Real.exp (k / 8) * M / k := by
  obtain ⟨p, hp0, hp3, hlegs⟩ :=
    lateral_monotone_chain G hG upper q R hq hR ε hε w hw
  have hzero : H (p 0) = 0 := by rw [hp0]; exact h0
  have htel : (∑ j : Fin 3, (H (p (Fin.succ j)) - H (p (Fin.castSucc j)))) = H w := by
    rw [Fin.sum_univ_three]
    change (H (p (1 : Fin 4)) - H (p 0)) +
      (H (p (2 : Fin 4)) - H (p 1)) +
      (H (p (3 : Fin 4)) - H (p 2)) = H w
    rw [hp3, hzero]
    ring
  have hsum : Complex.exp (((ε * k : ℝ) : ℂ) * w) * H w =
      ∑ j : Fin 3, Complex.exp (((ε * k : ℝ) : ℂ) * w) *
        (H (p (Fin.succ j)) - H (p (Fin.castSucc j))) := by
    rw [← htel, Finset.mul_sum]
  have hbound : ∀ j : Fin 3,
      ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) *
        (H (p (Fin.succ j)) - H (p (Fin.castSucc j)))‖ ≤
        4 * Real.exp (k / 8) * M / k := by
    intro j
    rcases hlegs j with ⟨hseg, hleg⟩
    exact lateral_leg_bound hk hε hh hM hH hseg hleg
  calc
    ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) * H w‖ =
        ‖∑ j : Fin 3, Complex.exp (((ε * k : ℝ) : ℂ) * w) *
          (H (p (Fin.succ j)) - H (p (Fin.castSucc j)))‖ := by rw [hsum]
    _ ≤ ∑ j : Fin 3, ‖Complex.exp (((ε * k : ℝ) : ℂ) * w) *
          (H (p (Fin.succ j)) - H (p (Fin.castSucc j)))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, 4 * Real.exp (k / 8) * M / k :=
      Finset.sum_le_sum (fun j _ => hbound j)
    _ = 12 * Real.exp (k / 8) * M / k := by simp; ring

end Hilbert16.AdditiveA
