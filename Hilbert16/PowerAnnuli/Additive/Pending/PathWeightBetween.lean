import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The weight along actual paths: `path_weight_between`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/- Proof sketch. Same as `subarc_weight_between` (Additive/Pending/WeightBetween.lean), with the
solution and the region only on `Icc α β`. The clock `s ↦ (chartAlong P V γ s).1` has derivative
`P.clockVelocity (…)` at every `s ∈ Icc α β` (`chartAlong_hasDerivAt` with `hsol s hs`,
`hreg s hs`), nonzero (`P.clock_velocity`, `P.clock_nonzero`, `A.recovery V hV`), so by Darboux
(`HasDerivWithinAt` on the interval; `exists_hasDerivWithinAt_eq_of_gt_of_lt`) it has one sign and the
clock is strictly monotone on `Icc α β` (`strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`
on the convex set). `weightAt N V (γ s) = |A(p)| · clock` with the amplitude constant, so the
weight at `t` lies above the smaller end value. -/
/-- Along an actual path in the piece the weight stays above the smaller end weight. -/
theorem path_weight_between {ε : ℝ} (N : AnnulusData P ε) {V : PolynomialVectorField}
    (hV : V.DegreeLE d) {γ : ℝ → Plane} {α β : ℝ} (hαβ : α ≤ β)
    (hsol : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t : ℝ} (ht : t ∈ Icc α β) :
    min (weightAt N V (γ α)) (weightAt N V (γ β)) ≤ weightAt N V (γ t) := by
  rcases hαβ.eq_or_lt with hEq | hαβ
  · subst β
    have ht' : t = α := by simpa using ht
    subst t
    simp
  · let w : ℝ → ℝ := fun s => weightAt N V (γ s)
    have hderiv : ∀ s ∈ Icc α β, HasDerivAt w
        (|N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s)))) s := by
      intro s hs
      simpa [w, weightAt, logPowerWeight, chartAlong, append_castAdd_param] using
        (chartAlong_hasDerivAt P V hV γ s (hsol s hs) (hreg s hs)).1.const_mul
          (|N.amplitude (A.parameter V)|)
    have hcont : ContinuousOn w (Icc α β) := by
      intro s hs
      exact (hderiv s hs).continuousAt.continuousWithinAt
    have hderiv_ne : ∀ s ∈ Icc α β,
        |N.amplitude (A.parameter V)| *
          P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) ≠ 0 := by
      intro s hs
      have hA : N.amplitude (A.parameter V) ≠ 0 := by
        simpa only [append_castAdd_param] using
          N.amplitude_nonzero (Fin.append (A.parameter V) (planeCoordinates (γ s)))
            (hreg s hs)
      exact mul_ne_zero (abs_ne_zero.mpr hA) (P.clock_nonzero _ (hreg s hs))
    by_contra hgoal
    have hbelow : w t < min (w α) (w β) := lt_of_not_ge hgoal
    have hbelowα : w t < w α := hbelow.trans_le (min_le_left _ _)
    have hbelowβ : w t < w β := hbelow.trans_le (min_le_right _ _)
    obtain ⟨u, hu, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hαβ.le) hcont
    have hmin_t : w u ≤ w t := hmin ht
    have hu_left : α < u := by
      by_contra hnot
      have hu_eq : u = α := le_antisymm (not_lt.mp hnot) hu.1
      rw [hu_eq] at hmin_t
      exact (not_le_of_gt hbelowα) hmin_t
    have hu_right : u < β := by
      by_contra hnot
      have hu_eq : u = β := le_antisymm hu.2 (not_lt.mp hnot)
      rw [hu_eq] at hmin_t
      exact (not_le_of_gt hbelowβ) hmin_t
    have hnhds : Icc α β ∈ nhds u := by
      rw [← mem_interior_iff_mem_nhds, interior_Icc]
      exact ⟨hu_left, hu_right⟩
    have hzero := (hmin.isLocalMin hnhds).hasDerivAt_eq_zero (hderiv u hu)
    exact hderiv_ne u hu hzero

end Hilbert16.PowerAnnuli
