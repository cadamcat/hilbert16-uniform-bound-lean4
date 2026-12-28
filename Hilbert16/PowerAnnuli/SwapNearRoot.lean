import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.EngineCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Pending.ComparableNegativeLength
import Hilbert16.PowerAnnuli.Pending.ComparableOffRootLength
import Hilbert16.PowerAnnuli.PieceCut
import Hilbert16.PowerAnnuli.SwapBase
import Hilbert16.PowerAnnuli.SwapComparable
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# The comparable range of the power-swap annulus near and away from the root

In the comparable range put `z = U/(|k|T)`, so `z_{log T} = sgn(k) F - z`
with `|F - 1| < ε`. The comparable range is cut at the levels `e^{±ρ₀}` of the
ratio `r = 1/z`:

* away from the root (`|log r| ≥ ρ`) the right side is bounded away from zero
  and subarcs are short passages;
* for `k < 0` the right side is at most `-1/2` everywhere;
* near the root (`|log r| < ρ₀`) with `k > 0` the right side has one simple
  root `z = c(X)` near one: in the clock `T` and the state `z` this is a
  zero-exponent simple-root box, represented by the damped mixed letters of
  its root branches.

Source: 10-terminal.tex:404-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint
open Hilbert16.TerminalAnnuli hiding LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Away from the root the comparable subarcs are short passages: for `k > 0`
the right side `F - z` is at least `ρ/4` in absolute value, for `k < 0` the
right side is at most `-1/2`. Source: 10-terminal.tex:404-416. -/
theorem comparable_off_root_cover (F : TerminalAnalyticFrame) (δ ρ : ℝ) (hδ : 0 < δ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 0 →
        LiteralChartPresentation P →
        CoversClass P (StaysIn (A := A) {x | δ ≤ swapRatio N x ∧ swapRatio N x ≤ 1 / δ ∧
          ρ ≤ |Real.log (swapRatio N x)|}) := by
  obtain ⟨η₁, hη₁, hshort⟩ := annulus_short_cover F
  refine ⟨min (1 / 2) (min η₁ (ρ / 4)), lt_min (by norm_num) (lt_min hη₁ (by positivity)), ?_⟩
  intro d a A P ε hε hη N hfit hc hm L
  have e0 : ε ≤ 1 / 2 := le_trans hη (min_le_left _ _)
  have e1 : ε ≤ η₁ := le_trans hη (le_trans (min_le_right _ _) (min_le_left _ _))
  have e2 : ε ≤ ρ / 4 := le_trans hη (le_trans (min_le_right _ _) (min_le_right _ _))
  set R := max δ δ⁻¹ with hRd
  have hR0 : 0 < R := lt_max_of_lt_left hδ
  set Λ := max (2 / δ) (4 / (ρ * δ)) with hΛd
  have hΛ : 0 < Λ := lt_max_of_lt_left (by positivity)
  have hR2 : 1 ≤ R ^ 2 * Real.exp Λ := by
    have hR1 : 1 ≤ R := by
      rcases le_total δ 1 with h | h
      · exact le_trans (one_le_inv₀ hδ |>.mpr h) (le_max_right _ _)
      · exact le_trans h (le_max_left _ _)
    have h1 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
    have h2 : 1 ≤ Real.exp Λ := Real.one_le_exp hΛ.le
    nlinarith
  refine (hshort hε e1 N hfit hc L Λ R (R ^ 2 * Real.exp Λ) hΛ hR0 hR2).mono
    fun V curve start finish hs hst => ?_
  have hst' : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi' : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  have hcl : comparableClass δ (ratioAt N V (curve start)) (ratioAt N V (curve finish)) := by
    obtain ⟨a1, a2, -⟩ := hst start hst'
    obtain ⟨b1, b2, -⟩ := hst finish hfi'
    exact ⟨le_min a1 b1, max_le a2 b2⟩
  have hx := hs.admissible start hst'
  have hk : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hx
    simpa using this
  refine comparable_short N hm hδ V curve start finish hs hcl ?_
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · exact le_trans (comparable_negative_length e0 N hc hm hδ V curve start finish hs hneg hcl)
      (le_max_left _ _)
  · exact le_trans (comparable_off_root_length N hc hm hδ hρ hρ1 e2 V curve start finish hs hpos
      fun t ht => hst t ht) (le_max_right _ _)

end Hilbert16.PowerAnnuli
