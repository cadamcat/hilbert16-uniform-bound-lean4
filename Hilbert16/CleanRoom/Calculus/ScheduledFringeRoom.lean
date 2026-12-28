import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
/-! # Room in the next band for a short extension

At the previous good contour every later cosine has a margin
proportional to the relative rate gap. This pays both the phase
variation on the extension and the next band's own angle.
Source: `02-flags.tex:581–630`, `03-separation.tex:556–573,959–1004`,
`04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.FringePhase

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q l : Fin m} {u v M : ℝ}

private theorem budget {r t w : ℝ} (pos : 0 ≤ M) (speed : 32 ≤ t) (gap : 32 * (M + 514) ≤ r - t)
    (later : w ≤ t) :
    1 / t + M / r + 513 / r < (r - w) / r / (2 * Real.pi) := by
  have t0 : 0 < t := by linarith
  have r0 : 0 < r := by linarith
  have hr : r / t ≤ 1 + (r - t) / 32 := by
    rw [div_le_iff₀ t0]
    nlinarith [mul_le_mul_of_nonneg_left speed (by linarith : 0 ≤ r - t)]
  have first : 1 / t + M / r + 513 / r < (r - w) / r / 8 := by
    apply (mul_lt_mul_iff_left₀ r0).mp
    rw [add_mul, add_mul, one_div, inv_mul_eq_div, div_mul_cancel₀ _ r0.ne', div_mul_cancel₀ _ r0.ne',
      div_mul_eq_mul_div, div_mul_cancel₀ _ r0.ne']
    linarith
  exact first.trans_le (div_le_div_of_nonneg_left (div_nonneg (by linarith) r0.le)
    (by positivity) (by linarith [Real.pi_lt_four]))

theorem cosineHigh (h : FringePhase G s j q u M) (later : q ≤ l)
    (low : (G.room s j).good u ≤ v) (high : v ≤ (G.room s q).good u)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    1 / P.rate q u + M / P.rate j u < phaseCos G s q l u v := by
  have order : P.rate l u ≤ P.rate q u := by
    rcases later.eq_or_lt with rfl|before
    · exact le_rfl
    exact (G.real_rate_order s j q l u (h.started _) before).le
  have own := good_height_mem_band (G.room s j) (h.started _)
  have pay := budget h.nonnegative h.speed h.gap order
  have le := (later_cos_bounds_above_good G (h.first.trans_le later) own le_rfl h.accurate
    (by linarith [h.small, h.nonnegative, h.speed, h.gap])
    (by linarith [h.small, h.nonnegative, h.gap])).1
  have base : 1 / P.rate q u + M / P.rate j u + 513 / P.rate j u <
      phaseCos G s j l u ((G.room s j).good u) := pay.trans_le le
  linarith [(abs_le.mp (h.variation later low high width)).1]

theorem belowGood (h : FringePhase G s j q u M)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    v < (G.room s q).good u := by
  by_contra! no
  have hi := h.cosineHigh le_rfl h.base.2.le le_rfl (no.trans width)
  unfold phaseCos at hi
  rw [G.good_equation s q u (h.started _)] at hi
  exact (not_lt_of_ge ((div_le_div_of_nonneg_right h.later (h.positive _).le).trans
    (le_add_of_nonneg_right (div_nonneg h.nonnegative (h.positive _).le)))) hi

theorem room (h : FringePhase G s j q u M) (low : (G.room s j).good u ≤ v)
    (width : v ≤ (G.room s j).good u + 256 / P.rate j u ^ 2) :
    atHeight s u v ∈ (G.room s q).belowSide := by
  have high := h.belowGood width
  have past := h.started q
  have mid := ((G.room s q).ordered _ past).2
  have gap := (G.room s q).collar_positive _ past
  have side := (G.room s q).side_positive _ past
  refine ⟨(atHeight_mem_band_iff _ _ _).mpr ⟨past, h.base.1.trans_le low, ?_⟩, ?_⟩
  · linarith [mid.1, mid.2]
  rw [atHeight_re, signedHeight_atHeight]
  linarith [mid.1]

#print axioms cosineHigh
#print axioms belowGood
#print axioms room

end Hilbert16.CleanRoom.Route.FringePhase
