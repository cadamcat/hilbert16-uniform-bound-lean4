import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.Separation.GoodPhase
/-! # Tail ratios beyond the good collar

The phase margin at the end of the short extension is more
than twice the variation of each cosine. Both determinations
therefore retain the scale ratios at the preceding good contour.
Source: `03-separation.tex:379–411,959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route.FringePhase

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q l b : Fin m} {M : ℝ} {z : ℂ}

private theorem cosCompare {x y a b : ℝ} (ab : a ≤ 2 + b) (pos : 0 ≤ x) (le : x ≤ 2 * y) :
    Real.exp a * x ≤ (2 * Real.exp 2) * (Real.exp b * y) := by
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ab) pos).trans
    ((mul_le_mul_of_nonneg_left le (Real.exp_pos _).le).trans_eq ?_)
  rw [Real.exp_add]
  ring

set_option maxHeartbeats 1300000 in
theorem compare (h : FringePhase G s j q z.re M) (big : 1026 ≤ M) (later : q ≤ l)
    (low : (G.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ (G.room s j).good z.re + 256 / P.rate j z.re ^ 2) :
    let w := atHeight s z.re ((G.room s j).good z.re)
    let x := ((G.determination s q).scale l z).re
    let y := ((G.determination s j).scale l w).re
    x ≤ (2 * Real.exp 2) * y ∧ y ≤ (2 * Real.exp 2) * x := by
  intro w x y
  have one := h.accurate
  have old := good_height_mem_band (G.room s j) (h.started j)
  have here := (h.room low width).1
  rw [atHeight_signedHeight] at here
  have xx := G.angular_real s q l z later here
  have yy := G.angular_real s j l w (h.first.trans_le later).le old
  rw [show w.re = z.re from atHeight_re _ _ _] at yy
  have diff := h.variation later low (h.belowGood width).le width
  have high := h.cosineHigh later low (h.belowGood width).le width
  unfold phaseCos at diff high
  rw [atHeight_signedHeight] at diff high
  have margin := div_le_div_of_nonneg_right big (h.positive j).le
  have extra := one_div_pos.mpr (h.positive q)
  have pos := show 0 < 513 / P.rate j z.re from div_pos (by norm_num) (h.positive _)
  have twice : 1026 / P.rate j z.re = 2 * (513 / P.rate j z.re) := by ring
  unfold x y BandDetermination.scale
  rw [Complex.exp_re, Complex.exp_re]
  obtain ⟨left, right⟩ := abs_le.mp diff
  obtain ⟨xl, xr⟩ := abs_le.mp xx
  obtain ⟨yl, yr⟩ := abs_le.mp yy
  unfold w at *
  constructor <;> apply cosCompare <;> linarith

theorem ratio (h : FringePhase G s j q z.re M) (big : 1026 ≤ M) (later : q ≤ b) (lt : b < l)
    (low : (G.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ (G.room s j).good z.re + 256 / P.rate j z.re ^ 2) :
    ((G.determination s q).scale l z).re ≤
      (2 * Real.exp 2) ^ 2 * G.error.value z.re * ((G.determination s q).scale b z).re := by
  let w := atHeight s z.re ((G.room s j).good z.re)
  have hit : w ∈ (G.room s j).fringe := by
    refine ⟨good_height_mem_band _ (h.started _), ?_, ?_⟩
    · simp only [w, signedHeight_atHeight, atHeight_re]
      exact sub_lt_self _ ((G.room s j).collar_positive _ (h.started _))
    simp only [w, signedHeight_atHeight, atHeight_re]
    linarith [((G.room s j).ordered _ (h.started _)).2.1, (G.room s j).collar_positive _ (h.started _),
      (G.room s j).side_positive _ (h.started _)]
  have old := G.later_ratio s j b l w (h.first.trans_le later) lt hit
  rw [show w.re = z.re from atHeight_re _ _ _] at old
  have bd := old.trans (mul_le_mul_of_nonneg_left (h.compare big later low width).2
    (G.error.nonnegative _))
  exact (h.compare big (later.trans lt.le) low width).1.trans
    ((mul_le_mul_of_nonneg_left bd (by positivity : 0 ≤ 2 * Real.exp 2)).trans_eq (by ring))

#print axioms compare
#print axioms ratio

end Hilbert16.CleanRoom.Route.FringePhase
