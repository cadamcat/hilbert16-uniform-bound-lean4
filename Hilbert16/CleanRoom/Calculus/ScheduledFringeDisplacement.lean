import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.CleanRoom.Calculus.ScheduledFringeVariation
import Hilbert16.CleanRoom.Calculus.ScheduledFringeVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringeWalk
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
/-! # The real scale displacement at an entering fringe

Use the vertical estimate up to the point, including the jumps
of the retained logarithm at all preceding good contours.
Source: `02-flags.tex:355–360,389–404`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q l : Fin m} {M D : ℝ} {z : ℂ}

def fringeMultiplier (m : ℕ) (D : ℝ) : ℝ := Real.exp 1 * (3 * (D + 1) + m)

set_option maxHeartbeats 1600000 in
theorem FringePhase.displacement (h : FringePhase G s j q z.re M) (ctrl : G.constant ≤ D)
    (speed : 1 ≤ P.rate l z.re) (later : q ≤ l) (low : (G.room s j).good z.re ≤ signedHeight s z)
    (width : signedHeight s z ≤ (G.room s j).good z.re + 256 / P.rate j z.re ^ 2)
    (anchor : ∀ t : Fin m, t.val = 0 → verticalReal G s t l z.re 0 = P.referenceLog l z.re)
    (jump : ∀ p t : Fin m, p.val + 1 = t.val → t ≤ q →
      |verticalReal G s t l z.re ((G.room s p).good z.re) -
        verticalReal G s p l z.re ((G.room s p).good z.re)| ≤ 1 / P.rate j z.re) :
    |((G.determination s q).scale l z).re - Real.exp (P.referenceLog l z.re)| ≤
      fringeMultiplier m D / P.rate j z.re * (Real.exp (P.referenceLog l z.re) * P.rate l z.re) := by
  let L := (G.determination s q).logarithm l z
  have pos := (((G.room s j).collar_small _ (h.started j)).1.le.trans low)
  have short := h.heightCost ctrl width
  have inside := (h.room low width).1
  have diff := verticalReal_bound later h.past (by linarith [h.accurate]) anchor jump inside pos
    (fun p step => by rwa [show p = j from Fin.ext (by have := h.next; omega)])
  unfold verticalReal at diff
  rw [atHeight_signedHeight] at inside diff
  have high : L.re ≤ P.referenceLog l z.re + 1 := by
    have le := (abs_le.mp (G.angular_real s q l z later inside)).2
    unfold L
    linarith [h.accurate]
  have angle : |L.im| ≤ 2 * signedHeight s z * P.rate l z.re := by
    have appr := G.angular_imaginary s q l z later inside
    have tri := abs_add_le (L.im - z.im * P.rate l z.re) (z.im * P.rate l z.re)
    rw [sub_add_cancel, abs_mul, abs_of_pos (h.positive _), abs_im_eq_signedHeight pos] at tri
    rw [abs_im_eq_signedHeight pos] at appr
    have bd := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left pos (by linarith [h.accurate] : G.error.value z.re ≤ 1)) (h.positive l).le
    unfold L at *
    linarith
  have total : |L.re - P.referenceLog l z.re| + |L.im| ≤
      (3 * (D + 1) + m) / P.rate j z.re * P.rate l z.re := by
    have count : (q.val : ℝ) ≤ (m : ℝ) * P.rate l z.re :=
      (show (q.val : ℝ) ≤ m by exact_mod_cast q.isLt.le).trans (le_mul_of_one_le_right (by positivity) speed)
    have bd := mul_le_mul_of_nonneg_right short (h.positive l).le
    have change := mul_le_mul_of_nonneg_right count (one_div_pos.mpr (h.positive j)).le
    simp only [div_eq_mul_inv] at bd change ⊢
    unfold L at *
    simp only [div_eq_mul_inv] at diff
    linarith
  refine (realScale_difference high).trans ((mul_le_mul_of_nonneg_left total (Real.exp_pos _).le).trans_eq ?_)
  rw [Real.exp_add]
  unfold fringeMultiplier
  ring

#print axioms FringePhase.displacement

end Hilbert16.CleanRoom.Route
