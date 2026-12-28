import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringeHeight
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRates
import Hilbert16.CleanRoom.Calculus.ScheduledFringeTransfer
/-! # The short horizontal interval for transferring a collar estimate

A radius of fixed size in units of the inverse squared speed gives
both the room below the target and an upper height bound on the disc.
Source: `02-flags.tex:305–336,581–634`, `03-separation.tex:959–1058`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q : Fin m} {z v : ℂ} {u : ℝ}

def fringeRadius (P : FreePath F) (j : Fin m) (t : ℝ) := 128 / P.rate j t ^ 2

structure FringeColumn (G : AngularGeometry P) (s : Bool) (j : Fin m) (z : ℂ) : Prop
    extends FringeInterval G j z.re (fringeRadius P j z.re) where
  hit : z ∈ (G.room s j).fringe
  precise : G.error.value z.re ≤ 1 / 2
  angle : G.epsilon j ≤ 1
  slope : ∀ t, |t - z.re| ≤ fringeRadius P j z.re → |deriv (G.room s j).good t| ≤ 1 / 128

namespace FringeColumn

theorem height (h : FringeColumn G s j z) (near : |u - z.re| ≤ fringeRadius P j z.re) :
    signedHeight s z ≤ (G.room s j).good u + fringeRadius P j z.re / 8 := by
  let R := G.room s j
  have diff (t : ℝ) (ht : |t - z.re| ≤ fringeRadius P j z.re) : HasDerivAt R.good (deriv R.good t) t := by
    have past : R.start < t := by unfold R; rw [G.common_start]; exact h.past _ ht
    exact ((R.smooth_good.differentiableOn (by simp) _ past).differentiableAt
      (isOpen_Ioi.mem_nhds past)).hasDerivAt
  have le := fringeVariation h.positive diff h.slope near
  have variation := le.trans (mul_le_mul_of_nonneg_left near (by norm_num : (0 : ℝ) ≤ 1 / 128))
  have small : 4 * G.epsilon j / P.rate j z.re ^ 2 ≤ fringeRadius P j z.re / 32 := by
    rw [fringeRadius, div_right_comm (128 : ℝ)]
    exact div_le_div_of_nonneg_right (by linarith [h.angle]) (sq_nonneg _)
  have last := fringeHeight h.hit.1 h.precise
  change signedHeight s z ≤ R.good u + _
  change signedHeight s z ≤ R.good z.re + _ at last
  linarith [(abs_le.mp variation).1, h.positive]

theorem room (h : FringeColumn G s j z) (next : j.val + 1 = q.val)
    (near : |u - z.re| ≤ fringeRadius P j z.re) :
    signedHeight s z ≤ fringeFloor G s j q u + fringeRadius P j z.re / 8 := by
  rw [fringeFloor_eq _ _ next (h.past _ near)]
  exact (h.height near).trans (add_le_add (le_add_of_nonneg_right
    ((G.room s j).collar_positive u (by rw [G.common_start]; exact h.past _ near)).le) le_rfl)

theorem discHeight (h : FringeColumn G s j z) (near : ‖v - z‖ ≤ fringeRadius P j z.re) :
    signedHeight s v ≤ (G.room s j).good v.re + 256 / P.rate j v.re ^ 2 := by
  have hu : |v.re - z.re| ≤ fringeRadius P j z.re := (Complex.abs_re_le_norm (v - z)).trans near
  have shift : signedHeight s v - signedHeight s z ≤ fringeRadius P j z.re := by
    have le := (Complex.abs_im_le_norm (v - z)).trans near
    rw [Complex.sub_im] at le
    cases s <;> simp only [signedHeight, lateralSign, Bool.false_eq_true, ↓reduceIte,
      one_mul, neg_one_mul] <;> linarith [(abs_le.mp le).1, (abs_le.mp le).2]
  have high := (h.toFringeInterval.rate hu).2
  have p := G.rates_positive s j z.re h.hit.1.1
  have q := G.rates_positive s j v.re (by rw [G.common_start]; exact h.past _ hu)
  have span : 9 / 8 * fringeRadius P j z.re ≤ 256 / P.rate j v.re ^ 2 := by
    rw [fringeRadius, ← mul_div_assoc, div_le_div_iff₀ (sq_pos_of_pos p) (sq_pos_of_pos q)]
    nlinarith [pow_le_pow_left₀ q.le high 2, sq_nonneg (P.rate j z.re)]
  linarith [h.height hu]

#print axioms height
#print axioms room
#print axioms discHeight

end FringeColumn
end Hilbert16.CleanRoom.Route
