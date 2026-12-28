import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.BandSegments
import Hilbert16.CleanRoom.Calculus.EarlierStart
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.Separation.GoodPhase
/-! # The prescribed good height at the terminal free node
Source: `02-flags.tex:289–296,581–619`; `03-separation.tex:115–124`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The terminal good height at a prescribed cosine angle, written in the
free clock coordinate. This formula extends continuously through a cut. -/
def terminalFreeGoodHeight (epsilon t : ℝ) : ℝ :=
  Real.arcsin (Real.arccos (epsilon / Real.exp t) / Real.exp t)

theorem terminalFreeGoodHeight_continuous (epsilon : ℝ) : Continuous (terminalFreeGoodHeight epsilon) :=
  Real.continuous_arcsin.comp
    ((Real.continuous_arccos.comp (continuous_const.div Real.continuous_exp fun t => (Real.exp_pos t).ne')).div
      Real.continuous_exp fun t => (Real.exp_pos t).ne')

/-- Any point of the terminal room with the prescribed cosine and principal
phase is at the explicit good height. The angular speed puts its signed
height in the principal range of sine. -/
theorem eq_terminalFreeGoodHeight (G : AngularGeometry P) (rules : FollowsFreeRules P)
    {sign : Bool} {j : Fin m} {t v epsilon : ℝ} (terminal : j.val + 1 = m)
    (room : atHeight sign t v ∈ (G.room sign j).domain) (v0 : 0 ≤ v)
    (error : G.error.value t ≤ 1 / 2) (fast : 2 ≤ P.rate j t)
    (phase : 0 < signedPhase G sign j j t v ∧ signedPhase G sign j j t v < Real.pi / 2)
    (cosine : Real.cos (signedPhase G sign j j t v) = epsilon / P.rate j t) :
    v = terminalFreeGoodHeight epsilon t := by
  have jEq : j = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
  have past : P.start < t := by
    have started := room.1
    rw [atHeight_re, G.common_start] at started
    exact G.path_start.trans_lt started
  have rate : P.rate j t = Real.exp t := jEq.symm ▸ P.rate_smallest past
  have free : j ∈ Set.range F.freeNode := jEq.symm ▸ P.smallest_free
  obtain ⟨l, equal⟩ := free
  have log : (G.determination sign j).logarithm j (atHeight sign t v) =
      Complex.exp (atHeight sign t v) := by
    have h := (G.determination sign j).free_identity _ (G.domain_inside sign j room) l
    rw [equal] at h
    exact h.trans (P.smallest_clock rules (equal.trans jEq) _)
  have phaseEq : signedPhase G sign j j t v = Real.exp t * Real.sin v := by
    unfold signedPhase
    rw [log, Complex.exp_im, atHeight_re, atHeight_im]
    cases sign <;> simp [lateralSign, Real.sin_neg]
  have estimate := G.angular_imaginary sign j j (atHeight sign t v) le_rfl room
  rw [atHeight_im, atHeight_re] at estimate
  have bound : |signedPhase G sign j j t v - v * P.rate j t| ≤ G.error.value t * v * P.rate j t := by
    cases sign
    · simp only [lateralSign, Bool.false_eq_true, if_false, neg_one_mul, abs_neg, abs_of_nonneg v0] at estimate
      simp only [signedPhase, lateralSign, Bool.false_eq_true, if_false, neg_one_mul]
      let x := ((G.determination false j).logarithm j (atHeight false t v)).im
      change |x - (-v) * P.rate j t| ≤ _ at estimate
      change |-x - v * P.rate j t| ≤ _
      calc
        |-x - v * P.rate j t| = |x - (-v) * P.rate j t| := by
          rw [← abs_neg (x - (-v) * P.rate j t)]
          congr 1
          ring
        _ ≤ _ := estimate
    · simpa only [signedPhase, lateralSign, ite_true, one_mul, abs_of_nonneg v0] using estimate
  have half : G.error.value t * v * P.rate j t ≤ (1 / 2) * v * P.rate j t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right error v0) (by linarith)
  have scale : v ≤ (1 / 2) * v * P.rate j t := by
    nlinarith only [mul_le_mul_of_nonneg_left fast v0]
  have angle : v < Real.pi / 2 := by
    linarith only [phase.2, scale, half, (abs_le.mp bound).1]
  have invert : Real.arccos (epsilon / Real.exp t) = signedPhase G sign j j t v := by
    rw [← rate, ← cosine, Real.arccos_cos phase.1.le (phase.2.le.trans (by linarith [Real.pi_pos]))]
  unfold terminalFreeGoodHeight
  rw [invert, phaseEq, mul_div_cancel_left₀ _ (Real.exp_pos t).ne',
    Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ v) angle.le]

#print axioms terminalFreeGoodHeight_continuous
#print axioms eq_terminalFreeGoodHeight

end Hilbert16.CleanRoom
