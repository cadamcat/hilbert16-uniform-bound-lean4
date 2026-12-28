import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Boundedness of power-clock passage argument sets

Every coordinate of a packed argument in the set is bounded: the increment by
its bound, the ratio by the exponential of the ratio bound, the start
profiles and the ordinary block by the factor room at time zero, and the
start state by the factor room.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε)

/-
Proof sketch. Put `R := N.factor.radius + ‖N.factor.center‖ + |inc0| + Real.exp Λ`.
Use `Metric.isBounded_iff_subset_closedBall 0` (or `isBounded_iff_forall_norm_le`) and
`pi_norm_le_iff_of_nonneg`: for `y` in the set, every coordinate `|y i| ≤ R`. Split `i` with
`Fin.addCases` along `1 + 1 + r + k + 1 = ((1 + 1 + r) + k) + 1`:
* the increment `y (castAdd .. 0) = cpInc (blk1 _ 1 y)`, bounded by `inc0`;
* the ratio `cpRatio (blk1 _ 1 y) ≤ Real.exp Λ` and `≥ exp (-Λ) > 0`;
* at `s = 0`, `clockProfiles μ c 0 Y = Y` (since `1 + (c - 1) * 0 = 1` and `Real.one_rpow`), so
  `‖complexify (Fin.append (cpOrd ..) (cpStart ..)) - boxOrdCenter N‖ ≤ radius`; each coordinate
  `|x| = ‖(x : ℂ)‖ ≤ ‖(x : ℂ) - c‖ + ‖c‖ ≤ radius + ‖N.factor.center‖` (`norm_le_pi_norm`,
  `boxOrdCenter` coordinates are coordinates of `N.factor.center`);
* the start state `blk2 _ 1 y 0` likewise from the last condition.
-/

private theorem real_coord_abs_le_of_complex_bound {n : ℕ} (x : Space n)
    (c : ComplexSpace n) (radius : ℝ)
    (h : ‖complexify x - c‖ ≤ radius) (i : Fin n) :
    |x i| ≤ radius + ‖c‖ := by
  have hcoord : ‖complexify x i - c i‖ ≤ radius :=
    (norm_le_pi_norm (complexify x - c) i).trans h
  calc
    |x i| = ‖(x i : ℂ)‖ := by simp
    _ = ‖((x i : ℂ) - c i) + c i‖ := by congr 1 <;> ring
    _ ≤ ‖(x i : ℂ) - c i‖ + ‖c i‖ := norm_add_le _ _
    _ ≤ radius + ‖c‖ := add_le_add hcoord (norm_le_pi_norm c i)

theorem clockSet_isBounded (inc0 Λ : ℝ) : Bornology.IsBounded (clockSet N inc0 Λ) := by
  let R : ℝ := N.factor.radius + ‖N.factor.center‖ + |inc0| + Real.exp Λ
  have hR : 0 ≤ R := by
    dsimp [R]
    have hr := N.factor.radius_positive.le
    exact add_nonneg (add_nonneg (add_nonneg hr (norm_nonneg _)) (abs_nonneg _))
      (Real.exp_pos _).le
  have hcenter : ‖boxOrdCenter N‖ ≤ ‖N.factor.center‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact norm_le_pi_norm N.factor.center (Fin.castAdd 1 i)
  have hroomBase : N.factor.radius + ‖N.factor.center‖ ≤ R := by
    dsimp [R]
    have hr := N.factor.radius_positive.le
    have hc := norm_nonneg N.factor.center
    have hi := abs_nonneg inc0
    have he := (Real.exp_pos Λ).le
    linarith
  have hincBase : |inc0| ≤ R := by
    dsimp [R]
    have hr := N.factor.radius_positive.le
    have hc := norm_nonneg N.factor.center
    have he := (Real.exp_pos Λ).le
    linarith
  have hexpBase : Real.exp Λ ≤ R := by
    dsimp [R]
    have hr := N.factor.radius_positive.le
    have hc := norm_nonneg N.factor.center
    have hi := abs_nonneg inc0
    linarith
  have hcoordinateBase : N.factor.radius + ‖boxOrdCenter N‖ ≤ R :=
    (add_le_add_right hcenter N.factor.radius).trans hroomBase
  apply (isBounded_closedBall (x := (0 : Space (1 + 1 + N.profiles.count +
      N.factor.ordinaryCount + 1))) (r := R)).subset
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs]
  have hprofiles :
      ‖complexify (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y))) -
          boxOrdCenter N‖ ≤ N.factor.radius := by
    have h := hy.2.2.1 0 ⟨le_rfl, zero_le_one⟩
    have hzero : clockProfiles (boxμ N) (cpRatio (blk1 _ 1 y)) 0
        (cpStart (blk1 _ 1 y)) = cpStart (blk1 _ 1 y) := by
      funext j
      simp [clockProfiles]
    rw [hzero] at h
    exact h
  refine Fin.lastCases ?_ (fun q => ?_) i
  · have hstate := hy.2.2.2
    have hc : ‖N.factor.center (Fin.last _)‖ ≤ ‖N.factor.center‖ :=
      norm_le_pi_norm N.factor.center (Fin.last _)
    have hz : |blk2 _ 1 y 0| ≤ N.factor.radius + ‖N.factor.center‖ := by
      calc
        |blk2 _ 1 y 0| = ‖((blk2 _ 1 y 0 : ℝ) : ℂ)‖ := by simp
        _ = ‖(((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)) +
            N.factor.center (Fin.last _)‖ := by congr 1 <;> ring
        _ ≤ ‖((blk2 _ 1 y 0 : ℝ) : ℂ) - N.factor.center (Fin.last _)‖ +
            ‖N.factor.center (Fin.last _)‖ := norm_add_le _ _
        _ ≤ N.factor.radius + ‖N.factor.center‖ := add_le_add hstate hc
    exact hz.trans hroomBase
  · rw [Fin.castSucc]
    change |(blk1 _ 1 y) q| ≤ R
    refine Fin.addCases (fun q => ?_) (fun l => ?_) q
    · refine Fin.addCases (fun q => ?_) (fun j => ?_) q
      · refine Fin.addCases (fun t => ?_) (fun t => ?_) q
        · have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
          subst t
          have hi : |cpInc (blk1 _ 1 y)| ≤ inc0 := hy.1
          have hi' : |cpInc (blk1 _ 1 y)| ≤ |inc0| := hi.trans (le_abs_self inc0)
          simpa [cpInc, blk1] using hi'.trans hincBase
        · have ht : t = (0 : Fin 1) := Subsingleton.elim _ _
          subst t
          have hr : cpRatio (blk1 _ 1 y) ≤ Real.exp Λ := hy.2.1.2
          have hpos : 0 ≤ cpRatio (blk1 _ 1 y) :=
            le_trans (Real.exp_pos (-Λ)).le hy.2.1.1
          have hrabs : |cpRatio (blk1 _ 1 y)| ≤ Real.exp Λ :=
            abs_le.mpr ⟨by linarith [hpos, (Real.exp_pos Λ).le], hr⟩
          simpa [cpRatio, blk1] using hrabs.trans hexpBase
      · have hcoord := real_coord_abs_le_of_complex_bound
          (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
          (boxOrdCenter N) N.factor.radius hprofiles (Fin.natAdd N.factor.ordinaryCount j)
        have hvalue :
            (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
              (Fin.natAdd N.factor.ordinaryCount j) = cpStart (blk1 _ 1 y) j := by
          simp
        rw [hvalue] at hcoord
        exact hcoord.trans hcoordinateBase
    · have hcoord := real_coord_abs_le_of_complex_bound
        (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
        (boxOrdCenter N) N.factor.radius hprofiles (Fin.castAdd N.profiles.count l)
      have hvalue :
          (Fin.append (cpOrd (blk1 _ 1 y)) (cpStart (blk1 _ 1 y)))
            (Fin.castAdd N.profiles.count l) = cpOrd (blk1 _ 1 y) l := by
        simp
      rw [hvalue] at hcoord
      exact hcoord.trans hcoordinateBase

end Hilbert16.BoxKernels
