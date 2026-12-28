import Hilbert16.Blueprint.FlagCalculus.TargetFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonClearCenters
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsPhases
/-! # Entering boundaries at retained and newly chosen joins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Clear
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- At an unheld preceding join, a smaller positive angle gives a later
entering edge when the new good point lies within the earlier band and
reads the same phase there.
Source: 02-flags.tex:581–630,672–690; 03-separation.tex:142–147,191–205. -/
theorem AngularGeometry.lower_le_of_halved_previous_angle
    (old : AngularGeometry P) (new : AngularGeometry Q)
    (rates : ∀ i u, Q.rate i u = P.rate i u)
    (sign : Bool) (j : Fin m) (positive : 0 < j.val) (u : ℝ)
    (past : new.commonStart < u) (earlier : old.commonStart < u)
    (error : old.error.value u ≤ 1 / 25) :
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    let atGood := atHeight sign u ((new.room sign prev).good u)
    2 * new.epsilon prev ≤ old.epsilon prev →
    atGood ∈ (old.room sign prev).domain →
    ((new.determination sign prev).logarithm prev atGood).im =
      ((old.determination sign prev).logarithm prev atGood).im →
    (old.room sign j).lower u ≤ (new.room sign j).lower u := by
  intro prev atGood half room phase
  have startsNew := (new.common_start sign prev).trans_lt past
  have startsOld := (old.common_start sign prev).trans_lt earlier
  have nonneg : 0 ≤ (11 / 104 : ℝ) * old.epsilon prev :=
    mul_nonneg (by norm_num) (old.epsilon_positive prev).le
  have phaseError : |ecPhase new sign prev prev u ((new.room sign prev).good u) -
      ecPhase old sign prev prev u ((new.room sign prev).good u)| ≤ 0 / (Q.rate prev u) ^ 2 := by
    change |lateralSign sign * ((new.determination sign prev).logarithm prev atGood).im -
      lateralSign sign * ((old.determination sign prev).logarithm prev atGood).im| ≤ _
    simp [phase]
  have gap := good_center_gap new old rates startsNew startsOld room error half
    (by simpa only [zero_div] using nonneg) phaseError
  have rate : 0 < Q.rate prev u := new.rates_positive sign prev u startsNew
  have width := new.collar_width_quarter sign prev u startsNew
  have small := div_le_div_of_nonneg_right (show new.epsilon prev ≤ (3 / 2) * old.epsilon prev by
    linarith [old.epsilon_positive prev, new.epsilon_positive prev]) (by positivity : 0 ≤ 4 * (Q.rate prev u) ^ 2)
  have paid : (new.room sign prev).collarWidth u ≤ (3 / 8) * old.epsilon prev / (Q.rate prev u) ^ 2 := by
    refine width.trans (small.trans_eq ?_)
    ring
  have collar : 0 < (old.room sign prev).collarWidth u := (old.room sign prev).collar_positive u startsOld
  rw [old.entering_boundary sign j positive u earlier, new.entering_boundary sign j positive u past]
  change (old.room sign prev).good u - (old.room sign prev).collarWidth u ≤
    (new.room sign prev).good u - (new.room sign prev).collarWidth u
  linarith

#print axioms AngularGeometry.lower_le_of_halved_previous_angle

end Hilbert16.Blueprint
