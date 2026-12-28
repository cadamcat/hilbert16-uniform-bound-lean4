import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskCutoff
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedAngularGapJets
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeComparableGapDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeDependentDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeFreeGapJets
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
/-! # Common finite jets of the actual native signed gaps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- Adjacent actual gaps, followed by telescoping in the same native
determination, bound every finite signed gap jet. All scalar
cutoffs and constants are chosen before the native test.
Source: `02-flags.tex:369–385,409–424,426–505,508–552`. -/
theorem nativeGapJets (F : FlagSignature m k) {width M C : ℝ} (widthPositive : 0 < width)
    (Cnonnegative : 0 ≤ C) (power rank : ℕ) (powerPositive : 1 ≤ power) :
    ∃ (floor K : ℝ), 1 ≤ floor ∧ 0 < K ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ u v : ℝ, P.anchor - B ≤ u → D.domain = interpolationStrip width →
          (∀ i, AnalyticOnNhd ℂ (D.logarithm i) D.domain) →
          (∀ i, D.background u i = (P.referenceBackground u i : ℂ)) →
          (∀ z ∈ D.domain, ∀ i, ‖D.background z i‖ ≤ M) →
          (∀ i, floor ≤ P.referenceLog i u) →
          (∀ i j, i < j → floor ≤ P.referenceLog i u - P.referenceLog j u) →
          (∀ i j, j.val = i.val + 1 → PreparedAdjacentGapScale P i j u) →
          (∀ i, ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ power),
            ‖D.logarithm i w‖ ≤ C * P.referenceLog i u) →
          ∀ band : Fin m, |v| ≤ 8 / P.referenceLog band u →
          let z := (u : ℂ) + Complex.I * (v : ℂ)
          z ∈ D.domain → ∀ i j, band ≤ i → i < j →
            ‖iteratedDeriv rank (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
              K * (P.referenceLog i u - P.referenceLog j u) *
                (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ ((power + 3) * rank) := by
  classical
  obtain ⟨diskFloor, diskOne, diskPay⟩ := preparedAngularDisk_cutoff (power + 3)
  obtain ⟨freeFloor, freeK, _, freeKPositive, freeJet⟩ :=
    nativeFreeGapJets F widthPositive Cnonnegative power rank powerPositive
  let signed (p : Fin m × Fin m × Fin m) :=
    F.coefficient p.1 p.2.2 - F.coefficient p.2.1 p.2.2
  let affineCut (p : Fin m × Fin m × Fin m) := 2 * (1 + C) * (1 + |Real.log (signed p / 4)|) ^ (power + 1)
  let budgets : Finset ℝ := {2 / width, 2 * M, (1 + Real.log 6) ^ power} ∪ Finset.univ.image affineCut
  have inhabited : budgets.Nonempty := ⟨2 / width, by simp [budgets]⟩
  let threshold := budgets.max' inhabited
  have pay {x : ℝ} (mem : x ∈ budgets) : x ≤ threshold := Finset.le_max' budgets x mem
  let affineConstant (p : Fin m × Fin m × Fin m) :=
    1 + 4 * Real.exp 1 * (∑ l, |F.coefficient p.1 l - F.coefficient p.2.1 l|) / signed p
  let constants : Finset ℝ := {1, 12 * C} ∪ Finset.univ.image affineConstant
  have constantNonempty : constants.Nonempty := ⟨1, by simp [constants]⟩
  let size := constants.max' constantNonempty
  have sizePay {x : ℝ} (mem : x ∈ constants) : x ≤ size := Finset.le_max' constants x mem
  have sizeNonnegative := zero_le_one.trans (sizePay (by simp [constants]))
  let K := max freeK ((rank.factorial : ℝ) * size * 2 ^ rank)
  have Kpositive : 0 < K := freeKPositive.trans_le (le_max_left _ _)
  let floor := max diskFloor (max freeFloor (Real.exp threshold))
  have floorOne := diskOne.trans (le_max_left diskFloor (max freeFloor (Real.exp threshold)))
  refine ⟨floor, K, floorOne, Kpositive, ?_⟩
  intro P D A q B η rules backstep u v forward domain analytic realBackground bg rows gaps modes nodeBound band
    height z hit
  let f (i : Fin m) := P.referenceLog i u
  let disk (x : ℝ) (order : ℕ) := closedBall (u : ℂ) (1 / (1 + Real.log x) ^ order)
  have past := backstep.trans_le forward
  have re : z.re = u := by simp [z, Complex.mul_re]
  have atReal : (u : ℂ) ∈ D.domain := by
    rw [domain]
    simpa [interpolationStrip] using widthPositive
  have one (i : Fin m) : 1 ≤ f i := floorOne.trans (rows i)
  have lower (x : ℝ) (hx : floor ≤ x) : threshold ≤ x :=
    (by linarith only [Real.add_one_le_exp threshold] : threshold ≤ Real.exp threshold).trans
      (((le_max_right freeFloor _).trans (le_max_right diskFloor _)).trans hx)
  have logReady (x : ℝ) (hx : floor ≤ x) : threshold ≤ Real.log x := by
    have budget : Real.exp threshold ≤ x := ((le_max_right freeFloor _).trans (le_max_right diskFloor _)).trans hx
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) budget
  have realOrder (i j : Fin m) (order : i ≤ j) : f j ≤ f i := by
    rcases order.lt_or_eq with before | same
    · exact sub_nonneg.mp ((zero_le_one.trans floorOne).trans (gaps i j before))
    · rw [same]
  have room (x : ℝ) (hx : floor ≤ x) {p : ℕ} (pPositive : 1 ≤ p) : disk x p ⊆ D.domain := by
    rw [domain]
    have cut := pay (by simp [budgets] : 2 / width ∈ budgets)
    exact preparedLogDisk_subset_nativeStrip widthPositive (by linarith only [cut, logReady x hx])
      (floorOne.trans hx) pPositive
  have adjacent (i j : Fin m) (kept : band ≤ i) (next : j.val = i.val + 1) :
      ‖iteratedDeriv rank (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
        K * (f i - f j) * (1 + Real.log (f i - f j)) ^ ((power + 3) * rank) := by
    let gap := f i - f j
    have adjacentOrder : i < j := Fin.lt_def.mpr (by omega)
    have gapLarge : floor ≤ gap := gaps i j adjacentOrder
    have gapOne := floorOne.trans gapLarge
    have gapPositive := zero_lt_one.trans_le gapOne
    have heightI : |v| ≤ 8 / f i :=
      height.trans (div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le (one i)) (realOrder _ _ kept))
    have heightGap : |v| ≤ 8 / gap :=
      heightI.trans (div_le_div_of_nonneg_left (by norm_num) gapPositive (sub_le_self _ (zero_le_one.trans (one j))))
    have fit : z ∈ closedBall (u : ℂ) (1 / (1 + Real.log gap) ^ (power + 3) / 2) :=
      angularSegment_mem_preparedLogDisk (power + 3) gapOne (by linarith only [gapOne]) (by norm_num) heightGap
        (by have := diskPay gap ((le_max_left _ _).trans gapLarge); linarith only [this])
    let G := fun w => D.logarithm i w - D.logarithm j w
    have analyticG : AnalyticOnNhd ℂ G (disk gap (power + 3)) := fun w hw =>
      (analytic i w (room gap gapLarge (by omega) hw)).sub (analytic j w (room gap gapLarge (by omega) hw))
    have cauchy (bound : ∀ w ∈ disk gap (power + 3), ‖G w‖ ≤ size * gap) :
        ‖iteratedDeriv rank G z‖ ≤ K * gap * (1 + Real.log gap) ^ ((power + 3) * rank) := by
      have estimate := norm_iteratedDeriv_le_of_preparedLogDisk gapOne sizeNonnegative
        (power + 3) rank analyticG bound fit rank le_rfl
      have h := le_max_right freeK ((rank.factorial : ℝ) * size * 2 ^ rank)
      exact estimate.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h gapPositive.le)
        (pow_nonneg (by linarith only [Real.log_nonneg gapOne]) _))
    rcases modes i j next with ⟨freeI, freeJ⟩ | ⟨iLe, jLe⟩ | ⟨depI, depJ, c, after, positive, removed, leading⟩
    · obtain ⟨l, rfl⟩ := freeI
      obtain ⟨j', rfl⟩ := freeJ
      have estimate := freeJet P D A q B η rules backstep next u v forward domain analytic
        (fun l => (le_max_left freeFloor _).trans ((le_max_right diskFloor _).trans (rows l)))
        realOrder nodeBound heightI ((le_max_left freeFloor _).trans ((le_max_right diskFloor _).trans gapLarge)) hit
      exact estimate.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) gapPositive.le)
        (pow_nonneg (by linarith only [Real.log_nonneg gapOne]) _))
    · apply cauchy
      intro w hw
      have cutoff : (1 + Real.log 6) ^ power ≤ 1 + Real.log gap := by
        have cut := pay (by simp [budgets] : (1 + Real.log 6) ^ power ∈ budgets)
        linarith only [cut, logReady _ gapLarge]
      have inside := preparedLogDisk_mono (u : ℂ) gapOne le_rfl (show power + 1 ≤ power + 3 by omega) hw
      have bound := BandDetermination.comparableGap_bound_on_preparedDisk D Cnonnegative
        (one i) (one j) power (nodeBound i) (nodeBound j) gapOne iLe jLe cutoff w inside
      exact bound.trans (mul_le_mul_of_nonneg_right (sizePay (by simp [constants])) gapPositive.le)
    · apply cauchy
      intro w hw
      have inside := preparedLogDisk_mono (u : ℂ) gapOne le_rfl (show power + 2 ≤ power + 3 by omega) hw
      have hroom := room gap gapLarge (show 1 ≤ power + 2 by omega)
      have bgBound (w : ℂ) (hw : w ∈ disk gap (power + 2)) : ‖D.background w i - D.background w j‖ ≤ gap := by
        have sum := add_le_add (bg w (hroom hw) i) (bg w (hroom hw) j)
        have mass := (pay (by simp [budgets] : 2 * M ∈ budgets)).trans (lower _ gapLarge)
        exact (norm_sub_le _ _).trans (by linarith only [sum, mass])
      have cutoff : affineCut (i, j, c) ≤ 1 + Real.log gap := by
        have cut := pay (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(i,j,c), Finset.mem_univ _, rfl⟩)))
        linarith only [cut, logReady _ gapLarge]
      have bound := BandDetermination.dependentGap_bound_on_preparedDisk D depI depJ Cnonnegative past atReal
        realBackground (fun j order => ⟨one j, realOrder _ _ order⟩) positive removed power
        (fun j order => (analytic j).mono (room (f j) (rows j) powerPositive)) (fun j order => nodeBound j)
        gapOne leading cutoff hroom bgBound w inside
      have const : affineConstant (i, j, c) ≤ size :=
        sizePay (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(i,j,c), Finset.mem_univ _, rfl⟩)))
      exact bound.trans (mul_le_mul_of_nonneg_right const gapPositive.le)
  intro i j kept ordered
  have result := BandDetermination.norm_gapJet_le_of_adjacent D hit analytic band rank ((power + 3) * rank)
    Kpositive.le (by
      rw [re]
      exact fun i j ordered => floorOne.trans (gaps i j ordered)) (by rw [re]; exact adjacent) i j kept ordered
  simpa only [re] using result

#print axioms nativeGapJets

end Hilbert16.CleanRoom
