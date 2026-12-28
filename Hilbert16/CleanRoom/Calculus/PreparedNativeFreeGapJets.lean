import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskCutoff
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedCapCorrectionDisk
import Hilbert16.CleanRoom.Calculus.PreparedCapLargeDisk
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedCapSmallGapJet
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerDisk
import Hilbert16.CleanRoom.Calculus.PreparedLogDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
/-! # The finite angular jet of a retained free gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Consecutive free logarithms have their finite signed gap estimates
on the native angular range. A large cap uses its own gap disk. A small
cap pays its correction on the terminal disk, leaving the explicit
uncapped increment in its exact form.
Source: `02-flags.tex:289–322,426–447,508–552`. -/
theorem nativeFreeGapJets (F : FlagSignature m k) {width C : ℝ} (widthPositive : 0 < width)
    (Cnonnegative : 0 ≤ C) (power rank : ℕ) (powerPositive : 1 ≤ power) :
    ∃ (floor K : ℝ), 1 ≤ floor ∧ 0 < K ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ {l next : Fin k}, (F.freeNode next).val = (F.freeNode l).val + 1 →
          ∀ u v : ℝ, P.anchor - B ≤ u → D.domain = interpolationStrip width →
          (∀ i, AnalyticOnNhd ℂ (D.logarithm i) D.domain) →
          (∀ i, floor ≤ P.referenceLog i u) →
          (∀ i j, i ≤ j → P.referenceLog j u ≤ P.referenceLog i u) →
          (∀ i, ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ power),
            ‖D.logarithm i w‖ ≤ C * P.referenceLog i u) →
          |v| ≤ 8 / P.referenceLog (F.freeNode l) u →
          let gap := P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode next) u
          let z := (u : ℂ) + Complex.I * (v : ℂ)
          floor ≤ gap → z ∈ D.domain →
            ‖iteratedDeriv rank (fun w => D.logarithm (F.freeNode l) w - D.logarithm (F.freeNode next) w) z‖ ≤
              K * gap * (1 + Real.log gap) ^ ((power + 3) * rank) := by
  obtain ⟨diskFloor, diskOne, diskPay⟩ := preparedAngularDisk_cutoff (power + 3)
  let N := (rank.factorial : ℝ) * (Real.exp 1 * 2 ^ rank)
  obtain ⟨smallFloor, smallPay⟩ := preparedCap_polylog_mul_exp_le_one (show 0 ≤ N by dsimp only [N]; positivity)
    (show (0 : ℝ) < 1 / 16 by norm_num) ((power + 1) * rank)
  let capCut := 2 * (1 + 8 * C) * (1 + |Real.log (1 / 2)|) ^ (power + 2)
  let budgets : Finset ℝ :=
    {4, 2 / width, 16 * (1 + C), (1 + Real.log 2) ^ power + Real.log 2, capCut}
  have inhabited : budgets.Nonempty := ⟨4, by simp [budgets]⟩
  let threshold := budgets.max' inhabited
  have pay {x : ℝ} (mem : x ∈ budgets) : x ≤ threshold := Finset.le_max' budgets x mem
  let floor := max diskFloor (max smallFloor (max 8 (Real.exp threshold)))
  let K := max (2 * (1 + Real.exp 1)) ((rank.factorial : ℝ) * (4 * Real.exp 1) * 2 ^ rank)
  have Kpos : 0 < K := (by positivity : 0 < 2 * (1 + Real.exp 1)).trans_le (le_max_left _ _)
  have floorOne : 1 ≤ floor := diskOne.trans (le_max_left _ _)
  refine ⟨floor, K, floorOne, Kpos, ?_⟩
  intro P D A q B η rules backstep l next consecutive u v forward domain analytic rows ordering nodeBound
    height gap z gapLarge hit
  have rules' : FollowsFreeRules P := ⟨A, q, B, η, rules⟩
  have past := backstep.trans_le forward
  let f (i : Fin m) := P.referenceLog i u
  let disk (x : ℝ) (p : ℕ) := closedBall (u : ℂ) (1 / (1 + Real.log x) ^ p)
  have one (i : Fin m) : 1 ≤ f i := floorOne.trans (rows i)
  have gapOne := floorOne.trans gapLarge
  have logReady (x : ℝ) (large : floor ≤ x) : threshold ≤ Real.log x := by
    have budget : Real.exp threshold ≤ x :=
      ((le_max_right 8 _).trans ((le_max_right smallFloor _).trans (le_max_right diskFloor _))).trans large
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) budget
  have fit (x : ℝ) (large : floor ≤ x) (leNode : x ≤ f (F.freeNode l)) :
      z ∈ closedBall (u : ℂ) (1 / (1 + Real.log x) ^ (power + 3) / 2) := by
    have xOne := floorOne.trans large
    have xPos := zero_lt_one.trans_le xOne
    have size : |v| ≤ 8 / x := height.trans (div_le_div_of_nonneg_left (by norm_num) xPos leNode)
    exact angularSegment_mem_preparedLogDisk (power + 3) xOne (by linarith only [xOne])
      (by norm_num : (0 : ℝ) ≤ 8) size (by
        have h := diskPay x ((le_max_left _ _).trans large)
        linarith only [h])
  have gapBelow : gap ≤ f (F.freeNode l) := sub_le_self _ (zero_le_one.trans (one _))
  have gapFit := fit gap gapLarge gapBelow
  have finalWeight : 1 ≤ (1 + Real.log gap) ^ ((power + 3) * rank) :=
    one_le_pow₀ (by linarith only [Real.log_nonneg gapOne])
  have enlarge (value : ℝ) (small : value ≤ K * gap) :
      value ≤ K * gap * (1 + Real.log gap) ^ ((power + 3) * rank) := small.trans
    ((le_mul_iff_one_le_right (mul_pos Kpos (zero_lt_one.trans_le gapOne))).mpr finalWeight)
  let G := fun w => D.logarithm (F.freeNode l) w - D.logarithm (F.freeNode next) w
  have readFree {g : ℂ → ℂ}
      (same : ∀ w, P.freeLog w l - P.freeLog w next = g w) :
      iteratedDeriv rank G z = iteratedDeriv rank g z := by
    have points : ∀ᶠ w in 𝓝 z, w ∈ D.domain := D.domain_open.mem_nhds hit
    have germ : G =ᶠ[𝓝 z] g := by
      filter_upwards [points] with w hw
      dsimp only [G]
      rw [D.free_identity w hw l, D.free_identity w hw next]
      exact same w
    exact germ.iteratedDeriv_eq rank
  rcases rules l with ⟨last, _⟩ | ⟨successor, adjacent, plain | capped⟩ |
    ⟨length, chain, _, lengthPositive, head, _, links, _⟩
  · have := (F.freeNode next).isLt
    omega
  · have same := F.freeNode.injective (Fin.ext (adjacent.trans consecutive.symm))
    subst successor
    obtain ⟨_, positive, _, formula⟩ := plain
    let x₀ := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
    let x := x₀ * Real.exp (u - P.anchor)
    have xPositive : 0 < x := mul_pos positive (Real.exp_pos _)
    let X := fun w : ℂ => (x : ℂ) * Complex.exp (w - (u : ℂ))
    have normalized (w : ℂ) : P.freeLog w l - P.freeLog w next = X w := by
      rw [formula w]
      dsimp only [X, x, x₀]
      simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub]
      rw [mul_assoc, ← Complex.exp_add, show (u : ℂ) - (P.anchor : ℂ) + (w - (u : ℂ)) =
        w - (P.anchor : ℂ) by ring]
      ring
    have sameValue : gap = x := by
      have h := normalized (u : ℂ)
      rw [FreePath.freeLog_ofReal P past l, FreePath.freeLog_ofReal P past next, ← Complex.ofReal_sub] at h
      simpa only [X, sub_self, Complex.exp_zero, mul_one, Complex.ofReal_inj] using h
    change ‖iteratedDeriv rank G z‖ ≤ _
    rw [readFree normalized, show iteratedDeriv rank X = X from iteratedDeriv_explicitFreeIncrement x u rank]
    have nodeEight : 8 ≤ f (F.freeNode l) :=
      ((le_max_left 8 _).trans ((le_max_right smallFloor _).trans (le_max_right diskFloor _))).trans (rows _)
    have nodeHeight : |v| ≤ 1 := height.trans ((div_le_one (zero_lt_one.trans_le (one _))).mpr nodeEight)
    have zDisk : z ∈ closedBall (u : ℂ) 1 := by
      apply mem_closedBall.mpr
      simpa only [z, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs] using nodeHeight
    have estimate := (explicitFreeIncrement_bound_on_disk (u : ℂ) xPositive.le le_rfl).2 z zDisk
    apply enlarge _ (estimate.trans ?_)
    rw [← sameValue]
    have const : Real.exp 1 ≤ K := (by linarith only [(Real.exp_pos 1).le] :
      Real.exp 1 ≤ 2 * (1 + Real.exp 1)).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right const (zero_le_one.trans gapOne)
  · have same := F.freeNode.injective (Fin.ext (adjacent.trans consecutive.symm))
    subst successor
    obtain ⟨d, child, owner, tuningPositive, _, tuning, _, _, xPositive, formula⟩ := capped
    let f₀ := f (F.freeNode child)
    let x₀ := (η l * A.scale q (F.freeNode child)) *
      Real.log ((η l * A.scale q (F.freeNode child)) /
        (η l * A.scale q (F.freeNode child) -
          (Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next)))))
    let x := x₀ * Real.exp (u - P.anchor)
    let y := η l * Real.exp f₀
    let L := fun w => P.freeLog w child
    let X := fun w : ℂ => (x : ℂ) * Complex.exp (w - (u : ℂ))
    let Y := fun w : ℂ => (y : ℂ) * Complex.exp (L w - L (u : ℂ))
    let cap := fun w => Y w * (1 - Complex.exp (-(X w / Y w)))
    have childBefore := owner.2.2.1
    have childBelow : f₀ ≤ f (F.freeNode l) := ordering _ _ childBefore.le
    have xNonnegative : 0 ≤ x := mul_nonneg (show 0 ≤ x₀ from xPositive.le) (Real.exp_pos _).le
    have terminalMono := FreePath.monotoneOn_freeReferenceLog P rules' child backstep past forward
    have yLarge := FreePath.cap_tuning_lower_at P child tuning terminalMono
    obtain ⟨normalized, real⟩ := FreePath.cap_formula_at P l next child past (x₀ := x₀) (η := η l) formula
    have realGap : gap = y * (1 - Real.exp (-(x / y))) := real
    have Lanalytic : AnalyticOnNhd ℂ L (disk f₀ power) := fun w _ =>
      ((ContinuousLinearMap.proj child : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
        (FreePath.analytic_freeLog_of_followsFreeRules P rules' w (mem_univ w))
    have Lbound (w : ℂ) (hw : w ∈ disk f₀ power) : ‖L w‖ ≤ C * f₀ := by
      have paid : 2 / width ≤ 1 + Real.log f₀ := by
        have cut := pay (by simp [budgets] : 2 / width ∈ budgets)
        linarith only [cut, logReady _ (rows (F.freeNode child))]
      have cover := preparedLogDisk_subset_nativeStrip widthPositive paid (one (F.freeNode child)) powerPositive hw
      have onRoom : w ∈ D.domain := domain.symm ▸ cover
      change ‖P.freeLog w child‖ ≤ _
      rw [← D.free_identity w onRoom child]
      exact nodeBound _ w hw
    have fLarge : 2 ≤ f₀ := by
      have eight : 8 ≤ f₀ :=
        ((le_max_left 8 _).trans ((le_max_right smallFloor _).trans (le_max_right diskFloor _))).trans (rows _)
      linarith only [eight]
    rcases le_or_gt x (Real.exp (f₀ / 2)) with small | large
    · have childHalf : z ∈ closedBall (u : ℂ) (1 / (1 + Real.log f₀) ^ (power + 1) / 2) := by
        have fitted := fit f₀ (rows (F.freeNode child)) childBelow
        have base : 1 ≤ 1 + Real.log f₀ := by linarith only [Real.log_nonneg (one (F.freeNode child))]
        have order := pow_le_pow_right₀ base (show power + 1 ≤ power + 3 by omega)
        exact closedBall_subset_closedBall (div_le_div_of_nonneg_right
          (one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le base) _) order) (by norm_num)) fitted
      have paid : 16 * (1 + C) ≤ 1 + Real.log f₀ := by
        have cut := pay (by simp [budgets] : 16 * (1 + C) ∈ budgets)
        linarith only [cut, logReady _ (rows (F.freeNode child))]
      have numerical : N * (1 + Real.log f₀) ^ ((power + 1) * rank) * Real.exp (-(f₀ / 16)) ≤ 1 := by
        rw [show -(f₀ / 16) = -(1 / 16 * f₀) by ring]
        exact smallPay f₀ ((le_max_left smallFloor _).trans
          ((le_max_right diskFloor _).trans (rows (F.freeNode child))))
      have estimate := preparedCapSmall_norm_jet fLarge Cnonnegative paid xNonnegative small yLarge
        power rank Lanalytic Lbound childHalf numerical
      change ‖iteratedDeriv rank G z‖ ≤ _
      rw [readFree normalized]
      apply enlarge _ (estimate.trans ?_)
      rw [← realGap]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans gapOne)
    · have rescale : (1 + Real.log 2) ^ power ≤ 1 + Real.log (f₀ / 2) := by
        rw [Real.log_div (ne_of_gt (zero_lt_one.trans_le (one _))) (by norm_num : (2 : ℝ) ≠ 0)]
        have cut := pay (by simp [budgets] : (1 + Real.log 2) ^ power + Real.log 2 ∈ budgets)
        linarith only [cut, logReady _ (rows (F.freeNode child))]
      have capPaid : capCut ≤ 1 + Real.log gap := by
        have cut := pay (by simp [budgets] : capCut ∈ budgets)
        linarith only [cut, logReady _ gapLarge]
      have roomFloor : 4 ≤ 1 + Real.log gap := by
        have cut := pay (by simp [budgets] : (4 : ℝ) ∈ budgets)
        linarith only [cut, logReady _ gapLarge]
      have stripFloor : 2 / width ≤ 1 + Real.log gap := by
        have cut := pay (by simp [budgets] : 2 / width ∈ budgets)
        linarith only [cut, logReady _ gapLarge]
      have room : disk gap (power + 3) ⊆ D.domain := by
        rw [domain]
        exact preparedLogDisk_subset_nativeStrip widthPositive stripFloor gapOne (by omega)
      have analyticG : AnalyticOnNhd ℂ G (disk gap (power + 3)) := fun w hw =>
        (analytic _ w (room hw)).sub (analytic _ w (room hw))
      have boundG (w : ℂ) (hw : w ∈ disk gap (power + 3)) : ‖G w‖ ≤ 4 * Real.exp 1 * gap := by
        have h := room hw
        change ‖D.logarithm (F.freeNode l) w - D.logarithm (F.freeNode next) w‖ ≤ _
        rw [D.free_identity w h l, D.free_identity w h next, normalized w]
        have cut : capCut ≤ 1 + Real.log (y * (1 - Real.exp (-(x / y)))) := by rw [← realGap]; exact capPaid
        have size : 4 ≤ 1 + Real.log (y * (1 - Real.exp (-(x / y)))) := by rw [← realGap]; exact roomFloor
        have localDisk : w ∈ disk (y * (1 - Real.exp (-(x / y)))) (power + 3) := by rw [← realGap]; exact hw
        have valueOne : 1 ≤ y * (1 - Real.exp (-(x / y))) := by rw [← realGap]; exact gapOne
        have bound := preparedCapLarge_bound_on_disk fLarge Cnonnegative large.le yLarge power rescale
          Lanalytic Lbound valueOne cut size w localDisk
        change ‖cap w‖ ≤ 4 * Real.exp 1 * gap
        rw [realGap]
        exact bound
      exact (norm_iteratedDeriv_le_of_preparedLogDisk gapOne (by positivity : 0 ≤ 4 * Real.exp 1)
        (power + 3) rank analyticG boundG gapFit rank le_rfl).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans gapOne))
            (zero_le_one.trans finalWeight))
  · let zero : Fin length := ⟨0, lengthPositive⟩
    have initial : zero.castSucc = 0 := Fin.ext rfl
    have matchNode : chain 0 = F.freeNode next := Fin.ext (head.trans consecutive.symm)
    have dep := (links zero).1
    rw [initial, matchNode] at dep
    exact (dep (mem_range_self next)).elim

#print axioms nativeFreeGapJets

end Hilbert16.CleanRoom
