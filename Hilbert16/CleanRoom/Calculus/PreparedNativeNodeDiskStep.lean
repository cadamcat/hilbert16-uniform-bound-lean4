import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.CleanRoom.Calculus.PreparedCapNativeFormula
import Hilbert16.CleanRoom.Calculus.PreparedCappedNodeDisk
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedExponentialDisk
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeBackgroundDisk
import Hilbert16.CleanRoom.Calculus.PreparedNativeDependentDisk
/-! # One step in the complex estimates of the native flag -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Metric Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

private theorem ofReal_exp_iterate (d : ℕ) (x : ℝ) :
    ((Real.exp^[d]) x : ℂ) = (Complex.exp^[d]) (x : ℂ) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Complex.ofReal_exp, ih]

/-- From disks of all later logarithms, keep a disk of the next native
logarithm with a common constant and order. The cap tunings are read
on the selected path after its paid backstep. Every complex background
is read on the prescribed native interpolation strip.
Source: `02-flags.tex:289–364,409–424,426–467,508–552`. -/
theorem nativeNodeDisk_step (F : FlagSignature m k) {width M C : ℝ}
    (widthPositive : 0 < width) (Cpositive : Real.exp 1 ≤ C) (power : ℕ) (powerPositive : 1 ≤ power) :
    ∃ (floor C' : ℝ), 0 < floor ∧ C ≤ C' ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (A : FlagSequence F) (q : ℕ) (B : ℝ) (η : Fin k → ℝ),
        (∀ l, GlobalFreeNodeRule A q P B η l) → P.start < P.anchor - B →
        ∀ (u : ℝ) (i : Fin m), P.anchor - B ≤ u →
          D.domain = interpolationStrip width →
          (∀ l, AnalyticOnNhd ℂ (D.logarithm l) D.domain) →
          (∀ l, D.background u l = (P.referenceBackground u l : ℂ)) →
          (∀ z ∈ D.domain, ∀ l, ‖D.background z l‖ ≤ M) →
          (∀ l, floor ≤ P.referenceLog l u) →
          (∀ l j, l < j → floor ≤ P.referenceLog l u - P.referenceLog j u) →
          (∀ c, LeadingChild F i c → F.coefficient i c * P.scale c u / 4 ≤ P.referenceLog i u) →
          (∀ l, i < l → ∀ w ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog l u)) ^ power),
            ‖D.logarithm l w‖ ≤ C * P.referenceLog l u) →
          ∀ z ∈ closedBall (u : ℂ) (1 / (1 + Real.log (P.referenceLog i u)) ^ (power + 2 * m + 3)),
            ‖D.logarithm i z‖ ≤ C' * P.referenceLog i u := by
  classical
  let rowCut (ij : Fin m × Fin m) :=
    2 * (1 + C) * (1 + |Real.log (F.coefficient ij.1 ij.2 / 4)|) ^ (power + 1)
  let capCut := 2 * (1 + 8 * C) * (1 + |Real.log (1 / 2)|) ^ (power + 2)
  let budgets : Finset ℝ :=
    {4, M, 2 / width, 16 * (1 + C), 2 * (1 + C ^ 2), (1 + Real.log 2) ^ power + Real.log 2, capCut} ∪
      Finset.univ.image rowCut
  have inhabited : budgets.Nonempty := ⟨4, by simp [budgets]⟩
  let threshold := budgets.max' inhabited
  have pay {v : ℝ} (mem : v ∈ budgets) : v ≤ threshold := Finset.le_max' budgets v mem
  have four : 4 ≤ threshold := pay (by simp [budgets])
  let rowConstant (ij : Fin m × Fin m) :=
    1 + 4 * Real.exp 1 * (∑ l, |F.coefficient ij.1 l|) / F.coefficient ij.1 ij.2
  let constants : Finset ℝ :=
    {C, (C ^ 2) ^ 2, 4 * Real.exp 1} ∪ Finset.univ.image rowConstant
  have constantNonempty : constants.Nonempty := ⟨C, by simp [constants]⟩
  let C' := constants.max' constantNonempty
  have constPay {v : ℝ} (mem : v ∈ constants) : v ≤ C' := Finset.le_max' constants v mem
  have grow : C ≤ C' := constPay (by simp [constants])
  have Cnonnegative := (Real.exp_pos 1).le.trans Cpositive
  refine ⟨Real.exp threshold, C', Real.exp_pos _, grow, ?_⟩
  intro P D A q B η rules backstep u i forward domain analytic realBackground bg rows gaps lead later z hz
  let f (i : Fin m) := P.referenceLog i u
  let disk (v : ℝ) (d : ℕ) := closedBall (u : ℂ) (1 / (1 + Real.log v) ^ d)
  let order := power + 2 * m + 3
  have hz' : z ∈ disk (f i) order := hz
  have past := backstep.trans_le forward
  have rules' : FollowsFreeRules P := ⟨A, q, B, η, rules⟩
  have realHit : (u : ℂ) ∈ D.domain := by
    rw [domain]
    simpa [interpolationStrip] using widthPositive
  have floorLe (v : ℝ) (large : Real.exp threshold ≤ v) : threshold ≤ v :=
    (by linarith only [Real.add_one_le_exp threshold] : threshold ≤ Real.exp threshold).trans large
  have logLe (v : ℝ) (large : Real.exp threshold ≤ v) : threshold ≤ Real.log v := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos threshold) large
  have one (l : Fin m) : 1 ≤ f l := (by norm_num : (1 : ℝ) ≤ 4).trans (four.trans (floorLe _ (rows l)))
  have two (l : Fin m) : 2 ≤ f l := (by norm_num : (2 : ℝ) ≤ 4).trans (four.trans (floorLe _ (rows l)))
  have realOrder (l j : Fin m) (index : l ≤ j) : f j ≤ f l := by
    rcases index.lt_or_eq with strict | same
    · exact sub_nonneg.mp ((Real.exp_pos _).le.trans (gaps l j strict))
    · rw [same]
  have room (l : Fin m) (p : ℕ) (positive : 1 ≤ p) : disk (f l) p ⊆ D.domain := by
    rw [domain]
    exact preparedLogDisk_subset_nativeStrip widthPositive
      ((pay (by simp [budgets] : 2 / width ∈ budgets)).trans
        (by linarith only [logLe _ (rows l)])) (one l) positive
  have freeAnalytic (j : Fin k) (p : ℕ) :
      AnalyticOnNhd ℂ (fun w => P.freeLog w j) (disk (f (F.freeNode j)) p) := fun w _ =>
    ((ContinuousLinearMap.proj j : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
      (FreePath.analytic_freeLog_of_followsFreeRules P rules' w (mem_univ w))
  have freeBound (j : Fin k) (after : i < F.freeNode j) (w : ℂ) (hit : w ∈ disk (f (F.freeNode j)) power) :
      ‖P.freeLog w j‖ ≤ C * f (F.freeNode j) := by
    rw [← D.free_identity w (room _ _ powerPositive hit) j]
    exact later _ after w hit
  by_cases free : i ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    rw [D.free_identity z (room _ _ (by dsimp only [order]; omega) hz') l]
    rcases rules l with ⟨last, terminal⟩ | ⟨next, adjacent, plain | capped⟩ |
      ⟨depth, chain, child, nonzero, head, tail, links, xPositive, _, formula⟩
    · have value : f (F.freeNode l) = Real.exp u := by
        have eq : F.freeNode l = P.smallestNode := Fin.ext (by have := P.smallest_last; omega)
        exact (congrArg (fun j => P.referenceLog j u) eq).trans (P.smallest_log u past)
      have norm : P.freeLog z l = (Real.exp u : ℂ) * Complex.exp (z - (u : ℂ)) := by
        rw [(terminal z).1, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        ring
      have radius : 1 / (1 + Real.log (f (F.freeNode l))) ^ order ≤ 1 := by
        have base : 1 ≤ 1 + Real.log (f (F.freeNode l)) := by linarith only [Real.log_nonneg (one (F.freeNode l))]
        exact (div_le_one (pow_pos (zero_lt_one.trans_le base) _)).mpr (one_le_pow₀ base)
      rw [norm, ← value]
      have bound := (explicitFreeIncrement_bound_on_disk (u : ℂ) (Real.exp_pos u).le radius).2 z hz'
      rw [← value] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right (Cpositive.trans grow) (zero_le_one.trans (one _)))
    · obtain ⟨_, xPositive, _, formula⟩ := plain
      let x₀ := Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next))
      let x := x₀ * Real.exp (u - P.anchor)
      have xNonnegative : 0 ≤ x := mul_nonneg (show 0 ≤ x₀ from xPositive.le) (Real.exp_pos _).le
      have after : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
      have normalized (w : ℂ) :
          P.freeLog w l = P.freeLog w next + (x : ℂ) * Complex.exp (w - (u : ℂ)) := by
        rw [formula w]
        dsimp only [x₀, x]
        simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub]
        rw [mul_assoc, ← Complex.exp_add]
        congr 3
        ring
      have value : f (F.freeNode l) = f (F.freeNode next) + x := by
        have real := normalized (u : ℂ)
        rw [FreePath.freeLog_ofReal P past l, FreePath.freeLog_ofReal P past next, sub_self,
          Complex.exp_zero, mul_one, ← Complex.ofReal_add] at real
        exact Complex.ofReal_injective real
      have h := (preparedLogDisk_add_uncapped (one (F.freeNode next)) xNonnegative Cpositive power
        (freeAnalytic next power) (freeBound next after)).2
      have inside : z ∈ disk (f (F.freeNode l)) power :=
        preparedLogDisk_mono (u : ℂ) (one _) le_rfl (by dsimp only [order]; omega) hz'
      rw [value] at inside
      rw [normalized z]
      have bound := h z inside
      rw [← value] at bound
      exact bound.trans (mul_le_mul_of_nonneg_right grow (zero_le_one.trans (one _)))
    · obtain ⟨d, child, owner, tuningPositive, _, tuning, _, _, xPositive, formula⟩ := capped
      let f₀ := f (F.freeNode child)
      let x₀ := (η l * A.scale q (F.freeNode child)) *
        Real.log ((η l * A.scale q (F.freeNode child)) /
          (η l * A.scale q (F.freeNode child) -
            (Real.log (A.scale q (F.freeNode l)) - Real.log (A.scale q (F.freeNode next)))))
      let x := x₀ * Real.exp (u - P.anchor)
      let y := η l * Real.exp f₀
      let gap := y * (1 - Real.exp (-(x / y)))
      have xNonnegative : 0 ≤ x := mul_nonneg (show 0 ≤ x₀ from xPositive.le) (Real.exp_pos _).le
      have nextLater : F.freeNode l < F.freeNode next := Fin.lt_def.mpr (by omega)
      have terminalLater := owner.2.2.1
      have backstepOrder := FreePath.monotoneOn_freeReferenceLog P rules' child backstep past forward
      have yLarge := FreePath.cap_tuning_lower_at P child tuning backstepOrder
      obtain ⟨normalized, real⟩ := FreePath.cap_formula_at P l next child past (x₀ := x₀) (η := η l) formula
      have realGap : f (F.freeNode l) - f (F.freeNode next) = gap := real
      have value : f (F.freeNode l) = f (F.freeNode next) + gap := by linarith only [realGap]
      have gapLarge : Real.exp threshold ≤ gap := by rw [← realGap]; exact gaps _ _ nextLater
      have rescale : (1 + Real.log 2) ^ power ≤ 1 + Real.log (f₀ / 2) := by
        rw [Real.log_div (ne_of_gt (zero_lt_one.trans_le (one _))) (by norm_num : (2 : ℝ) ≠ 0)]
        have cut := pay (by simp [budgets] : (1 + Real.log 2) ^ power + Real.log 2 ∈ budgets)
        linarith only [cut, logLe _ (rows (F.freeNode child))]
      have capPaid : capCut ≤ 1 + Real.log gap := by
        have cut := pay (by simp [budgets] : capCut ∈ budgets)
        linarith only [cut, logLe _ gapLarge]
      have smallPaid : 16 * (1 + C) ≤ 1 + Real.log f₀ := by
        have cut := pay (by simp [budgets] : 16 * (1 + C) ∈ budgets)
        linarith only [cut, logLe _ (rows (F.freeNode child))]
      have roomFloor : 4 ≤ 1 + Real.log gap := by linarith only [four, logLe _ gapLarge]
      have childLe : f₀ ≤ f (F.freeNode next) + gap := value ▸ realOrder _ _ terminalLater.le
      have number : 1 ≤ gap := (by norm_num : (1 : ℝ) ≤ 4).trans (four.trans (floorLe _ gapLarge))
      have inside : z ∈ disk (f (F.freeNode l)) (power + 3) :=
        preparedLogDisk_mono (u : ℂ) (one _) le_rfl (by dsimp only [order]; omega) hz'
      rw [value] at inside
      have estimate := preparedLogDisk_add_capped (two (F.freeNode child)) (one (F.freeNode next))
        Cnonnegative xNonnegative yLarge power rescale smallPaid (freeAnalytic child power)
        (freeBound child terminalLater) (freeBound next nextLater) number childLe capPaid roomFloor z inside
      have norm : P.freeLog z l = P.freeLog z next +
          ((y : ℂ) * Complex.exp (P.freeLog z child - P.freeLog (u : ℂ) child)) *
            (1 - Complex.exp (-(((x : ℂ) * Complex.exp (z - (u : ℂ))) /
              ((y : ℂ) * Complex.exp (P.freeLog z child - P.freeLog (u : ℂ) child))))) := by
        linear_combination normalized z
      rw [norm]
      have const : max C (4 * Real.exp 1) ≤ C' :=
        max_le grow (constPay (by simp [constants]))
      exact estimate.trans (by
        rw [← value]
        exact mul_le_mul_of_nonneg_right const (zero_le_one.trans (one _)))
    · have chainValues (j : ℕ) (valid : j ≤ depth) :
          (F.freeNode l).val + (j + 1) ≤ (chain ⟨j, by omega⟩).val := by
        induction j with
        | zero =>
          change (F.freeNode l).val + 1 ≤ (chain 0).val
          exact head.ge
        | succ j ih =>
          have next := Fin.lt_def.mp (links ⟨j, by omega⟩).2.1
          have previous := ih (by omega)
          change (chain ⟨j, by omega⟩).val < (chain ⟨j + 1, by omega⟩).val at next
          omega
      have terminalAfter := chainValues depth le_rfl
      rw [show (⟨depth, by omega⟩ : Fin (depth + 1)) = Fin.last depth by rfl, tail] at terminalAfter
      have laterChild : F.freeNode l < F.freeNode child := Fin.lt_def.mpr (by omega)
      have depthLe : depth ≤ m := by have := (F.freeNode child).isLt; omega
      let f₀ := f (F.freeNode child)
      let x₀ := Real.log (A.scale q (F.freeNode l)) -
        ((Real.exp^[depth - 1]) (A.scale q (F.freeNode child) ^ 2)) ^ 2
      let x := x₀ * Real.exp (u - P.anchor)
      let Y := (Real.exp^[depth - 1]) (Real.exp f₀ ^ 2)
      have xNonnegative : 0 ≤ x := mul_nonneg (show 0 ≤ x₀ from xPositive.le) (Real.exp_pos _).le
      have normalized (w : ℂ) : P.freeLog w l =
          ((Complex.exp^[depth - 1]) (Complex.exp (P.freeLog w child) ^ 2)) ^ 2 +
            (x : ℂ) * Complex.exp (w - (u : ℂ)) := by
        rw [formula w]
        dsimp only [x, x₀]
        simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub]
        rw [mul_assoc, ← Complex.exp_add]
        congr 3
        ring
      have value : f (F.freeNode l) = Y ^ 2 + x := by
        have read := normalized (u : ℂ)
        rw [FreePath.freeLog_ofReal P past l, FreePath.freeLog_ofReal P past child, sub_self,
          Complex.exp_zero, mul_one] at read
        apply Complex.ofReal_injective
        rw [Complex.ofReal_add, Complex.ofReal_pow]
        change (f (F.freeNode l) : ℂ) = (Y : ℂ) ^ 2 + (x : ℂ)
        dsimp only [Y]
        rw [ofReal_exp_iterate, Complex.ofReal_pow, Complex.ofReal_exp]
        exact read
      have paid : 2 * (1 + C ^ 2) ≤ 1 + f₀ := by
        have cut := pay (by simp [budgets] : 2 * (1 + C ^ 2) ∈ budgets)
        linarith only [cut, floorLe _ (rows (F.freeNode child))]
      have inside : z ∈ disk (f (F.freeNode l)) (power + 2 + 2 * (depth - 1)) :=
        preparedLogDisk_mono (u : ℂ) (one _) le_rfl (by dsimp only [order]; omega) hz'
      rw [value] at inside
      have result := (preparedLogDisk_freeBoundaryTower (one (F.freeNode child)) Cpositive paid
        xNonnegative power (depth - 1) (FreePath.freeLog_ofReal P past child)
        (freeAnalytic child power) (freeBound child laterChild)).2 z inside
      rw [normalized z]
      have const : (C ^ 2) ^ 2 ≤ C' := constPay (by simp [constants])
      exact result.trans (by
        rw [← value]
        exact mul_le_mul_of_nonneg_right const (zero_le_one.trans (one _)))
  · obtain ⟨c, after, positive, removed⟩ := F.leading i free
    have child : LeadingChild F i c := ⟨free, after, positive, removed⟩
    have cutoff : rowCut (i, c) ≤ 1 + Real.log (f i) := by
      have cut := pay (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(i,c), Finset.mem_univ _, rfl⟩)))
      linarith only [cut, logLe _ (rows i)]
    have inside : z ∈ disk (f i) (power + 2) :=
      preparedLogDisk_mono (u : ℂ) (one _) le_rfl (by dsimp only [order]; omega) hz'
    have hroom := room i (power + 2) (by omega)
    have bgFits (w : ℂ) (hw : w ∈ disk (f i) (power + 2)) : ‖D.background w i‖ ≤ f i :=
      (bg w (hroom hw) i).trans ((pay (by simp [budgets] : M ∈ budgets)).trans (floorLe _ (rows i)))
    have bound := BandDetermination.dependentRow_bound_on_preparedDisk D child Cnonnegative (one i)
      past realHit realBackground (fun j order => ⟨one j, realOrder _ _ order⟩) (lead c child) power cutoff
      (fun j order => (analytic j).mono (room j power powerPositive))
      (fun j order => later j (after.trans_le order)) hroom bgFits z inside
    have const : rowConstant (i, c) ≤ C' :=
      constPay (Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(i,c), Finset.mem_univ _, rfl⟩)))
    exact bound.trans (mul_le_mul_of_nonneg_right const (zero_le_one.trans (one _)))

#print axioms nativeNodeDisk_step

end Hilbert16.CleanRoom
