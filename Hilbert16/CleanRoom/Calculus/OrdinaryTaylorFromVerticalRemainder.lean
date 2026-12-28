import Mathlib.Analysis.Calculus.MeanValue
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagPaths.TaylorPoly
/-! # Ordinary Taylor values from differentiated vertical remainders -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.FlagContours

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Consecutive angular rooms cover the whole signed segment from the real
ray to a point of any band. Each entering lower boundary lies strictly
below the preceding good contour.
Source: 02-flags.tex:581–630; 03-separation.tex:115–147. -/
theorem signedSegment_covered_by_bands {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (j : Fin m) (u v : ℝ) (inside : atHeight sign u v ∈ (G.room sign j).domain)
    (y : ℝ) (between : y ∈ uIcc 0 v) :
    ∃ band : Fin m, atHeight sign u y ∈ (G.room sign band).domain := by
  let claim (d : ℕ) := ∀ (j : Fin m), j.val = d → ∀ v : ℝ,
    atHeight sign u v ∈ (G.room sign j).domain →
    ∀ y : ℝ, y ∈ uIcc 0 v → ∃ band : Fin m, atHeight sign u y ∈ (G.room sign band).domain
  have every (d : ℕ) : claim d := by
    induction d with
    | zero =>
      intro j root v hv y hy
      have atV : (G.room sign j).start < u ∧ (G.room sign j).lower u < v ∧ v < (G.room sign j).upper u := by
        simpa only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight] using hv
      have atZero := G.root_ray j root sign u atV.1
      have lowZero : (G.room sign j).lower u < 0 := by
        simpa [BandRoom.domain, signedHeight] using atZero.2.1
      have highZero : 0 < (G.room sign j).upper u := by
        simpa [BandRoom.domain, signedHeight] using atZero.2.2
      refine ⟨j, ?_⟩
      simp only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight]
      exact ⟨atV.1, (lt_min lowZero atV.2.1).trans_le hy.1,
        hy.2.trans_lt (max_lt highZero atV.2.2)⟩
    | succ d ih =>
      intro j depth v hv y hy
      have atV : (G.room sign j).start < u ∧ (G.room sign j).lower u < v ∧ v < (G.room sign j).upper u := by
        simpa only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight] using hv
      have posIndex : 0 < j.val := by omega
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      have past : G.commonStart < u := G.common_start sign j ▸ atV.1
      have prevPast : (G.room sign prev).start < u := (G.common_start sign prev).trans_lt past
      have ordered := (G.room sign prev).ordered u prevPast
      have small := (G.room sign prev).collar_small u prevPast
      have collar := (G.room sign prev).collar_positive u prevPast
      have side := (G.room sign prev).side_positive u prevPast
      have lower : (G.room sign j).lower u =
          (G.room sign prev).good u - (G.room sign prev).collarWidth u :=
        G.entering_boundary sign j posIndex u past
      have posV : 0 < v := by rw [lower] at atV; linarith [atV.2.1, small.2, small.1]
      rw [uIcc_of_le posV.le] at hy
      by_cases before : y ≤ (G.room sign prev).good u
      · have goodPoint : atHeight sign u ((G.room sign prev).good u) ∈ (G.room sign prev).domain := by
          simp only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight]
          exact ⟨prevPast, by linarith [ordered.1], by linarith [ordered.2.1, ordered.2.2]⟩
        exact ih prev (by dsimp [prev]; omega) _ goodPoint y
          (by rw [uIcc_of_le small.1.le]; exact ⟨hy.1, before⟩)
      · refine ⟨j, ?_⟩
        simp only [BandRoom.domain, mem_setOf_eq, atHeight_re, signedHeight_atHeight]
        refine ⟨atV.1, ?_, hy.2.trans_lt atV.2.2⟩
        rw [lower]
        exact (sub_lt_self _ collar).trans (lt_of_not_ge before)
  exact every j.val j rfl v inside y between

private theorem verticalPath_covered (T : PacketTest F n b R) (sign : Bool) (j : Fin m)
    (u v : ℝ) (inside : (u : ℂ) + Complex.I * v ∈ (T.geometry.room sign j).domain)
    (y : ℝ) (between : y ∈ uIcc 0 v) :
    ∃ band : Fin m, (u : ℂ) + Complex.I * y ∈ (T.geometry.room sign band).domain := by
  cases sign
  · have zv : atHeight false u (-v) = (u : ℂ) + Complex.I * v := by simp [atHeight, lateralSign, mul_comm]
    have zy : atHeight false u (-y) = (u : ℂ) + Complex.I * y := by simp [atHeight, lateralSign, mul_comm]
    have interval : -y ∈ uIcc 0 (-v) := by
      rcases le_total 0 v with hv | hv
      · rw [uIcc_of_le hv] at between
        rw [uIcc_of_ge (by linarith : -v ≤ 0)]
        exact ⟨by linarith [between.2], by linarith [between.1]⟩
      · rw [uIcc_of_ge hv] at between
        rw [uIcc_of_le (by linarith : 0 ≤ -v)]
        exact ⟨by linarith [between.2], by linarith [between.1]⟩
    simpa only [zy] using signedSegment_covered_by_bands T.geometry false j u (-v) (zv.symm ▸ inside) (-y) interval
  · have zv : atHeight true u v = (u : ℂ) + Complex.I * v := by simp [atHeight, lateralSign, mul_comm]
    have zy : atHeight true u y = (u : ℂ) + Complex.I * y := by simp [atHeight, lateralSign, mul_comm]
    simpa only [zy] using signedSegment_covered_by_bands T.geometry true j u v (zv.symm ▸ inside) y between

/-- Integrating the differentiated vertical remainder gives the value
Taylor comparison on the same angular rooms.
Source: 02-flags.tex:338–364; 04-calculus.tex:46–57,746–784. -/
theorem ordinaryValueTaylorBound_of_vertical_remainder (A : ControlledPacketTests F b R ι) {M : ℕ}
    (K : ℝ) (nonneg : 0 ≤ K)
    (remainder : ∀ i sign band j (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ ((A.test i).geometry.room sign band).domain →
      ‖deriv (fun y : ℝ => (A.test i).ordinary.value ((u : ℂ) + Complex.I * y) j) v -
        deriv (realTaylor M (fun x => ((A.test i).ordinary.real_reference x j : ℂ)) u) v‖ ≤
        K * |v| ^ M) :
    ∀ i sign band j (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ ((A.test i).geometry.room sign band).domain →
      ‖(A.test i).ordinary.value ((u : ℂ) + Complex.I * v) j -
        realTaylor M (fun x => ((A.test i).ordinary.real_reference x j : ℂ)) u v‖ ≤
          K * |v| ^ (M + 1) := by
  intro i sign band j u v inside
  let f (w : ℝ) := (A.test i).ordinary.value ((u : ℂ) + Complex.I * w) j
  let polynomial := realTaylor M (fun x => ((A.test i).ordinary.real_reference x j : ℂ)) u
  let error := fun w => f w - polynomial w
  have ordinary (y : ℝ) (hy : y ∈ uIcc 0 v) :
      (u : ℂ) + Complex.I * y ∈ (A.test i).ordinary.domain := by
    obtain ⟨b, cover⟩ := verticalPath_covered (A.test i) sign band u v inside y hy
    exact ((A.test i).room_ordinary_range cover).1
  have diffF (y : ℝ) (hy : y ∈ uIcc 0 v) : DifferentiableAt ℝ f y := by
    have H := (analyticAt_pi_iff.mp ((A.test i).ordinary.holomorphic _ (ordinary y hy)) j).differentiableAt
    have vertical : DifferentiableAt ℝ (fun w : ℝ => (u : ℂ) + Complex.I * w) y := by fun_prop
    exact (H.restrictScalars ℝ).comp y vertical
  have diffP (y : ℝ) : DifferentiableAt ℝ polynomial y := by
    unfold polynomial
    rw [realTaylor_eq]
    fun_prop
  have diff (y : ℝ) (hy : y ∈ uIcc 0 v) : DifferentiableAt ℝ error y :=
    (diffF y hy).sub (diffP y)
  have bound (y : ℝ) (hy : y ∈ uIcc 0 v) : ‖deriv error y‖ ≤ K * |v| ^ M := by
    obtain ⟨b, covers⟩ := verticalPath_covered (A.test i) sign band u v inside y hy
    have h := remainder i sign b j u y covers
    have height : |y| ≤ |v| := by
      rcases le_total 0 v with hv | hv
      · rw [uIcc_of_le hv] at hy
        rw [abs_of_nonneg hy.1, abs_of_nonneg hv]
        exact hy.2
      · rw [uIcc_of_ge hv] at hy
        rw [abs_of_nonpos hy.2, abs_of_nonpos hv]
        linarith [hy.1]
    rw [show deriv error y = deriv f y - deriv polynomial y from deriv_sub (diffF y hy) (diffP y)]
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) height _) nonneg)
  have zero : error 0 = 0 := by
    have domain : (u : ℂ) ∈ (A.test i).ordinary.domain := by simpa using ordinary 0 left_mem_uIcc
    have agree := congrFun ((A.test i).ordinary.real_agreement u domain) j
    simp only [error, f, polynomial, realTaylor_zero, Complex.ofReal_zero, mul_zero, add_zero, agree, sub_self]
  have estimate := (convex_uIcc (0 : ℝ) v).norm_image_sub_le_of_norm_deriv_le
    diff bound left_mem_uIcc right_mem_uIcc
  have valueBound : ‖error v‖ ≤ K * |v| ^ (M + 1) := by
    simpa only [zero, sub_zero, Real.norm_eq_abs, mul_assoc, pow_succ] using estimate
  exact valueBound

/-- A differentiated remainder of the working order supplies the value
Taylor remainder on the same angular rooms. The family already pays its
real jets and their smallness through the working Taylor order.
Source: 02-flags.tex:338–364; 04-calculus.tex:46–57,746–784. -/
theorem ordinaryTaylorAt_of_vertical_remainder (A : ControlledPacketTests F b R ι) {M : ℕ}
    (checkedOrder : M ≤ R.jetOrder) (K : ℝ) (nonneg : 0 ≤ K)
    (remainder : ∀ i sign band j (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ ((A.test i).geometry.room sign band).domain →
      ‖deriv (fun y : ℝ => (A.test i).ordinary.value ((u : ℂ) + Complex.I * y) j) v -
        deriv (realTaylor M (fun x => ((A.test i).ordinary.real_reference x j : ℂ)) u) v‖ ≤
        K * |v| ^ M) : Nonempty (OrdinaryTaylorControl A M) := by
  refine ⟨{
    constant := max A.commonBound K
    constant_positive := A.commonBound_positive.trans_le (le_max_left _ _)
    smallJets := A.smallJets
    real_jet_bound := fun i j r order u hu start =>
      (A.ordinary_jet_bound i j r (order.trans checkedOrder) u hu start).trans (le_max_left _ _)
    positive_jet_small := fun L i j r positive order u hu start near =>
      A.positive_jet_small L i j r positive (order.trans checkedOrder) u hu start near
    comparison := ?_ }⟩
  intro i sign band j u v inside _
  exact (ordinaryValueTaylorBound_of_vertical_remainder A K nonneg remainder i sign band j u v inside).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (abs_nonneg _) _))

#print axioms ordinaryValueTaylorBound_of_vertical_remainder
#print axioms ordinaryTaylorAt_of_vertical_remainder
#print axioms signedSegment_covered_by_bands
end Hilbert16.CleanRoom
