import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphGoodSlope
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamUniformWidth
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeamWidth
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivativeSupport
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamDerivatives
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SeamValues
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.RequestRooms.AngularRooms
/-! # One logarithmic derivative bound for the prepared graph cutoffs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology

private theorem preparedSeam_logDerivative {sign : Bool} {good width : ℝ → ℝ} {S : ℝ}
    (smoothGood : ContDiffOn ℝ (⊤ : ℕ∞) good (Ioi S))
    (smoothWidth : ContDiffOn ℝ (⊤ : ℕ∞) width (Ioi S))
    (positive : ∀ u, S < u → 0 < width u) {z : ℂ} (past : S < z.re)
    {M K : ℝ} (Mpos : 0 ≤ M) (transition : ∀ t, |deriv Real.smoothTransition t| ≤ M)
    (one : 1 ≤ K) (slope : |deriv good z.re| ≤ K) (speed : |deriv width z.re| ≤ K)
    (reciprocal : 1 / width z.re ≤ K)
    {direction : ℂ} (dir : direction ∈ ({1, Complex.I} : Finset ℂ)) :
    logPlusNorm (fderiv ℝ (seamCutoffValue sign (fun u => good u + width u / 4)
      (fun u => width u / 2)) z direction) ≤ Real.log (max 1 (8 * M * K ^ 2)) := by
  let center u := good u + width u / 4
  let half u := width u / 2
  have halfPos u (h : S < u) : 0 < half u := half_pos (positive u h)
  have centerDeriv : deriv center z.re = deriv good z.re + deriv width z.re / 4 :=
    (((smoothGood.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds past)).hasDerivAt.add
      (((smoothWidth.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds past)).hasDerivAt.div_const 4)).deriv
  have halfDeriv : deriv half z.re = deriv width z.re / 2 := deriv_div_const 2
  have sum : 1 + |deriv center z.re| + |deriv half z.re| ≤ 4 * K := by
    rw [centerDeriv, halfDeriv, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have tri := abs_add_le (deriv good z.re) (deriv width z.re / 4)
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at tri
    linarith
  have inverse : 1 / half z.re ≤ 2 * K := by
    have twice : 1 / half z.re = 2 * (1 / width z.re) := by dsimp [half]; ring
    rw [twice]
    linarith
  have derivative := leaf_seam_directional_log_bound_tight (sign := sign) Mpos transition
    (smoothGood.add (smoothWidth.div_const 4)) (smoothWidth.div_const 2) halfPos past dir
  refine derivative.trans (Real.log_le_log (by positivity) (max_le_max_left 1 ?_))
  calc
    _ = (M * (1 + |deriv center z.re| + |deriv half z.re|)) * (1 / half z.re) := by ring
    _ ≤ (M * (4 * K)) * (2 * K) := mul_le_mul (mul_le_mul_of_nonneg_left sum Mpos) inverse
      (one_div_nonneg.mpr (halfPos z.re past).le)
      (mul_nonneg Mpos (mul_nonneg (by norm_num) (zero_le_one.trans one)))
    _ = _ := by ring

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected angular parameters and the original source estimates
bound both derivatives of each prepared seam by one exponential in the
reference logarithm of its owning band. The extra threshold is common to
all members and contains only rate and gap comparisons.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294; 04-calculus.tex:101–127. -/
theorem exists_graphPreparedSeam_logDerivative (B : DifferentiatedPacketBounds A E)
    (empty : [] ∈ R.derivatives) (p : AngularParameters m)
    (rooms : ∀ i, (A.test i).InAngularRoomsAt p) (epsPos : ∀ j, 0 < p.epsilon j) :
    ∃ (H : RateThreshold m) (d : ℝ), CommonFar A H ∧ 0 < d ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain →
        (A.test i).InWindow B.threshold z.re → H.Ready (A.test i).path z.re →
        ∀ direction ∈ ({1, Complex.I} : Finset ℂ),
        let T := A.test i
        let w := fun u => T.geometry.epsilon j / (T.geometry.constant * (T.path.rate j u) ^ 2)
        logPlusNorm (fderiv ℝ (seamCutoffValue sign (fun u => (T.geometry.room sign j).good u + w u / 4)
          (fun u => w u / 2)) z direction) ≤ d * T.path.referenceLog j z.re := by
  obtain ⟨H, dG, rateGate, dGpos, slope⟩ := exists_graphGoodSlope B empty
  obtain ⟨M, Mpos, transition⟩ := leaf_transition_deriv_bounded
  let P := A.polylogBound
  let eps := ∑ j : Fin m, p.epsilon j
  let inv := ∑ j : Fin m, A.commonBound ^ 3 / p.epsilon j
  let c := max dG (max eps (inv + 2 * ((2 : ℝ) ^ P + (P : ℝ) + 1)))
  let d := max 1 (8 * M) + 2 * c
  have eps0 : 0 ≤ eps := Finset.sum_nonneg fun j _ => (epsPos j).le
  have inv0 : 0 ≤ inv := Finset.sum_nonneg fun j _ => div_nonneg (by positivity [A.commonBound_positive]) (epsPos j).le
  have cpos : 0 ≤ c := dGpos.le.trans (le_max_left _ _)
  have dpos : 0 < d := by dsimp [d]; linarith [le_max_left (1 : ℝ) (8 * M)]
  refine ⟨H, d, rateGate, dpos, ?_⟩
  intro i sign j z inside ready late direction dir T w
  let f := T.path.referenceLog j z.re
  let K := Real.exp (c * f)
  have f1 : 1 < f := T.geometry.reference_positive sign j j z.re inside.1
  have f0 : 0 ≤ f := zero_le_one.trans f1.le
  have Kone : 1 ≤ K := Real.one_le_exp (mul_nonneg cpos f0)
  have e j : p.epsilon j ≤ eps := Finset.single_le_sum (fun l _ => (epsPos l).le) (Finset.mem_univ j)
  have ε : T.geometry.epsilon j ≤ eps := ((rooms i).1 j).le.trans (e j)
  obtain ⟨error, hgood⟩ := slope i sign j z.re inside.1 ready late
  have goodBound : |deriv (T.geometry.room sign j).good z.re| ≤ K :=
    hgood.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) f0))
  have widthBound : |deriv w z.re| ≤ K := by
    have derivativeBound := preparedSeamWidth_deriv_le T.geometry sign j inside.1
    have factor : 2 * T.geometry.epsilon j * T.geometry.error.value z.re ≤
        2 * T.geometry.epsilon j * (1 / 2) :=
      mul_le_mul_of_nonneg_left error (mul_nonneg (by norm_num) (T.geometry.epsilon_positive j).le)
    have small : |deriv w z.re| ≤ eps :=
      derivativeBound.trans (factor.trans (by linarith only [ε]))
    have raised : eps ≤ c * f :=
      ((le_max_left eps _).trans (le_max_right dG _)).trans (le_mul_of_one_le_right cpos f1.le)
    exact small.trans (by dsimp [K]; linarith [Real.add_one_le_exp (c * f)])
  have inverseBound : 1 / w z.re ≤ K := by
    have reciprocalBound := preparedSeamWidth_family_reciprocal A p rooms j (epsPos j) i sign z.re inside.1
    let b := (2 : ℝ) ^ P + (P : ℝ) + 1
    have poly : f * (1 + Real.log f) ^ P ≤ Real.exp (b * f) := by
      simpa only [one_mul] using Hilbert16.PackageProofs.PathEstimates.polylog_rate_le_exponential
        (n := P) zero_lt_one f1
    have logBase : 0 ≤ 1 + Real.log f := by linarith [Real.log_nonneg f1.le]
    have square := pow_le_pow_left₀ (mul_nonneg f0 (pow_nonneg logBase P)) poly 2
    have factor : A.commonBound ^ 3 / p.epsilon j ≤ inv :=
      Finset.single_le_sum (fun l _ => div_nonneg (by positivity [A.commonBound_positive]) (epsPos l).le)
        (Finset.mem_univ j)
    have invExp : inv ≤ Real.exp (inv * f) := by
      have grows : inv ≤ inv * f := le_mul_of_one_le_right inv0 f1.le
      linarith only [Real.add_one_le_exp (inv * f), grows]
    refine reciprocalBound.trans ?_
    calc
      _ = (A.commonBound ^ 3 / p.epsilon j) * (f * (1 + Real.log f) ^ P) ^ 2 := by rw [mul_pow]; ring
      _ ≤ inv * Real.exp (b * f) ^ 2 := mul_le_mul factor square (sq_nonneg _) inv0
      _ ≤ Real.exp (inv * f) * Real.exp (b * f) ^ 2 := mul_le_mul_of_nonneg_right invExp (sq_nonneg _)
      _ = Real.exp ((inv + 2 * b) * f) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast <;> ring
      _ ≤ K := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        ((le_max_right eps _).trans (le_max_right dG _)) f0)
  have widthSmooth : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi (T.geometry.room sign j).start) :=
    preparedSeamWidth_smooth T.geometry sign j
  have positive u (after : (T.geometry.room sign j).start < u) : 0 < w u :=
    div_pos (T.geometry.epsilon_positive j)
      (mul_pos T.geometry.constant_positive (pow_pos (T.geometry.rates_positive sign j u after) 2))
  have cutoff := preparedSeam_logDerivative (sign := sign) (T.geometry.room sign j).smooth_good
    widthSmooth positive inside.1 Mpos transition Kone goodBound widthBound inverseBound dir
  refine cutoff.trans ?_
  have prefactor : max 1 (8 * M) ≤ Real.exp (max 1 (8 * M) * f) := by
    have mono := le_mul_of_one_le_right (zero_le_one.trans (le_max_left 1 (8 * M))) f1.le
    linarith [Real.add_one_le_exp (max 1 (8 * M) * f)]
  have total : max 1 (8 * M * K ^ 2) ≤ Real.exp (d * f) := by
    refine max_le (Real.one_le_exp (mul_nonneg dpos.le f0)) ?_
    calc
      _ ≤ Real.exp (max 1 (8 * M) * f) * K ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_right 1 (8 * M)).trans prefactor) (sq_nonneg _)
      _ = _ := by
        dsimp [K, d]
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast <;> ring
  exact (Real.log_le_log (by positivity) total).trans_eq (Real.log_exp _)

#print axioms exists_graphPreparedSeam_logDerivative

end Hilbert16.CleanRoom
