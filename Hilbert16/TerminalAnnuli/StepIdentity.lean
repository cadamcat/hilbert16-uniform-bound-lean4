import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSolve
/-!
# A mixed passage as a composition of short steps

Cut the normalized interval of an admitted mixed passage into `N` equal
steps. On the `k`-th step the passage solves the mixed ODE with length and
slope divided by `N`, left amplitudes multiplied by their decay over the
first `k` steps and right amplitudes by their decay over the last `N - k - 1`
steps. Hence the transfer is the `N`-fold composition of one short step map,
evaluated at explicit step arguments. Admitted step arguments lie in the
smaller step box.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec}

/-- The arguments of the `k`-th of `N` steps from state `z`. -/
def stepPt (N : ℕ) (x : MixedPoint S) (k : ℕ) (z : ℝ) : MixedPoint S :=
  (mixedEquiv _ _ _).symm (sLen S x / N, sSl S x / N,
    fun j => sE S x j * Real.exp (-((S.left.intercept j : ℝ) * sLen S x +
      (S.left.slope j : ℝ) * sSl S x) * (k / N)),
    fun j => sH S x j * Real.exp (-((S.right.intercept j : ℝ) * sLen S x +
      (S.right.slope j : ℝ) * sSl S x) * (1 - (k + 1) / N)),
    z, sPar S x)

section Proj

variable (N : ℕ) (x : MixedPoint S) (k : ℕ) (z : ℝ)

@[simp] theorem sLen_stepPt : sLen S (stepPt N x k z) = sLen S x / N := by
  simp [stepPt, sLen, ← mixedEquiv_fst]

@[simp] theorem sSl_stepPt : sSl S (stepPt N x k z) = sSl S x / N := by
  simp [stepPt, sSl, ← mixedEquiv_slope]

@[simp] theorem sE_stepPt : sE S (stepPt N x k z) = fun j => sE S x j *
    Real.exp (-((S.left.intercept j : ℝ) * sLen S x + (S.left.slope j : ℝ) * sSl S x) * (k / N)) := by
  simp [stepPt, sE, ← mixedEquiv_left]

@[simp] theorem sH_stepPt : sH S (stepPt N x k z) = fun j => sH S x j *
    Real.exp (-((S.right.intercept j : ℝ) * sLen S x + (S.right.slope j : ℝ) * sSl S x) *
      (1 - (k + 1) / N)) := by
  simp [stepPt, sH, ← mixedEquiv_right]

@[simp] theorem sIn_stepPt : sIn S (stepPt N x k z) = z := by
  simp [stepPt, sIn, ← mixedEquiv_input]

@[simp] theorem sPar_stepPt : sPar S (stepPt N x k z) = sPar S x := by
  simp [stepPt, sPar, ← mixedEquiv_param]

end Proj

/-- The step field is the original field on the corresponding subinterval,
divided by the number of steps. -/
theorem linField_stepPt (N : ℕ) (hN : (N : ℝ) ≠ 0) (x : MixedPoint S) (k : ℕ) (z σ w : ℝ) :
    linField S (stepPt N x k z) σ w = (1 / N) * linField S x ((k + σ) / N) w := by
  have eL : mixedLinLeft S (stepPt N x k z) σ = mixedLinLeft S x ((k + σ) / N) := by
    funext j
    simp only [mixedLinLeft]
    rw [show mixedLeft S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sE S (stepPt N x k z) from rfl, sE_stepPt,
      show mixedLength S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sLen S (stepPt N x k z) from rfl, sLen_stepPt,
      show mixedSlope S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sSl S (stepPt N x k z) from rfl, sSl_stepPt]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have eR : mixedLinRight S (stepPt N x k z) (1 - σ) = mixedLinRight S x (1 - (k + σ) / N) := by
    funext j
    simp only [mixedLinRight]
    rw [show mixedRight S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sH S (stepPt N x k z) from rfl, sH_stepPt,
      show mixedLength S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sLen S (stepPt N x k z) from rfl, sLen_stepPt,
      show mixedSlope S.left.count S.right.count S.ordinaryDimension (stepPt N x k z) =
      sSl S (stepPt N x k z) from rfl, sSl_stepPt]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    field_simp
    ring
  have eA : linArgs S (stepPt N x k z) σ w = linArgs S x ((k + σ) / N) w := by
    simp only [linArgs, eL, eR, sPar_stepPt]
  simp only [linField, eA, sLen_stepPt]
  ring

namespace StepBox

variable (B : StepBox S)

/-- The smaller box of admitted step arguments. -/
def small : Set (MixedPoint S) :=
  {x | |sLen S x| < B.wL ∧ |sSl S x| < B.wW ∧ ‖sE S x‖ < B.wE ∧
    ‖sH S x‖ < B.wE ∧ |sIn S x - S.stateCenter| < B.wZ ∧
    ‖sPar S x - S.parameterCenter‖ < B.wP}

theorem small_subset : B.small ⊆ B.big := by
  intro x ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1.trans (by linarith [B.wL_pos]), h2.trans (by linarith [B.wW_pos]),
    h3.trans (by linarith [B.wE_pos]), h4.trans (by linarith [B.wE_pos]),
    h5.trans (by linarith [B.wZ_pos]), h6.trans (by linarith [B.wP_pos])⟩

end StepBox

theorem exp_neg_le_one {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) : Real.exp (-r * s) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith

/-- Admitted step arguments lie in the smaller box. -/
theorem stepPt_small (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N) (z : ℝ)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hz : |z - S.stateCenter| < B.wZ) (hP : M.pSlack ≤ B.wP) :
    stepPt N x k z ∈ B.small := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx' := hx
  obtain ⟨hL0, hW0, hWs, hleft, hright, -, -, hEa, hHa, -, hη⟩ := hx'
  have hL0' : 0 < sLen S x := hL0
  have hW0' : 0 < sSl S x := hW0
  have hWs' : sSl S x < M.maxSlope * sLen S x := hWs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sLen_stepPt, abs_of_pos (div_pos hL0' hNr), div_lt_iff₀ hNr]
    linarith
  · rw [sSl_stepPt, abs_of_pos (div_pos hW0' hNr), div_lt_iff₀ hNr]
    linarith
  · rw [sE_stepPt]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hEa hE)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    have hr : 0 < (S.left.intercept j : ℝ) * sLen S x + (S.left.slope j : ℝ) * sSl S x :=
      mem_iInter.mp hleft j
    have hs : (0 : ℝ) ≤ k / N := by positivity
    calc |sE S x j| * Real.exp (-((S.left.intercept j : ℝ) * sLen S x +
          (S.left.slope j : ℝ) * sSl S x) * (k / N))
        ≤ |sE S x j| * 1 := mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
      _ = ‖sE S x j‖ := by rw [mul_one, Real.norm_eq_abs]
      _ ≤ ‖sE S x‖ := norm_le_pi_norm _ j
  · rw [sH_stepPt]
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hHa hE)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
    have hr : 0 < (S.right.intercept j : ℝ) * sLen S x + (S.right.slope j : ℝ) * sSl S x :=
      mem_iInter.mp hright j
    have hs : (0 : ℝ) ≤ 1 - (k + 1) / N := by
      rw [sub_nonneg, div_le_one hNr]
      exact_mod_cast hk
    calc |sH S x j| * Real.exp (-((S.right.intercept j : ℝ) * sLen S x +
          (S.right.slope j : ℝ) * sSl S x) * (1 - (k + 1) / N))
        ≤ |sH S x j| * 1 := mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
      _ = ‖sH S x j‖ := by rw [mul_one, Real.norm_eq_abs]
      _ ≤ ‖sH S x‖ := norm_le_pi_norm _ j
  · rw [sIn_stepPt]; exact hz
  · rw [sPar_stepPt]; exact lt_of_lt_of_le hη hP

/-- One step of an admitted passage is the step map. -/
theorem step_eq (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N)
    (hbig : stepPt N x k (M.solution x (k / N)) ∈ B.big) :
    B.map (stepPt N x k (M.solution x (k / N))) = M.solution x ((k + 1) / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  obtain ⟨hs0, hs⟩ := M.solution_spec x hx
  have hL0 : 0 < sLen S x := hx.1
  set y : ℝ → ℝ := fun σ => M.solution x ((k + σ) / N) with hy
  have ht : ∀ σ ∈ Icc (0 : ℝ) 1, ((k : ℝ) + σ) / N ∈ Icc (0 : ℝ) 1 := by
    intro σ hσ
    constructor
    · have : (0 : ℝ) ≤ k + σ := by have := hσ.1; positivity
      positivity
    · rw [div_le_one hNr]; linarith [hσ.2]
  have hderiv : ∀ σ ∈ Icc (0 : ℝ) 1, HasDerivAt y
      (linField S (stepPt N x k (M.solution x (k / N))) σ (y σ)) σ := by
    intro σ hσ
    have h1 := (hs _ (ht σ hσ)).1
    have h2 : HasDerivAt (fun σ : ℝ => ((k : ℝ) + σ) / N) (1 / N) σ := by
      simpa using ((hasDerivAt_id σ).const_add (k : ℝ)).div_const (N : ℝ)
    have h3 := h1.comp σ h2
    rw [linField_stepPt N hNr.ne' x k _ σ (y σ)]
    rw [mixedField_eq_linField S x hL0.ne'] at h3
    exact h3.congr_deriv (by ring)
  have hroom : ∀ σ ∈ Icc (0 : ℝ) 1, |y σ - S.stateCenter| < S.stateRadius := by
    intro σ hσ
    have := M.solution_center x hx _ (ht σ hσ)
    linarith [M.inRad_small]
  have hy0 : y 0 = sIn S (stepPt N x k (M.solution x (k / N))) := by
    simp [hy]
  have huniq := B.sol_unique hbig y hy0 hroom hderiv
  have h1 := huniq (right_mem_Icc.mpr zero_le_one)
  simp only [hy] at h1
  rw [StepBox.map, ← h1]

/-- The iterated step map from the input state. -/
def stepIter (B : StepBox S) (N : ℕ) (x : MixedPoint S) : ℕ → ℝ
  | 0 => sIn S x
  | k + 1 => B.map (stepPt N x k (stepIter B N x k))

/-- Along an admitted passage whose step arguments lie in the box, the
iterated step map is the passage at the grid times. -/
theorem stepIter_eq (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain)
    (hbig : ∀ k < N, stepPt N x k (M.solution x (k / N)) ∈ B.big) :
    ∀ k ≤ N, stepIter B N x k = M.solution x (k / N) := by
  intro k hk
  induction k with
  | zero =>
      simp only [stepIter, CharP.cast_eq_zero, zero_div]
      exact (M.solution_spec x hx).1.symm
  | succ k ih =>
      have hk' : k < N := Nat.lt_of_succ_le hk
      simp only [stepIter, ih hk'.le, Nat.cast_succ]
      exact step_eq M B N hN x hx k hk' (hbig k hk')

/-- The transfer is the `N`-fold step map. -/
theorem transfer_eq_stepIter (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain)
    (hbig : ∀ k < N, stepPt N x k (M.solution x (k / N)) ∈ B.big) :
    M.kernel.transfer x = stepIter B N x N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [stepIter_eq M B N hN x hx hbig N le_rfl, div_self hNr, M.kernel_transfer]

#print axioms linField_stepPt
#print axioms stepPt_small
#print axioms transfer_eq_stepIter

end Hilbert16.TerminalAnnuli
