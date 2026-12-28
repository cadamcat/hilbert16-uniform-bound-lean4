import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Higher trial orders in the fixed broad comparison tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Finset Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem scalarTaylor_gap (f : ℝ → ℂ) (u v C : ℝ) {lo hi : ℕ}
    (low : 0 < lo) (ordered : lo ≤ hi) (unit : |v| ≤ 1) (nonneg : 0 ≤ C)
    (bound : ∀ a ∈ Ico lo hi, ‖realJet a f u‖ ≤ C) :
    ‖realTaylor (hi - 1) f u v - realTaylor (lo - 1) f u v‖ ≤ C * ↑(hi - lo) * |v| ^ lo := by
  have hiPos : 1 ≤ hi := low.trans_le ordered
  simp only [realTaylor, Nat.sub_add_cancel hiPos, Nat.sub_add_cancel low]
  have interval : (range hi).filter (lo ≤ ·) = Ico lo hi := by
    ext a
    simp [and_comm]
  rw [sum_range_sub_sum_range ordered, interval]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Ico lo hi, C * |v| ^ lo := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have factorial : 1 ≤ (a.factorial : ℝ) := by
        exact_mod_cast (show 1 ≤ a.factorial from Nat.factorial_pos a)
      have power : |v| ^ a ≤ |v| ^ lo := pow_le_pow_of_le_one (abs_nonneg _) unit (mem_Ico.mp ha).1
      have first : |v| ^ a / (a.factorial : ℝ) ≤ |v| ^ lo :=
        (div_le_self (pow_nonneg (abs_nonneg _) _) factorial).trans power
      exact (mul_le_mul first (bound a ha) (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Ico]; ring

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- Every extra Taylor coefficient pays its own height power on the fixed unit window.
The estimate concerns the actual composite real branch. Source: `04-calculus.tex:825–858,927–939`. -/
theorem branchTaylor_gap (branch : Space (n + k) → Space q) (test : PacketTest F n b R)
    (z : ℂ) (C : ℝ) {lo hi : ℕ}
    (low : 0 < lo) (ordered : lo ≤ hi) (unit : |z.im| ≤ 1) (nonneg : 0 ≤ C)
    (bound : ∀ a ∈ Ico lo hi, ∀ j,
      ‖realJet a (fun u => (branch (packetRealSourcePath test u) j : ℂ)) z.re‖ ≤ C) :
    ‖branchTaylor branch test (hi - 1) z - branchTaylor branch test (lo - 1) z‖ ≤
      C * ↑(hi - lo) * |z.im| ^ lo := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact scalarTaylor_gap (fun u => (branch (packetRealSourcePath test u) j : ℂ))
    z.re z.im C low ordered unit nonneg (fun a ha => bound a ha j)

/-- Separate the first omitted Taylor coefficient from the terms of order at least one
higher. Shrinking the height absorbs these higher terms and the working contraction ball
into a broad radius determined by the lower-order jet bound.
Source: `04-calculus.tex:825–858,905–939`. -/
theorem contracted_root_fits_branchTaylor (branch : Space (n + k) → Space q)
    (test : PacketTest F n b R) (z : ℂ) {E : ComplexTubeEquation (n + k) q} {N broad : ℕ}
    {trial : ComplexTubeTrial E N} (root : ComplexTubeRoot trial)
    (source : test.input z ∈ E.sourceDomain)
    (reference : trial.reference (test.input z) = fun v => branch (packetRealSourcePath test v))
    (time : trial.anchor (test.input z) = z.re) (height : trial.height (test.input z) = z.im)
    (positive : 0 < broad) (higher : broad + 1 ≤ N) (unit : |z.im| ≤ 1)
    {C₀ C : ℝ} (C₀nonneg : 0 ≤ C₀) (Cnonneg : 0 ≤ C)
    (lower : ∀ j, ‖realJet broad (fun u => (branch (packetRealSourcePath test u) j : ℂ)) z.re‖ ≤ C₀)
    (later : ∀ a ∈ Ico (broad + 1) N, ∀ j,
      ‖realJet a (fun u => (branch (packetRealSourcePath test u) j : ℂ)) z.re‖ ≤ C)
    (smallHeight : (C * ↑(N - (broad + 1)) + trial.constant) * |z.im| ≤ 1) :
    ‖root.value (test.input z) - branchTaylor branch test (broad - 1) z‖ ≤
      (C₀ + 1) * |z.im| ^ broad := by
  let low := branchTaylor branch test (broad - 1) z
  let middle := branchTaylor branch test broad z
  let high := branchTaylor branch test (N - 1) z
  have rootBound := root.inside (test.input z) source
  have center : trial.center (test.input z) = high := by
    funext j
    change realTaylor (N - 1) (fun u => (trial.reference (test.input z) u j : ℂ))
      (trial.anchor (test.input z)) (trial.height (test.input z)) = _
    rw [reference, time, height]
    rfl
  rw [center, height] at rootBound
  have first : ‖middle - low‖ ≤ C₀ * |z.im| ^ broad := by
    have one : ∀ a ∈ Ico broad (broad + 1), ∀ j,
        ‖realJet a (fun u => (branch (packetRealSourcePath test u) j : ℂ)) z.re‖ ≤ C₀ := by
      intro a ha j
      have bounds := mem_Ico.mp ha
      rw [show a = broad by omega]
      exact lower j
    have jump := branchTaylor_gap branch test z C₀ positive (Nat.le_succ broad) unit C₀nonneg one
    simpa only [middle, low, Nat.succ_sub_one, show broad + 1 - broad = 1 by omega,
      Nat.cast_one, mul_one] using jump
  have tail : ‖high - middle‖ ≤ C * ↑(N - (broad + 1)) * |z.im| ^ (broad + 1) := by
    simpa only [high, middle, Nat.add_sub_cancel] using
      branchTaylor_gap branch test z C (by omega : 0 < broad + 1) higher unit Cnonneg later
  have radius : trial.constant * |z.im| ^ N ≤ trial.constant * |z.im| ^ (broad + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) unit higher) trial.constant_positive.le
  calc
    ‖root.value (test.input z) - low‖ ≤ ‖root.value (test.input z) - high‖ + ‖high - low‖ :=
      by simpa only [dist_eq_norm] using dist_triangle (root.value (test.input z)) high low
    _ ≤ ‖root.value (test.input z) - high‖ + (‖high - middle‖ + ‖middle - low‖) :=
      add_le_add le_rfl (by simpa only [dist_eq_norm] using dist_triangle high middle low)
    _ ≤ C₀ * |z.im| ^ broad + (C * ↑(N - (broad + 1)) + trial.constant) * |z.im| ^ (broad + 1) := by
      linarith [rootBound.trans radius, first, tail]
    _ = C₀ * |z.im| ^ broad + ((C * ↑(N - (broad + 1)) + trial.constant) * |z.im|) * |z.im| ^ broad := by
      rw [pow_succ]
      ring
    _ ≤ C₀ * |z.im| ^ broad + 1 * |z.im| ^ broad :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right smallHeight (pow_nonneg (abs_nonneg _) broad))
    _ = (C₀ + 1) * |z.im| ^ broad := by ring

#print axioms branchTaylor_gap
#print axioms contracted_root_fits_branchTaylor

end Hilbert16.CleanRoom
