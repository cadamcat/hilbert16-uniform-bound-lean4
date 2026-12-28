import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.PacketTests
/-!
# Independent derivatives of coordinate exponentials

Source: 03-separation.tex:132–147,1065–1116; 04-calculus.tex:101–109.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

private def terminalCoordinateExpFactor {d : ℕ} (j : Fin d) (c : ℂ)
    (slot : ComplexDerivativeSlot d) : ℂ :=
  if slot.1 = j then c * (if slot.2 then Complex.I else 1) else 0

private def terminalCoordinateExpCoefficient {d : ℕ} (j : Fin d) (c : ℂ) :
    List (ComplexDerivativeSlot d) → ℂ
  | [] => 1
  | slot :: rest => terminalCoordinateExpCoefficient j c rest *
      terminalCoordinateExpFactor j c slot

private theorem terminalCoordinateExponential_jet {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    complexIndependentJet word (fun y => Complex.exp (c * y j)) x =
      terminalCoordinateExpCoefficient j c word * Complex.exp (c * x j) := by
  induction word generalizing x with
  | nil => simp [complexIndependentJet, terminalCoordinateExpCoefficient]
  | cons slot rest ih =>
      obtain ⟨i, im⟩ := slot
      have hfun : complexIndependentJet rest (fun y => Complex.exp (c * y j)) =
          fun y => terminalCoordinateExpCoefficient j c rest *
            Complex.exp (c * y j) := by
        funext y
        exact ih y
      let proj : ComplexSpace d →L[ℝ] ℂ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j
      have hproj : HasFDerivAt (fun y : ComplexSpace d => y j) proj x := by
        change HasFDerivAt ⇑proj proj x
        exact proj.hasFDerivAt
      have harg : HasFDerivAt (fun y : ComplexSpace d => c * y j) (c • proj) x := by
        simpa [mul_comm] using hproj.const_mul c
      have hexp := harg.cexp
      have hmul : fderiv ℝ
          (fun y => terminalCoordinateExpCoefficient j c rest * Complex.exp (c * y j)) x =
            terminalCoordinateExpCoefficient j c rest •
              fderiv ℝ (fun y => Complex.exp (c * y j)) x := by
        exact fderiv_const_mul hexp.differentiableAt _
      change fderiv ℝ
        (complexIndependentJet rest (fun y => Complex.exp (c * y j))) x
        (Pi.single i (if im then Complex.I else 1)) = _
      rw [hfun, hmul, hexp.fderiv]
      simp only [smul_apply, smul_eq_mul]
      simp [terminalCoordinateExpCoefficient, terminalCoordinateExpFactor,
        proj, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
      ring

private theorem terminalCoordinateExpCoefficient_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) :
    ‖terminalCoordinateExpCoefficient j c word‖ ≤ max 1 ‖c‖ ^ word.length := by
  induction word with
  | nil => simp [terminalCoordinateExpCoefficient]
  | cons slot rest ih =>
      have hfactor : ‖terminalCoordinateExpFactor j c slot‖ ≤ max 1 ‖c‖ := by
        by_cases h : slot.1 = j
        · rw [terminalCoordinateExpFactor, if_pos h]
          cases slot.2 <;> simp [Complex.norm_I] <;> exact le_max_right _ _
        · simp [terminalCoordinateExpFactor, h]
      calc
        ‖terminalCoordinateExpCoefficient j c (slot :: rest)‖ ≤
            ‖terminalCoordinateExpCoefficient j c rest‖ *
              ‖terminalCoordinateExpFactor j c slot‖ := norm_mul_le _ _
        _ ≤ max 1 ‖c‖ ^ rest.length * max 1 ‖c‖ :=
          mul_le_mul ih hfactor (norm_nonneg _)
            (pow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1)
              (le_max_left (1 : ℝ) ‖c‖)) _)
        _ = max 1 ‖c‖ ^ (slot :: rest).length := by simp [pow_succ, mul_comm]

private theorem terminalCoordinateExponential_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) (x : ComplexSpace d) :
    ‖complexIndependentJet word (fun y => Complex.exp (c * y j)) x‖ ≤
      max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
  rw [terminalCoordinateExponential_jet]
  calc
    ‖terminalCoordinateExpCoefficient j c word * Complex.exp (c * x j)‖ ≤
        ‖terminalCoordinateExpCoefficient j c word‖ * ‖Complex.exp (c * x j)‖ :=
          norm_mul_le _ _
    _ ≤ max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
      rw [Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right
        (terminalCoordinateExpCoefficient_norm_le j c word) (Real.exp_pos _).le

theorem terminalExpCoord_contDiff {d : ℕ} (j : Fin d) (c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y : ComplexSpace d => Complex.exp (c * y j)) := by
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun y : ComplexSpace d => y j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) j).contDiff
  exact ((contDiff_const.mul hproj).cexp)

theorem terminalExpSubword_norm_le {d : ℕ} (j : Fin d) (c : ℂ)
    (word q : List (ComplexDerivativeSlot d)) (hq : q.Sublist word)
    (x : ComplexSpace d) :
    ‖complexIndependentJet q (fun y => Complex.exp (c * y j)) x‖ ≤
      max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
  calc
    ‖complexIndependentJet q (fun y => Complex.exp (c * y j)) x‖ ≤
        max 1 ‖c‖ ^ q.length * Real.exp ((c * x j).re) :=
      terminalCoordinateExponential_norm_le j c q x
    _ ≤ max 1 ‖c‖ ^ word.length * Real.exp ((c * x j).re) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hbase : (1 : ℝ) ≤ max 1 ‖c‖ := le_max_left _ _
      have hone : ∀ n, (1 : ℝ) ≤ max 1 ‖c‖ ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ]
            exact ih.trans (le_mul_of_one_le_right (le_trans (by norm_num) ih) hbase)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hq.length_le
      rw [ht, pow_add]
      exact le_mul_of_one_le_right
        (pow_nonneg (le_trans (by norm_num) hbase) _) (hone t)

end Hilbert16.PackageProofs.TerminalIsolation
