import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.ScaledBranch
/-!
# Analytic dependence of a scale-free passage argument

The packed argument depends analytically on the initial logarithm, the final
logarithm, and the input chart state. Ordinary factor data, profile
coefficients, exponents, and the amplitude stay fixed.
Source: 10-terminal.tex:160–173,190–195.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {n r : ℕ}

theorem snocSpace_analytic {m : ℕ} (q : Space m × ℝ) :
    AnalyticAt ℝ (fun w : Space m × ℝ => (Fin.snoc w.1 w.2 : Space (m + 1))) q := by
  apply AnalyticAt.pi
  intro k
  refine Fin.lastCases ?_ ?_ k
  · simp only [Fin.snoc_last]
    exact analyticAt_snd
  · intro i
    simp only [Fin.snoc_castSucc]
    exact ((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt q.1).comp analyticAt_fst

theorem appendSpace_analytic {m k : ℕ} (q : Space m × Space k) :
    AnalyticAt ℝ (fun w : Space m × Space k => Fin.append w.1 w.2) q := by
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [Fin.append_left]
    exact ((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt q.1).comp analyticAt_fst
  · intro i
    simp only [Fin.append_right]
    exact ((ContinuousLinearMap.proj i : Space k →L[ℝ] ℝ).analyticAt q.2).comp analyticAt_snd

/-- The scale-free packing is analytic in the two endpoint logarithms and the
input chart state. -/
theorem scaledPassageArgument_analytic
    (ordinary0 : Space n) (c : Space r) (exponent : Fin r → ℝ) (amplitude : ℝ)
    (q : ℝ × ℝ × ℝ) :
    AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ =>
      scaledPassageArgument ordinary0 c exponent amplitude y.1 y.2.1 y.2.2) q := by
  have hu : AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ => y.1) q := analyticAt_fst
  have hv : AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.1) q :=
    analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.2) q :=
    analyticAt_snd.comp analyticAt_snd
  have hL : AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.1 - y.1) q := hv.sub hu
  have hb : AnalyticAt ℝ (fun y : ℝ × ℝ × ℝ => amplitude * (y.2.1 - y.1)) q :=
    analyticAt_const.mul hL
  have hC : AnalyticAt ℝ
      (fun y : ℝ × ℝ × ℝ => fun j => c j * Real.exp (exponent j * y.1)) q := by
    apply AnalyticAt.pi
    intro j
    exact analyticAt_const.mul ((analyticAt_const.mul hu).rexp')
  have hCL : AnalyticAt ℝ
      (fun y : ℝ × ℝ × ℝ =>
        (Fin.snoc (fun j => c j * Real.exp (exponent j * y.1)) (y.2.1 - y.1) :
          Space (r + 1))) q := by
    have hraw := (snocSpace_analytic (m := r)
      ((fun j => c j * Real.exp (exponent j * q.1)), q.2.1 - q.1)).comp_of_eq
        (hC.prod hL) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have htail : AnalyticAt ℝ
      (fun y : ℝ × ℝ × ℝ =>
        (Fin.snoc
          (Fin.snoc (fun j => c j * Real.exp (exponent j * y.1)) (y.2.1 - y.1) :
            Space (r + 1))
          (amplitude * (y.2.1 - y.1)) : Space (r + 2))) q := by
    have hraw := (snocSpace_analytic (m := r + 1)
      ((Fin.snoc (fun j => c j * Real.exp (exponent j * q.1)) (q.2.1 - q.1) :
          Space (r + 1)),
        amplitude * (q.2.1 - q.1))).comp_of_eq (hCL.prod hb) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have happ : AnalyticAt ℝ
      (fun y : ℝ × ℝ × ℝ =>
        Fin.append ordinary0
          (Fin.snoc
            (Fin.snoc (fun j => c j * Real.exp (exponent j * y.1)) (y.2.1 - y.1) :
              Space (r + 1))
            (amplitude * (y.2.1 - y.1)) : Space (r + 2))) q := by
    have hconst : AnalyticAt ℝ (fun _ : ℝ × ℝ × ℝ => ordinary0) q := analyticAt_const
    have hraw := (appendSpace_analytic (m := n) (k := r + 2)
      (ordinary0,
        (Fin.snoc
          (Fin.snoc (fun j => c j * Real.exp (exponent j * q.1)) (q.2.1 - q.1) :
            Space (r + 1))
          (amplitude * (q.2.1 - q.1)) : Space (r + 2)))).comp_of_eq
        (hconst.prod htail) rfl
    rw [Function.comp_def] at hraw
    exact hraw
  have hraw := (snocSpace_analytic (m := n + (r + 2))
    (Fin.append ordinary0
      (Fin.snoc
        (Fin.snoc (fun j => c j * Real.exp (exponent j * q.1)) (q.2.1 - q.1) :
          Space (r + 1))
        (amplitude * (q.2.1 - q.1)) : Space (r + 2)),
      q.2.2)).comp_of_eq (happ.prod hz) rfl
  rw [Function.comp_def] at hraw
  simpa [scaledPassageArgument] using hraw

#print axioms snocSpace_analytic
#print axioms appendSpace_analytic
#print axioms scaledPassageArgument_analytic

end Hilbert16.BoxKernels
