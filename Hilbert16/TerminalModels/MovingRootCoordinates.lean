import Mathlib.Analysis.Calculus.FDeriv.Add
import Hilbert16.TerminalModels.AnalyticRootChart
import Hilbert16.TerminalModels.StateEuler
/-! # Exact analytic translations by a moving scalar root -/

noncomputable section

namespace Hilbert16.TerminalModels

open Filter
open scoped Topology

variable {n : ℕ}

theorem root_state_add (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x) (x : Fin n → ℝ) (t : ℝ) :
    root (x + t • Pi.single j 1) = root x := by
  have hz : zeroState j (x + t • Pi.single j 1) = zeroState j x := by
    classical
    ext i
    by_cases hi : i = j
    · subst i; simp [zeroState]
    · simp [zeroState, hi]
  rw [← hroot (x + t • Pi.single j 1), hz, hroot x]

def rootTranslate (j : Fin n) (root : (Fin n → ℝ) → ℝ) (c y : Fin n → ℝ) : Fin n → ℝ :=
  c + y + (root (c + y) - c j) • Pi.single j 1

def rootUntranslate (j : Fin n) (root : (Fin n → ℝ) → ℝ) (c x : Fin n → ℝ) : Fin n → ℝ :=
  x - c + (c j - root x) • Pi.single j 1

theorem rootTranslate_zero (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (hc : root c = c j) : rootTranslate j root c 0 = c := by
  simp [rootTranslate, hc]

theorem rootUntranslate_center (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (hc : root c = c j) : rootUntranslate j root c c = 0 := by
  simp [rootUntranslate, hc]

theorem rootTranslate_untranslate (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x) (c x : Fin n → ℝ) :
    rootTranslate j root c (rootUntranslate j root c x) = x := by
  have harg : c + rootUntranslate j root c x = x + (c j - root x) • Pi.single j 1 := by
    dsimp [rootUntranslate]
    abel
  simp only [rootTranslate, harg, root_state_add j root hroot]
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp; ring
  · simp [hi]

theorem rootUntranslate_translate (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x) (c y : Fin n → ℝ) :
    rootUntranslate j root c (rootTranslate j root c y) = y := by
  have hrootT : root (rootTranslate j root c y) = root (c + y) :=
    root_state_add j root hroot (c + y) (root (c + y) - c j)
  unfold rootUntranslate
  rw [hrootT]
  simp only [rootTranslate]
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp; ring
  · simp [hi]

theorem analyticAt_rootTranslate (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (hroot : AnalyticAt ℝ root c) :
    AnalyticAt ℝ (rootTranslate j root c) 0 := by
  have harg : AnalyticAt ℝ (fun y : Fin n → ℝ => c + y) 0 :=
    analyticAt_const.add analyticAt_id
  have hr : AnalyticAt ℝ (fun y => root (c + y)) 0 := by
    apply AnalyticAt.comp (g := root) (f := fun y : Fin n → ℝ => c + y)
    · simpa only [add_zero] using hroot
    · exact harg
  exact harg.add ((hr.sub analyticAt_const).smul analyticAt_const)

theorem analyticAt_rootUntranslate (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (c : Fin n → ℝ) (hroot : AnalyticAt ℝ root c) :
    AnalyticAt ℝ (rootUntranslate j root c) c :=
  (analyticAt_id.sub analyticAt_const).add ((analyticAt_const.sub hroot).smul analyticAt_const)

/-- The moving root is constant in the independent state direction. -/
theorem root_state_fderiv (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x)
    (x : Fin n → ℝ) (hx : DifferentiableAt ℝ root x) :
    fderiv ℝ root x (Pi.single j 1) = 0 := by
  let e : Fin n → ℝ := Pi.single j 1
  have hline : HasFDerivAt (fun t : ℝ => x + t • e)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight e) 0 :=
    ((hasFDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd : HasFDerivAt (fun t : ℝ => root (x + t • e))
      ((fderiv ℝ root x).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight e)) 0 := by
    have hx' : HasFDerivAt root (fderiv ℝ root x) (x + (0 : ℝ) • e) := by
      simpa only [zero_smul, add_zero] using hx.hasFDerivAt
    exact hx'.comp 0 hline
  have heq : (fun t : ℝ => root (x + t • e)) = fun _ : ℝ => root x :=
    funext (root_state_add j root hroot x)
  rw [heq] at hd
  have he := hd.unique (hasFDerivAt_const (root x) (0 : ℝ))
  have hv := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  simpa [e] using hv

/-- The full inverse-coordinate derivative retains the moving-center term
in every direction, and its state derivative is exactly one.
Source: 10-terminal.tex:199–218. -/
theorem rootUntranslate_fderiv (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x)
    (c x : Fin n → ℝ) (hx : DifferentiableAt ℝ root x) :
    (∀ v, fderiv ℝ (rootUntranslate j root c) x v =
      v - fderiv ℝ root x v • Pi.single j 1) ∧
      fderiv ℝ (rootUntranslate j root c) x (Pi.single j 1) = Pi.single j 1 := by
  have hd : HasFDerivAt (rootUntranslate j root c)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) -
        (fderiv ℝ root x).smulRight (Pi.single j 1)) x := by
    convert ((hasFDerivAt_id x).sub_const c).add
      ((hx.hasFDerivAt.const_sub (c j)).smul_const (Pi.single j 1)) using 1 <;>
      ext v i <;> simp [rootUntranslate] <;> ring
  constructor
  · intro v
    rw [hd.fderiv]
    simp
  · rw [hd.fderiv]
    simp [root_state_fderiv j root hroot x hx]

theorem rootTranslate_fderiv (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x)
    (c y : Fin n → ℝ) (hy : DifferentiableAt ℝ root (c + y)) :
    (∀ v, fderiv ℝ (rootTranslate j root c) y v =
      v + fderiv ℝ root (c + y) v • Pi.single j 1) ∧
      fderiv ℝ (rootTranslate j root c) y (Pi.single j 1) = Pi.single j 1 := by
  have hbase : HasFDerivAt (fun z : Fin n → ℝ => c + z)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) y :=
    (hasFDerivAt_id y).const_add c
  have hr : HasFDerivAt (fun z : Fin n → ℝ => root (c + z))
      (fderiv ℝ root (c + y)) y := by
    convert hy.hasFDerivAt.comp y hbase using 1 <;>
      simp [Function.comp_def]
  have hd : HasFDerivAt (rootTranslate j root c)
      (ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        (fderiv ℝ root (c + y)).smulRight (Pi.single j 1)) y :=
    hbase.add ((hr.sub_const (c j)).smul_const (Pi.single j 1))
  constructor
  · intro v
    rw [hd.fderiv]
    simp
  · rw [hd.fderiv]
    simp [root_state_fderiv j root hroot (c + y) hy]

theorem rootTranslate_zero_slice (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x) (c y : Fin n → ℝ) :
    rootTranslate j root c (zeroState j y) = Function.update (c + y) j (root (c + y)) := by
  have harg : c + zeroState j y = c + y + (-y j) • Pi.single j 1 := by
    classical
    ext i
    by_cases hi : i = j
    · subst i; simp [zeroState]
    · simp [zeroState, hi]
  have hr : root (c + zeroState j y) = root (c + y) := by
    rw [harg, root_state_add j root hroot]
  simp only [rootTranslate, hr]
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp [zeroState]
  · simp [zeroState, hi]

theorem rootTranslate_zero_inverse_slice (j : Fin n) (root : (Fin n → ℝ) → ℝ)
    (hroot : ∀ x, root (zeroState j x) = root x) (c x : Fin n → ℝ) :
    rootTranslate j root c (zeroState j (rootUntranslate j root c x)) =
      Function.update x j (root x) := by
  rw [rootTranslate_zero_slice j root hroot]
  have harg : c + rootUntranslate j root c x = x + (c j - root x) • Pi.single j 1 := by
    dsimp [rootUntranslate]
    abel
  rw [harg, root_state_add j root hroot]
  classical
  ext i
  by_cases hi : i = j
  · subst i; simp
  · simp [hi]

#print axioms rootTranslate_untranslate
#print axioms rootUntranslate_fderiv
#print axioms rootTranslate_fderiv

end Hilbert16.TerminalModels
