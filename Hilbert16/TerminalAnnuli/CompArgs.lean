import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Arguments of trimmed logarithmic letters

A trimmed letter runs a bounded forward passage from the left endpoint, a
bounded backward passage from the right endpoint, and the library kernel on
the clock interval between them. Its admitted base also asks the forward
passage from the backward end to be admitted, which is what makes the
backward passage invertible in the proposed right state.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) (i j : Fin C.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
  (M2 : MixedRoom D.reverse.spec) (Δ : ℝ)

section Defs

variable {C}

/-- The ordinary block of the letter parameter. -/
def lord (y : Space (logParamCount C (k := k) (r := r) + 4)) : Space k :=
  fun l => leta y (Fin.castSucc l)

end Defs

/-- The forward passage arguments from the left endpoint. -/
def fwdArgsAt (y : Space (logParamCount C (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (lord y) (lA0 y) (lchi y) (lΘL i y) (lΥL i y) (lΘL i y + Δ)

/-- The backward passage arguments from the right endpoint. -/
def bwdArgsAt (y : Space (logParamCount C (k := k) (r := r) + 4)) : MixedPoint D.reverse.spec :=
  argsFrom D.reverse (lord y) (-lA0 y) (lchi y) (-lΘR j y) (lΥR j y) (-lΘR j y + Δ)

/-- The state after the left trim. -/
def cv1 (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  fwdPass D M1 Δ (lord y) (lA0 y) (lchi y) (lΘL i y) (lΥL i y)

/-- The state before the right trim. -/
def cv2 (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  bwdPass D M2 Δ (lord y) (lA0 y) (lchi y) (lΘR j y) (lΥR j y)

/-- The forward check from the backward end to the right endpoint. -/
def checkArgsAt (y : Space (logParamCount C (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (lord y) (lA0 y) (lchi y) (lΘR j y - Δ) (cv2 C j D M2 Δ y) (lΘR j y)

/-- The library kernel arguments on the trimmed interval. -/
def compArgs (y : Space (logParamCount C (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (lord y) (lA0 y) (lchi y) (lΘL i y + Δ) (cv1 C i D M1 Δ y) (lΘR j y - Δ)

/-- The output displacement of a trimmed letter. -/
def compOutput (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  cv2 C j D M2 Δ y - cv1 C i D M1 Δ y - lA0 y * ((lΘR j y - Δ) - (lΘL i y + Δ))

/-- The set where both passages are admitted. -/
def passSet : Set (Space (logParamCount C (k := k) (r := r) + 4)) :=
  logChartSet C i j ∩ (fwdArgsAt C i D Δ ⁻¹' M1.domain ∩ bwdArgsAt C j D Δ ⁻¹' M2.domain)

section Analytic

variable {C i j D M1 M2 Δ}

theorem lord_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (lord (C := C) (k := k) (r := r)) y :=
  AnalyticAt.pi fun l => analyticAt_pi_iff.mp (leta_analytic y) _

theorem fwdArgsAt_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (fwdArgsAt C i D Δ) y :=
  argsFrom_analytic D (lord_analytic y) (lA0_analytic y) (lchi_analytic y)
    (lΘL_analytic i j hy) (lΥL_analytic i j hy) ((lΘL_analytic i j hy).add analyticAt_const)

theorem bwdArgsAt_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (bwdArgsAt C j D Δ) y :=
  argsFrom_analytic D.reverse (lord_analytic y) (lA0_analytic y).neg (lchi_analytic y)
    (lΘR_analytic i j hy).neg (lΥR_analytic i j hy) ((lΘR_analytic i j hy).neg.add analyticAt_const)

theorem cv1_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ passSet C i j D M1 M2 Δ) : AnalyticAt ℝ (cv1 C i D M1 Δ) y := by
  have h := (M1.transfer_analytic _ hy.2.1).comp (fwdArgsAt_analytic (Δ := Δ) (D := D) hy.1)
  exact ((lΥL_analytic i j hy.1).add ((lA0_analytic y).mul analyticAt_const)).add h

theorem cv2_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ passSet C i j D M1 M2 Δ) : AnalyticAt ℝ (cv2 C j D M2 Δ) y := by
  have h := (M2.transfer_analytic _ hy.2.2).comp (bwdArgsAt_analytic (Δ := Δ) (D := D) hy.1)
  exact ((lΥR_analytic i j hy.1).add ((lA0_analytic y).neg.mul analyticAt_const)).add h

theorem passSet_open : IsOpen (passSet C i j D M1 M2 Δ) := by
  have hc1 : ContinuousOn (fwdArgsAt C i D Δ) (logChartSet C i j) := fun y hy =>
    (fwdArgsAt_analytic hy).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (bwdArgsAt C j D Δ) (logChartSet C i j) := fun y hy =>
    (bwdArgsAt_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage logChartSet_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h2 := hc2.isOpen_inter_preimage logChartSet_open
    (undampedMixedDomain_open D.reverse.spec M2.amp M2.inRad M2.pSlack M2.maxSlope)
  have : passSet C i j D M1 M2 Δ =
      (logChartSet C i j ∩ fwdArgsAt C i D Δ ⁻¹' M1.domain) ∩
        (logChartSet C i j ∩ bwdArgsAt C j D Δ ⁻¹' M2.domain) := by
    ext y; simp only [passSet, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

theorem compArgs_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ passSet C i j D M1 M2 Δ) : AnalyticAt ℝ (compArgs C i j D M1 Δ) y :=
  argsFrom_analytic D (lord_analytic y) (lA0_analytic y) (lchi_analytic y)
    ((lΘL_analytic i j hy.1).add analyticAt_const) (cv1_analytic hy)
    ((lΘR_analytic i j hy.1).sub analyticAt_const)

theorem checkArgsAt_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ passSet C i j D M1 M2 Δ) : AnalyticAt ℝ (checkArgsAt C j D M2 Δ) y :=
  argsFrom_analytic D (lord_analytic y) (lA0_analytic y) (lchi_analytic y)
    ((lΘR_analytic i j hy.1).sub analyticAt_const) (cv2_analytic hy) (lΘR_analytic i j hy.1)

theorem compOutput_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ passSet C i j D M1 M2 Δ) : AnalyticAt ℝ (compOutput C i j D M1 M2 Δ) y :=
  ((cv2_analytic hy).sub (cv1_analytic hy)).sub ((lA0_analytic y).mul
    (((lΘR_analytic i j hy.1).sub analyticAt_const).sub
      ((lΘL_analytic i j hy.1).add analyticAt_const)))

end Analytic

/-- The admitted base of a trimmed letter. -/
def compBase (M : MixedRoom D.spec) : Set (Space (logParamCount C (k := k) (r := r) + 4)) :=
  passSet C i j D M1 M2 Δ ∩ (compArgs C i j D M1 Δ ⁻¹' M.domain ∩
    checkArgsAt C j D M2 Δ ⁻¹' M1.domain)

theorem compBase_open (M : MixedRoom D.spec) : IsOpen (compBase C i j D M1 M2 Δ M) := by
  have hc : ContinuousOn (compArgs C i j D M1 Δ) (passSet C i j D M1 M2 Δ) := fun y hy =>
    (compArgs_analytic hy).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (checkArgsAt C j D M2 Δ) (passSet C i j D M1 M2 Δ) := fun y hy =>
    (checkArgsAt_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage passSet_open
    (undampedMixedDomain_open D.spec M.amp M.inRad M.pSlack M.maxSlope)
  have h2 := hc'.isOpen_inter_preimage passSet_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have : compBase C i j D M1 M2 Δ M =
      (passSet C i j D M1 M2 Δ ∩ compArgs C i j D M1 Δ ⁻¹' M.domain) ∩
        (passSet C i j D M1 M2 Δ ∩ checkArgsAt C j D M2 Δ ⁻¹' M1.domain) := by
    ext y; simp only [compBase, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

#print axioms passSet_open
#print axioms compBase_open

end Hilbert16.TerminalAnnuli
