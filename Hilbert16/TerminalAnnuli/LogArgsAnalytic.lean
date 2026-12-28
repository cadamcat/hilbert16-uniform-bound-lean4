import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Analyticity of logarithmic letter arguments

Every block projection is linear, the charts are analytic on their open
domains, and the mixed layout is a continuous linear equivalence. Hence
the mixed arguments and the output are analytic wherever both endpoints lie
in their charts, and the admitted base is open.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {C : LogChartAtlas P} {i j : Fin C.count}
variable {nL nR r k : ℕ} {D : LogSpecData nL nR r k}

theorem clm_analyticAt {m n : ℕ} (L : Space m →L[ℝ] Space n) (y : Space m) :
    AnalyticAt ℝ L y := L.analyticAt y

theorem latl_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (latl (C := C) (k := k) (r := r)) y :=
  (clm_analyticAt _ _).comp (clm_analyticAt _ y)

theorem leta_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (leta (C := C) (k := k) (r := r)) y :=
  (clm_analyticAt _ _).comp ((clm_analyticAt _ _).comp (clm_analyticAt _ y))

theorem lchi_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (lchi (C := C) (k := k) (r := r)) y :=
  (clm_analyticAt _ _).comp ((clm_analyticAt _ _).comp (clm_analyticAt _ y))

theorem lend_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (lend (C := C) (k := k) (r := r)) y := clm_analyticAt _ y

theorem append_analytic {m n p : ℕ} {f : Space p → Space m} {g : Space p → Space n} {y : Space p}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

theorem leftPt_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (leftPt (C := C) (k := k) (r := r)) y :=
  append_analytic (latl_analytic y) ((clm_analyticAt _ _).comp (lend_analytic y))

theorem rightPt_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (rightPt (C := C) (k := k) (r := r)) y :=
  append_analytic (latl_analytic y) ((clm_analyticAt _ _).comp (lend_analytic y))

theorem logChartSet_open : IsOpen (logChartSet C i j (k := k) (r := r)) := by
  have hl : Continuous (leftPt (C := C) (k := k) (r := r)) :=
    continuous_iff_continuousAt.mpr fun y => (leftPt_analytic y).continuousAt
  have hr : Continuous (rightPt (C := C) (k := k) (r := r)) :=
    continuous_iff_continuousAt.mpr fun y => (rightPt_analytic y).continuousAt
  exact ((C.domain_open i).preimage hl).inter ((C.domain_open j).preimage hr)

variable (i j D)

theorem lΘL_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (lΘL i) y :=
  (C.clock_analytic i _ hy.1).comp (leftPt_analytic y)

theorem lΥL_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (lΥL i) y :=
  (C.state_analytic i _ hy.1).comp (leftPt_analytic y)

theorem lΘR_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (lΘR j) y :=
  (C.clock_analytic j _ hy.2).comp (rightPt_analytic y)

theorem lΥR_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (lΥR j) y :=
  (C.state_analytic j _ hy.2).comp (rightPt_analytic y)

theorem lA0_analytic (y : Space (logParamCount C (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (lA0 (C := C) (k := k) (r := r)) y :=
  analyticAt_pi_iff.mp (leta_analytic y) _

theorem lLen_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (lLen i j) y :=
  (lΘR_analytic i j hy).sub (lΘL_analytic i j hy)

theorem logArgsOf_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (logArgsOf C i j D) y := by
  have hchi : ∀ l, AnalyticAt ℝ (fun y => lchi (C := C) (k := k) (r := r) y l) y :=
    fun l => analyticAt_pi_iff.mp (lchi_analytic y) l
  have hE : AnalyticAt ℝ (lE C i D) y := by
    refine AnalyticAt.pi fun l => ?_
    exact (hchi _).mul (((analyticAt_const.mul (lΘL_analytic i j hy)).add
      (analyticAt_const.mul (lΥL_analytic i j hy))).rexp)
  have hH : AnalyticAt ℝ (lH C i j D) y := by
    refine AnalyticAt.pi fun l => ?_
    exact (hchi _).mul ((((analyticAt_const.mul (lΘR_analytic i j hy)).add
      (analyticAt_const.mul (lΥL_analytic i j hy))).add
      (analyticAt_const.mul ((lA0_analytic y).mul (lLen_analytic i j hy)))).rexp)
  have htuple : AnalyticAt ℝ (fun y => (lLen i j y, (D.κ : ℝ) * lA0 y * lLen i j y,
      lE C i D y, lH C i j D y, (0 : ℝ), leta y)) y :=
    (lLen_analytic i j hy).prod (((analyticAt_const.mul (lA0_analytic y)).mul
      (lLen_analytic i j hy)).prod (hE.prod (hH.prod (analyticAt_const.prod
      (leta_analytic y)))))
  exact ((mixedEquiv nL nR (k + 1)).symm.toContinuousLinearMap.analyticAt _).comp htuple

theorem logOutput_analytic {y : Space (logParamCount C (k := k) (r := r) + 4)}
    (hy : y ∈ logChartSet C i j) : AnalyticAt ℝ (logOutput C i j) y :=
  ((lΥR_analytic i j hy).sub (lΥL_analytic i j hy)).sub
    ((lA0_analytic y).mul (lLen_analytic i j hy))

/-- The admitted base of a logarithmic letter. -/
def logBase (M : MixedRoom D.spec) : Set (Space (logParamCount C (k := k) (r := r) + 4)) :=
  logChartSet C i j ∩ logArgsOf C i j D ⁻¹' M.domain

theorem logBase_open (M : MixedRoom D.spec) : IsOpen (logBase i j D M) := by
  have hc : ContinuousOn (logArgsOf C i j D) (logChartSet C i j) := fun y hy =>
    (logArgsOf_analytic i j D hy).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage logChartSet_open
    (undampedMixedDomain_open D.spec M.amp M.inRad M.pSlack M.maxSlope)

#print axioms logArgsOf_analytic
#print axioms logBase_open

end Hilbert16.TerminalAnnuli
