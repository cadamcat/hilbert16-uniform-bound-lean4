import Hilbert16.Blueprint.Controls
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearization
import Hilbert16.BoxKernels.SimpleZero.FormProof.Linearizer.Defs
import Hilbert16.BoxKernels.SimpleZero.FormProof.Pending.StateDerivFderiv
/-!
# State derivatives of analytic functions are analytic
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.AdditivePrimitives Set Filter
open scoped Topology

/-
Proof sketch:
On the open set `V`, `stateDeriv F w = fderiv ℂ F w (Pi.single (Fin.last _) 1)`
(`stateDeriv_eq_fderiv`, `F` differentiable at `w`), and these agree on a neighbourhood of each
point of `V` (`hV.mem_nhds`). `w ↦ fderiv ℂ F w` is analytic on `V` (`AnalyticOnNhd.fderiv`), and
evaluation at a fixed vector is a continuous linear map; conclude by `AnalyticAt.congr`.
-/
/-- The state derivative of a function analytic on an open set is analytic there. -/
theorem analyticOnNhd_stateDeriv {k r : ℕ} {F : ComplexSpace (k + r + 1) → ℂ}
    {V : Set (ComplexSpace (k + r + 1))} (hV : IsOpen V) (hF : AnalyticOnNhd ℂ F V) :
    AnalyticOnNhd ℂ (stateDeriv F) V := by
  have hEval : AnalyticOnNhd ℂ
      (fun z => fderiv ℂ F z (Pi.single (Fin.last _) 1)) V := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
      ((ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.last _) (1 : ℂ))).comp_analyticOnNhd
        hF.fderiv)
  intro w hw
  refine (hEval w hw).congr ?_
  filter_upwards [hV.mem_nhds hw] with z hz
  exact (stateDeriv_eq_fderiv ((hF z hz).differentiableAt)).symm

end Hilbert16.BoxKernels
