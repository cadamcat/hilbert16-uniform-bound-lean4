import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawTaylorRepresentatives
/-! # Coordinate jets and finite colored Taylor derivatives -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set Filter
open scoped Topology BigOperators

variable {s : ℕ} {f : ComplexSpace s → ℂ} {z : ComplexSpace s}

/-- A finite coloring records exactly the coordinate vectors in the
multilinear derivative, in their original slot order. -/
theorem analyticCoordinateJet_ofFn {p : ℕ} (hf : AnalyticAt ℂ f z)
    (color : Fin p → Fin s) :
    analyticCoordinateJet (List.ofFn color) f z =
      iteratedFDeriv ℂ p f z (fun q => Pi.single (color q) 1) := by
  induction p generalizing z with
  | zero => simp [analyticCoordinateJet]
  | succ p ih =>
    have hfg : analyticCoordinateJet (List.ofFn (fun q : Fin p => color q.succ)) f =ᶠ[𝓝 z]
        fun y => iteratedFDeriv ℂ p f y (fun q => Pi.single (color q.succ) 1) := by
      filter_upwards [hf.eventually_analyticAt] with y hy
      exact ih hy (fun q => color q.succ)
    have hj : AnalyticAt ℂ (iteratedFDeriv ℂ p f) z :=
      (show AnalyticOnNhd ℂ f {y | AnalyticAt ℂ f y} from fun _ hy => hy).iteratedFDeriv p z hf
    rw [List.ofFn_succ]
    simp only [analyticCoordinateJet]
    rw [hfg.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hj.differentiableAt]
    rfl

/-- The derivative on repeated increments is the actual finite colored
Taylor sum. Each coloring contributes its ordered coordinate jet and the
product of the selected increment coordinates. -/
theorem iteratedFDeriv_repeated_colored (hf : AnalyticAt ℂ f z) (p : ℕ)
    (v : ComplexSpace s) :
    iteratedFDeriv ℂ p f z (fun _ => v) =
      ∑ color : Fin p → Fin s, analyticCoordinateJet (List.ofFn color) f z *
        ∏ q : Fin p, v (color q) := by
  classical
  let L := iteratedFDeriv ℂ p f z
  have hcoord : (fun _ : Fin p => v) =
      fun _ => ∑ i : Fin s, v i • Pi.single i (1 : ℂ) := by
    funext q j
    simp [Pi.single_apply]
  calc
    L (fun _ => v) = L (fun _ => ∑ i : Fin s, v i • Pi.single i (1 : ℂ)) :=
      congrArg L hcoord
    _ = ∑ color : Fin p → Fin s,
        L (fun q => v (color q) • Pi.single (color q) (1 : ℂ)) :=
      L.toMultilinearMap.map_sum (fun (_ : Fin p) (i : Fin s) => v i • Pi.single i (1 : ℂ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro color _
      calc
        L (fun q => v (color q) • Pi.single (color q) (1 : ℂ)) =
            (∏ q : Fin p, v (color q)) • L (fun q => Pi.single (color q) (1 : ℂ)) :=
          L.toMultilinearMap.map_smul_univ
            (fun q => v (color q)) (fun q => Pi.single (color q) (1 : ℂ))
        _ = _ := by
          change (∏ q : Fin p, v (color q)) *
            iteratedFDeriv ℂ p f z (fun q => Pi.single (color q) 1) = _
          rw [← analyticCoordinateJet_ofFn hf color, mul_comm]

end Hilbert16.AnalyticOperations
