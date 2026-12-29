import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.PackageProofs.PathEstimates.Construction.CxBoundary
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Uniform
import Hilbert16.PackageProofs.PathEstimates.HorizontalPhase
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Shift
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
import Hilbert16.PackageProofs.RetainedContours.Construction.StartRestrictedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
import Mathlib.Data.NNReal.Basic
/-! # Leading derivative mass for exact triangular paths -/

noncomputable section

namespace Hilbert16.PackageProofs.BackgroundSensitivity

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The derivative of a triangular relation on the real path. -/
theorem rate_eq_of_dependent (P : FreePath F) {i : Fin m} (hi : i ∉ Set.range F.freeNode)
    {u : ℝ} (hu : P.start < u) :
    P.rate i u = ∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
      deriv (fun v => P.referenceBackground v i) u := by
  have hdl : ∀ l, Differentiable ℝ (P.referenceLog l) := fun l =>
    (P.referenceLog_smooth l).differentiable (by simp)
  have hb : Differentiable ℝ (fun v => P.referenceBackground v i) :=
    (contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)
  have heq : P.referenceLog i =ᶠ[𝓝 u]
      (fun v => ∑ l, (F.coefficient i l) * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact P.dependent_agreement i v hv hi
  have hder : HasDerivAt
      (fun v => ∑ l, (F.coefficient i l) * Real.exp (P.referenceLog l v) +
        P.referenceBackground v i)
      (∑ l, F.coefficient i l * (Real.exp (P.referenceLog l u) * P.rate l u) +
        deriv (fun v => P.referenceBackground v i) u) u := by
    refine (HasDerivAt.fun_sum fun l _ => ?_).add (hb u).hasDerivAt
    exact ((hdl l u).hasDerivAt.exp).const_mul _
  unfold FreePath.rate
  rw [heq.deriv_eq, hder.deriv]
  rfl

end Hilbert16.PackageProofs.BackgroundSensitivity
