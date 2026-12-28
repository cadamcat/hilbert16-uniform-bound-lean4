import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.RelativeStripDerivativeProof

open Hilbert16.Blueprint Set
open scoped Topology

lemma reference_differentiable {N : ℕ} (s : OrdinaryTest 1 (0 : Space 1) N)
    (b : ℝ) (strip : ∀ z : ℂ, b < z.re → |z.im| < s.halfWidth → z ∈ s.domain)
    {u : ℝ} (hu : b < u) :
    DifferentiableAt ℝ (fun v => (s.real_reference v 0 : ℂ)) u := by
  have hmem (v : ℝ) (hv : b < v) : (v : ℂ) ∈ s.domain :=
    strip v (by simpa using hv) (by simpa using s.halfWidth_positive)
  have hd : DifferentiableAt ℂ (fun z => s.value z 0) (u : ℂ) :=
    (differentiableAt_pi.mp (s.holomorphic _ (hmem u hu)).differentiableAt) 0
  have hr : DifferentiableAt ℝ (fun v : ℝ => s.value (v : ℂ) 0) u :=
    (hd.restrictScalars ℝ).comp u Complex.ofRealCLM.differentiableAt
  apply hr.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact (congrFun (s.real_agreement v (hmem v hv)) 0).symm

lemma reference_sub_le {N : ℕ} (s : OrdinaryTest 1 (0 : Space 1) N)
    (b C : ℝ) (strip : ∀ z : ℂ, b < z.re → |z.im| < s.halfWidth → z ∈ s.domain)
    (bound : ∀ u : ℝ, (u : ℂ) ∈ s.domain → b < u →
      ‖realJet 1 (fun v => (s.real_reference v 0 : ℂ)) u‖ ≤ C)
    {u v : ℝ} (hu : b < u) (hv : b < v) :
    ‖(s.real_reference v 0 : ℂ) - (s.real_reference u 0 : ℂ)‖ ≤ C * |v - u| := by
  apply (convex_Ioi b).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => reference_differentiable s b strip hx) ?_ hu hv
  intro x hx
  simpa [realJet] using bound x
    (strip x hx (by simpa using s.halfWidth_positive)) hx

end Hilbert16.OrdinaryPacketPackages.RelativeStripDerivativeProof
