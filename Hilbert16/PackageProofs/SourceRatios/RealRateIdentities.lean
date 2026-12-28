import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffLeading
/-!
# Real rate and background identities

Source: 03-separation.tex:640–655,959–1001.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem smallest_rate_eq_exp (P : FreePath F) {u : ℝ} (hu : P.start < u) :
    P.rate P.smallestNode u = Real.exp u := by
  have heq : P.referenceLog P.smallestNode =ᶠ[𝓝 u] Real.exp := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact P.smallest_log v hv
  exact heq.deriv_eq.trans (Real.hasDerivAt_exp u).deriv


theorem path_rate_dependent_identity (P : FreePath F) (r : Fin m)
    (hr : r ∉ Set.range F.freeNode) {u : ℝ} (hu : P.start < u) :
    P.rate r u = (∑ l, F.coefficient r l * P.scale l u * P.rate l u) +
      deriv (fun v => P.referenceBackground v r) u := by
  have hscale (l : Fin m) : HasDerivAt (P.scale l) (P.scale l u * P.rate l u) u :=
    ((P.referenceLog_smooth l).differentiable (by simp) u).hasDerivAt.exp
  have hsum : HasDerivAt (fun v => ∑ l, F.coefficient r l * P.scale l v)
      (∑ l, F.coefficient r l * (P.scale l u * P.rate l u)) u :=
    HasDerivAt.fun_sum fun l _ => (hscale l).const_mul (F.coefficient r l)
  have hbg : Differentiable ℝ (fun v => P.referenceBackground v r) :=
    (contDiff_pi.mp P.referenceBackground_smooth r).differentiable (by simp)
  have heq : P.referenceLog r =ᶠ[𝓝 u]
      (fun v => (∑ l, F.coefficient r l * P.scale l v) + P.referenceBackground v r) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact P.dependent_agreement r v hv hr
  simpa only [FreePath.rate, mul_assoc] using heq.deriv_eq.trans (hsum.add (hbg u).hasDerivAt).deriv


variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

/-- The actual derivative of a shared real background has its original
common first-jet bound. -/
theorem abs_deriv_referenceBackground_le (i : ι) (r : Fin m) {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) :
    |deriv (fun v => (A.test i).path.referenceBackground v r) u| ≤ A.commonBound := by
  have hbg : Differentiable ℝ (fun v => (A.test i).path.referenceBackground v r) :=
    (contDiff_pi.mp (A.test i).path.referenceBackground_smooth r).differentiable (by simp)
  have hd := (hbg u).hasDerivAt.ofReal_comp
  have href : (A.backgroundControl i true r r).reference =
      fun v => ((A.test i).path.referenceBackground v r : ℂ) := by
    funext v
    exact A.background_reference i true r r v
  have h := controlled_background_reference_jet_bound A i true r r (a := 1) (by omega) hu
  rw [href] at h
  simpa only [realJet, Function.iterate_one, hd.deriv, Complex.norm_real, Real.norm_eq_abs] using h

end Hilbert16.PackageProofs.SourceRatios
