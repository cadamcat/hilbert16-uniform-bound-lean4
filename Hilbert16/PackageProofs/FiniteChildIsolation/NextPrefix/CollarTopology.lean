import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
/-!
# Continuity and openness of the original inner collars

The entering boundary of the next band expresses the inner collar width
as a difference of continuous functions on the original forward ray.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- An inner collar width is the difference between its good boundary and
the next band's continuous entering boundary. -/
theorem inner_collarWidth_eq (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign j).collarWidth u = (geometry.room sign j).good u -
      (geometry.room sign ⟨j.val + 1, hj⟩).lower u := by
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have heq := geometry.entering_boundary sign next hnext u hu
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  rw [hprev] at heq
  change (geometry.room sign ⟨j.val + 1, hj⟩).lower u = _ at heq
  linarith

/-- Every collar width used by an actual join is continuous along the
common open forward ray, without an additional regularity assumption. -/
theorem inner_collarWidth_continuousAt (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) {u : ℝ} (hu : geometry.commonStart < u) :
    ContinuousAt (geometry.room sign j).collarWidth u := by
  have heq : (geometry.room sign j).collarWidth =ᶠ[𝓝 u]
      (fun v => (geometry.room sign j).good v - (geometry.room sign ⟨j.val + 1, hj⟩).lower v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    exact inner_collarWidth_eq geometry sign j hj hv
  exact ((geometry.room sign j).continuous_good.sub
    (geometry.room sign ⟨j.val + 1, hj⟩).continuous_lower).continuousAt.congr_of_eventuallyEq heq

/-- Every named collar used by an actual join is open. -/
theorem inner_collar_isOpen (geometry : AngularGeometry P) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) : IsOpen (geometry.room sign j).collar := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  have hheight : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hleft : Continuous (fun w : ℂ => |signedHeight sign w - (geometry.room sign j).good w.re|) :=
    (hheight.sub ((geometry.room sign j).continuous_good.comp Complex.continuous_re)).abs
  have hwidth := (inner_collarWidth_continuousAt geometry sign j hj hstart).comp
    Complex.continuous_re.continuousAt
  filter_upwards [(Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.bandRoom_domain_isOpen (geometry.room sign j)).mem_nhds hz.1,
    hleft.continuousAt.eventually_lt hwidth hz.2] with w hw hcollar
  exact ⟨hw, hcollar⟩

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
