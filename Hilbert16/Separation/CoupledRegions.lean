import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandDefectDecay
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.SourceGeometry
/-!
Regularity of the named coupled pieces and collars follows from the
continuous good and entering boundaries. These open regions transfer
actual retained-rate derivatives to their selected local formulas.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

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
  filter_upwards [(bandRoom_domain_isOpen (geometry.room sign j)).mem_nhds hz.1,
    hleft.continuousAt.eventually_lt hwidth hz.2] with w hw hcollar
  exact ⟨hw, hcollar⟩

/-- The collar widths occurring in a selected interior are all inner
widths, so every selected coupled interior is open. -/
theorem coupledInterior_isOpen (geometry : AngularGeometry P) (sign : Bool)
    (j p : Fin m) : IsOpen (coupledInterior geometry sign j p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hstart : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1.1
  have hheight : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  have hprevious : ∀ᶠ w in 𝓝 z, ∀ h : 0 < j.val,
      (geometry.room sign ⟨j.val - 1, by omega⟩).good w.re +
        (geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth w.re < signedHeight sign w := by
    by_cases hj : 0 < j.val
    · let prev : Fin m := ⟨j.val - 1, by omega⟩
      have hprev : prev.val + 1 < m := by dsimp only [prev]; have := j.isLt; omega
      have hboundary := ((geometry.room sign prev).continuous_good.continuousAt.add
        (inner_collarWidth_continuousAt geometry sign prev hprev hstart)).comp
          Complex.continuous_re.continuousAt
      have hvalue : (geometry.room sign prev).good z.re +
          (geometry.room sign prev).collarWidth z.re < signedHeight sign z := hz.2.1 hj
      filter_upwards [hboundary.eventually_lt hheight.continuousAt hvalue] with w hw h
      exact hw
    · exact Eventually.of_forall fun _ h => (hj h).elim
  have hfollowing : ∀ᶠ w in 𝓝 z, j < p → signedHeight sign w <
      (geometry.room sign j).good w.re - (geometry.room sign j).collarWidth w.re := by
    by_cases hjp : j < p
    · have hj : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjp; omega
      have hboundary := ((geometry.room sign j).continuous_good.continuousAt.sub
        (inner_collarWidth_continuousAt geometry sign j hj hstart)).comp
          Complex.continuous_re.continuousAt
      filter_upwards [hheight.continuousAt.eventually_lt hboundary (hz.2.2 hjp)] with w hw _
      exact hw
    · exact Eventually.of_forall fun _ h => (hjp h).elim
  filter_upwards [(bandRoom_domain_isOpen (geometry.room sign j)).mem_nhds hz.1,
    hprevious, hfollowing] with w hw hprev hnext
  exact ⟨hw, hprev, hnext⟩

/-- An actual selected interior stays below its own side; the outer case
uses its membership in the coupled domain. -/
theorem coupledInterior_below_own_side (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledInterior geometry sign j p) (hd : z ∈ coupledDomain geometry sign p) :
    signedHeight sign z < (geometry.room sign j).side z.re := by
  by_cases hinner : j < p
  · have hstop := hz.2.2 hinner
    have hcollar := (geometry.room sign j).collar_positive z.re hz.1.1
    have hside := (geometry.room sign j).side_positive z.re hz.1.1
    have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
    linarith
  · have heq : j = p := le_antisymm hjp (le_of_not_gt hinner)
    rw [heq]
    exact coupledDomain_below_outer_side geometry hd

/-- Endpoint-complete pure pieces still stay strictly below their own side. -/
theorem coupledClosedInterior_below_own_side (geometry : AngularGeometry P)
    {sign : Bool} {j p : Fin m} {z : ℂ} (hjp : j ≤ p)
    (hz : z ∈ coupledClosedInterior geometry sign j p)
    (hd : z ∈ coupledDomain geometry sign p) :
    signedHeight sign z < (geometry.room sign j).side z.re := by
  by_cases hinner : j < p
  · have hstop := hz.2.2 hinner
    have hcollar := (geometry.room sign j).collar_positive z.re hz.1.1
    have hside := (geometry.room sign j).side_positive z.re hz.1.1
    have horder := ((geometry.room sign j).ordered z.re hz.1.1).2.1
    linarith
  · have heq : j = p := le_antisymm hjp (le_of_not_gt hinner)
    rw [heq]
    exact coupledDomain_below_outer_side geometry hd

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The neighborhood identity at an endpoint-complete pure piece transfers
its actual derivative defect, including both collar endpoints. -/
theorem coupled_rate_defect_on_closed_interior (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ} (hjp : j ≤ p) (hpr : p ≤ r)
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j p)
    (hd : z ∈ coupledDomain (A.test i).geometry sign p) :
    pathDefect ((G.packet i sign).rate r) z =
      pathDefect (((A.test i).geometry.determination sign j).scale r) z :=
  pathDefect_congr ((G.packet i sign).closed_rate_local j hjp r z hpr hz hd)

/-- Actual retained-rate defects agree with their current-band defects on
the selected interior, by local equality on open named domains. -/
theorem coupled_rate_defect_on_interior (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ} (hjp : j ≤ p) (hpr : p ≤ r)
    (hz : z ∈ coupledInterior (A.test i).geometry sign j p)
    (hd : z ∈ coupledDomain (A.test i).geometry sign p) :
    pathDefect ((G.packet i sign).rate r) z =
      pathDefect (((A.test i).geometry.determination sign j).scale r) z := by
  apply pathDefect_congr
  filter_upwards [(coupledInterior_isOpen (A.test i).geometry sign j p).mem_nhds hz,
    (Q.domains_open i sign).mem_nhds hd] with w hw hdomain
  exact (G.packet i sign).rate_piece j hjp r w hpr hw hdomain

/-- Actual retained-rate defects agree with the exact selected interpolation
on each open join collar. -/
theorem coupled_rate_defect_on_collar (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ} (hjp : j < p) (hpr : p ≤ r)
    (hz : z ∈ ((A.test i).geometry.room sign j).collar)
    (hd : z ∈ coupledDomain (A.test i).geometry sign p) :
    pathDefect ((G.packet i sign).rate r) z =
      pathDefect (fun w => (1 - ((G.packet i sign).joinRule j hjp).value w) *
        ((A.test i).geometry.determination sign j).scale r w +
        ((G.packet i sign).joinRule j hjp).value w *
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r w) z := by
  have hj : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjp; omega
  apply pathDefect_congr
  filter_upwards [(inner_collar_isOpen (A.test i).geometry sign j hj).mem_nhds hz,
    (Q.domains_open i sign).mem_nhds hd] with w hw hdomain
  exact (G.packet i sign).rate_interpolation j hjp r w hpr hw hdomain

/-- Actual retained rates inherit the common current-band defect envelope
on every selected interior of the coupled domain in the forward window.
Source: 03-separation.tex:91–112,174–205,379–411. -/
theorem exists_coupled_interior_rate_defect_decay (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j r : Fin m) z, j ≤ p → p ≤ r →
        z ∈ coupledInterior (A.test i).geometry sign j p →
        z ∈ coupledDomain (A.test i).geometry sign p →
        (A.test i).workingAnchor - R.backstep ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        ‖pathDefect ((G.packet i sign).rate r) z‖ ≤ K * Real.exp (-z.re) := by
  obtain ⟨far, K, hK, hbase, hdecay⟩ := exists_inward_band_defect_decay_threshold G Q
  refine ⟨far, K, hK, hbase, ?_⟩
  intro i sign j r z hjp hpr hz hd hanchor hready
  rw [coupled_rate_defect_on_interior Q hjp hpr hz hd]
  exact (hdecay i sign j p r z hz.1
    (coupledInterior_below_own_side (A.test i).geometry hjp hz hd).le hjp
    (by omega) hpr hanchor hready).2 hpr

end Hilbert16.Separation

#print axioms Hilbert16.Separation.inner_collarWidth_eq
#print axioms Hilbert16.Separation.inner_collarWidth_continuousAt
#print axioms Hilbert16.Separation.inner_collar_isOpen
#print axioms Hilbert16.Separation.coupledInterior_isOpen
#print axioms Hilbert16.Separation.coupledInterior_below_own_side
#print axioms Hilbert16.Separation.coupled_rate_defect_on_interior
#print axioms Hilbert16.Separation.coupled_rate_defect_on_collar
#print axioms Hilbert16.Separation.exists_coupled_interior_rate_defect_decay

#print axioms Hilbert16.Separation.coupledClosedInterior_below_own_side
#print axioms Hilbert16.Separation.coupled_rate_defect_on_closed_interior
