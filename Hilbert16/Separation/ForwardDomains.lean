import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.RootNarrowing
/-!
Real rays in coupled angular domains and the forward readiness required
by their holomorphic proxies. The smallest logarithm also supplies uniform
numerical lower bounds on the closed path ray.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- A lateral coupled domain contains exactly the real ray after its
common start, at every coupling depth. -/
theorem real_mem_coupledDomain_iff (geometry : AngularGeometry P)
    (sign : Bool) (p : Fin m) (u : ℝ) :
    (u : ℂ) ∈ coupledDomain geometry sign p ↔ geometry.commonStart < u := by
  constructor
  · rintro ⟨j, _, hz, _⟩
    simpa only [geometry.common_start, Complex.ofReal_re] using hz.1
  · intro hu
    exact (rootClippedNarrowing geometry p).coupled_subset sign
      (real_mem_rootClipped_coupledDomain geometry sign p hu)

/-- Taking the union of the two lateral domains preserves that exact ray. -/
theorem real_mem_fullCoupledDomain_iff (geometry : AngularGeometry P)
    (p : Fin m) (u : ℝ) :
    (u : ℂ) ∈ fullCoupledDomain geometry p ↔ geometry.commonStart < u := by
  constructor
  · rintro ⟨sign, hz⟩
    exact (real_mem_coupledDomain_iff geometry sign p u).mp hz
  · intro hu
    exact ⟨true, (real_mem_coupledDomain_iff geometry true p u).mpr hu⟩

/-- An actual angular narrowing cannot move the common start backwards. -/
theorem commonStart_le_narrowing (geometry : AngularGeometry P) (p : Fin m)
    (N : AngularNarrowing geometry p) : geometry.commonStart ≤ N.geometry.commonStart := by
  by_contra h
  have hlt : N.geometry.commonStart < geometry.commonStart := lt_of_not_ge h
  let u := (geometry.commonStart + N.geometry.commonStart) / 2
  have hnew : N.geometry.commonStart < u := by dsimp [u]; linarith
  have hold : geometry.commonStart < u :=
    (real_mem_coupledDomain_iff geometry true p u).mp
      (N.coupled_subset true ((real_mem_coupledDomain_iff N.geometry true p u).mpr hnew))
  dsimp [u] at hold
  linarith

/-- Smooth reference logarithms extend the smallest-log clock identity
to the left endpoint of the real path ray. -/
theorem smallest_log_of_start_le (P : FreePath F) {u : ℝ} (hu : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : EqOn (P.referenceLog P.smallestNode) Real.exp (Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, mem_Ici] using hu

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Readiness admits every real point past the common start into the original
full coupled domain. The room-start guard is used explicitly. -/
theorem real_mem_original_of_far_ready (far : CoupledFarThreshold G)
    {i : ι} {u : ℝ} (hstart : (A.test i).geometry.commonStart < u)
    (hready : far.threshold.Ready (A.test i).path u) :
    (u : ℂ) ∈ fullCoupledDomain (A.test i).geometry p := by
  let root : Fin m := ⟨0, by have := p.isLt; omega⟩
  have hroom := far.room_ready i u hstart hready true root
  apply (real_mem_fullCoupledDomain_iff (A.test i).geometry p u).mpr
  simpa only [(A.test i).geometry.common_start] using hroom

/-- Every ready real point strictly past the requested backstep is admitted
into the original domain: the rooms begin at the backstep. -/
theorem real_mem_original_on_backstep_of_far_ready (far : CoupledFarThreshold G)
    {i : ι} {u : ℝ}
    (hu : (A.test i).workingAnchor - R.backstep < u)
    (hready : far.threshold.Ready (A.test i).path u) :
    (u : ℂ) ∈ fullCoupledDomain (A.test i).geometry p :=
  real_mem_original_of_far_ready far ((A.test i).geometry_backstep.trans_lt hu) hready

/-- Every prescribed numerical floor can be imposed by the existing
smallest-log comparison, uniformly even at a path's left endpoint. -/
theorem exists_coupled_threshold_real_floor (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far := enlargeCoupledFarThreshold base (Real.exp (U + 1))
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hstart hready
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
  rw [smallest_log_of_start_le (A.test i).path hstart] at hclock
  have hu := Real.exp_le_exp.mp hclock
  linarith

/-- On an eligible requested real range, forward admission and domain
readiness identify readiness with the strict domain ray. -/
theorem proxy_ready_iff_commonStart_lt (B : CoupledProxyFamily G)
    {i : ι} {u : ℝ} (heligible : (A.test i).BackstepEligible B.far.threshold)
    (hu : (A.test i).workingAnchor - R.backstep + 1 ≤ u)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ u) :
    B.far.threshold.Ready (A.test i).path u ↔ (B.narrowing i).geometry.commonStart < u := by
  constructor
  · intro _
    exact (real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mp
      (B.full_forward_of_eligible i heligible u hu hmargin)
  · intro hstart
    exact B.ready i u
      ((real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p u).mpr hstart)

/-- Proxy readiness persists forward throughout an eligible requested range. -/
theorem proxy_ready_of_le (B : CoupledProxyFamily G) {i : ι} {u v : ℝ}
    (heligible : (A.test i).BackstepEligible B.far.threshold)
    (hu : (A.test i).workingAnchor - R.backstep + 1 ≤ u) (huv : u ≤ v)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ u)
    (hready : B.far.threshold.Ready (A.test i).path u) :
    B.far.threshold.Ready (A.test i).path v := by
  apply (proxy_ready_iff_commonStart_lt B heligible (hu.trans huv) (fun hp => (hmargin hp).trans huv)).mpr
  exact ((proxy_ready_iff_commonStart_lt B heligible hu hmargin).mp hready).trans_le huv

/-- An eligible requested ready point lies strictly after the original
common start. -/
theorem original_commonStart_lt_of_proxy_ready (B : CoupledProxyFamily G)
    {i : ι} {u : ℝ} (heligible : (A.test i).BackstepEligible B.far.threshold)
    (hu : (A.test i).workingAnchor - R.backstep + 1 ≤ u)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ u)
    (hready : B.far.threshold.Ready (A.test i).path u) :
    (A.test i).geometry.commonStart < u :=
  (commonStart_le_narrowing (A.test i).geometry p (B.narrowing i)).trans_lt
    ((proxy_ready_iff_commonStart_lt B heligible hu hmargin).mp hready)

/-- Eligibility puts the narrowed common start strictly before one unit past
the requested backstep endpoint. -/
theorem proxy_commonStart_lt_backstep_of_eligible (B : CoupledProxyFamily G) (i : ι)
    (heligible : (A.test i).BackstepEligible B.far.threshold)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ (A.test i).workingAnchor - R.backstep + 1) :
    (B.narrowing i).geometry.commonStart < (A.test i).workingAnchor - R.backstep + 1 := by
  exact (real_mem_fullCoupledDomain_iff (B.narrowing i).geometry p _).mp
    (B.full_forward_of_eligible i heligible _ le_rfl hmargin)

/-- Domain readiness holds on the eligible backstep window from one unit past
its start. -/
theorem proxy_ready_on_backstep_of_eligible (B : CoupledProxyFamily G) {i : ι} {u : ℝ}
    (heligible : (A.test i).BackstepEligible B.far.threshold)
    (hu : (A.test i).workingAnchor - R.backstep + 1 ≤ u)
    (hmargin : 0 < p.val → (A.test i).geometry.commonStart + 1 ≤ u) :
    B.far.threshold.Ready (A.test i).path u :=
  B.ready i u (B.full_forward_of_eligible i heligible u hu hmargin)

end Hilbert16.Separation

#print axioms Hilbert16.Separation.real_mem_fullCoupledDomain_iff
#print axioms Hilbert16.Separation.commonStart_le_narrowing
#print axioms Hilbert16.Separation.smallest_log_of_start_le
#print axioms Hilbert16.Separation.real_mem_original_of_far_ready
#print axioms Hilbert16.Separation.exists_coupled_threshold_real_floor
#print axioms Hilbert16.Separation.proxy_ready_iff_commonStart_lt
#print axioms Hilbert16.Separation.proxy_ready_of_le
#print axioms Hilbert16.Separation.original_commonStart_lt_of_proxy_ready
#print axioms Hilbert16.Separation.proxy_commonStart_lt_backstep_of_eligible
#print axioms Hilbert16.Separation.proxy_ready_on_backstep_of_eligible
