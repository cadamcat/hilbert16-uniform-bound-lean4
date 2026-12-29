import Hilbert16.Blueprint.CoupledPackets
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

end Hilbert16.Separation
