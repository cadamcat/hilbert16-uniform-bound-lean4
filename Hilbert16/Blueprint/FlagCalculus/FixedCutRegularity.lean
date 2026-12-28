import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.FixedCutEstimate
import Hilbert16.Separation.JoinEnvelope
/-! # Regular proxy barriers on actual forward cuts -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every actual proxy admits the regularity required of sufficiently far
left cuts, including their frontiers. This constructs the analytic cut
condition without assuming a selected cut or its regularity.
Source: 03-separation.tex:321–433,807–848. -/
theorem proxy_barrier_cut_regularity_nonvacuity (B : CoupledProxyFamily G) :
    ∀ i, ∃ start : ℝ, ∀ left : ℝ, start ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, _, hpositive⟩ :=
    Hilbert16.Separation.exists_proxy_logarithm_positive_threshold G B
  intro i
  obtain ⟨start, hstart⟩ := eventually_atTop.mp
    (Hilbert16.Separation.eventually_ready_coupledFarThreshold far i)
  refine ⟨start, ?_⟩
  intro left hleft
  apply Hilbert16.Separation.diffContOnCl_proxy_barrier_cut_of_mem_slitPlane
  intro z hz
  have hzB : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
  have hcont : ContinuousAt (fun w => (B.logarithm i p w).re) z :=
    Complex.continuous_re.continuousAt.comp
      (B.logarithm_holomorphic i p (Or.inl le_rfl) z hzB).continuousAt
  have hge : (1 : ℝ) ≤ (B.logarithm i p z).re :=
    ContinuousWithinAt.closure_le hz continuousWithinAt_const hcont.continuousWithinAt
      (fun w hw => hpositive i p w le_rfl hw.1
        (hstart w.re (hleft.trans hw.2.le)))
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (zero_lt_one.trans_le hge))

#print axioms proxy_barrier_cut_regularity_nonvacuity

end Hilbert16.Blueprint
