import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BarrierAdmission
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.Pending.ProxyBarrierRegular
/-!
# Regular proxy barrier on cuts where one far threshold is ready

`eventually_proxy_barrier_regular` with the eventual start replaced by readiness of one far threshold of
the family on the cut: the threshold is common, so on a family whose thresholds are ready from a fixed
backstep of the working anchors the regular cuts start there for every member at once.
Source: 03-separation.tex:43–53,321–433,825–848,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One far threshold of the family makes the proxy barrier regular on every cut where it is ready.
Source: 03-separation.tex:43–53,321–433,825–848. -/
theorem proxy_barrier_regular_of_ready (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G, ∀ i left,
      (∀ u, left ≤ u → far.threshold.Ready (A.test i).path u) →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, _, hpositive⟩ := exists_proxy_logarithm_positive_threshold G B
  refine ⟨far, ?_⟩
  intro i left hready
  apply diffContOnCl_proxy_barrier_cut_of_log_re_pos B i left
  intro z hz
  have hdomain_cl : z ∈ closure (B.domain i) :=
    closure_mono inter_subset_left hz
  have hlogcont : ContinuousOn (fun w => (B.logarithm i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn
      (B.logarithm_holomorphic i p (Or.inl le_rfl)).continuousOn
  have hge : 1 ≤ (B.logarithm i p z).re := by
    apply ContinuousWithinAt.closure_le hz continuousWithinAt_const
      ((hlogcont z hdomain_cl).mono (inter_subset_left.trans subset_closure))
    intro w hw
    rcases hw with ⟨hwdom, hwcut⟩
    exact hpositive i p w le_rfl hwdom (hready w.re hwcut.le)
  exact zero_lt_one.trans_le hge

end Hilbert16.Separation
