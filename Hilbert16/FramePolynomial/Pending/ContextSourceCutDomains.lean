import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.Pending.ContextSourceDomainsNeighborhood
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.PacketCalculus.CanonicalRoom
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- The closed larger cut is inside the closed ball of twice the list
radius. The list radius is at most the cut radius of each actual entry.
Apply closedBall_cutRadius_subset to that entry's neighbourhood proof.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- The closed larger source box lies in every actual listed domain. -/
theorem frameContextSourceRequest_domains (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) :
    ∀ U ∈ frameContextSourceDomains C R,
      closure (frameContextSourceRequest C R).ordinary.larger ⊆ U := by
  intro U hU
  have hclosure : closure (frameContextSourceRequest C R).ordinary.larger ⊆
      Metric.closedBall (fun j => (b j : ℂ)) (2 * frameContextSourceRadius C R) :=
    (closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall
  have hle_rad : frameContextSourceRadius C R ≤ cutRadius b U :=
    listCutRadius_le hU
  have hle_ball : 2 * frameContextSourceRadius C R ≤ 2 * cutRadius b U := by
    linarith
  have hball_sub : Metric.closedBall (fun j => (b j : ℂ)) (2 * frameContextSourceRadius C R) ⊆
      Metric.closedBall (fun j => (b j : ℂ)) (2 * cutRadius b U) :=
    Metric.closedBall_subset_closedBall hle_ball
  have hnhds : U ∈ 𝓝 (fun j => (b j : ℂ)) :=
    (frameContextSourceDomains_nhds C R U hU).2
  have hU_sub : Metric.closedBall (fun j => (b j : ℂ)) (2 * cutRadius b U) ⊆ U :=
    closedBall_cutRadius_subset hnhds
  exact hclosure.trans (hball_sub.trans hU_sub)

end Hilbert16.FramePolynomial
