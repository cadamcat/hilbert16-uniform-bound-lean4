import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.IndependentDerivatives.Pending.BaseItemBudget
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
/-! # Fixed guards for complete item-domain lists

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Append guards of the complete original base lists, preserving the
original core and extra assignment. Source: 04-calculus.tex:46–77,95–109. -/
def frameContextBaseGuardCore (C : PacketCore Tag F n b) (X : ItemDomainLists m n b) : PacketCore Tag F n b :=
  { C with
    transitionDomains := fun t => C.transitionDomains t ++
      (X.baseTransition C t).map (frameContextDomainGuard b)
    labelDomains := fun x => C.labelDomains x ++
      (X.baseLabel C x).map (frameContextDomainGuard b)
    useDomains := fun u => C.useDomains u ++
      (X.baseUse C u).map (frameContextDomainGuard b)
    transitionDomains_nhds := by
      intro t U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.transitionDomains_nhds t U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (cutRadius_pos b V))
    labelDomains_nhds := by
      intro x U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.labelDomains_nhds x U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (cutRadius_pos b V))
    useDomains_nhds := by
      intro u U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.useDomains_nhds u U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (cutRadius_pos b V))
    transitionDomains_open := by
      intro t U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.transitionDomains_open t U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball
    labelDomains_open := by
      intro x U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.labelDomains_open x U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball
    useDomains_open := by
      intro u U hU
      rcases List.mem_append.mp hU with hU | hU
      · exact C.useDomains_open u U hU
      · obtain ⟨V, _, rfl⟩ := List.mem_map.mp hU
        exact Metric.isOpen_ball
    transitionDomains_budget := by
      intro t B U hB hU
      rcases List.mem_append.mp hU with hU | hU
      · exact List.mem_append_left _ (C.transitionDomains_budget t B U hB hU)
      · obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hU
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨V, ItemDomainLists.baseTransition_budget C X t B V hB hV, rfl⟩) }

end Hilbert16.FramePolynomial
