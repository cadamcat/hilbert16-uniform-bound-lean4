import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourceCutRadius
import Hilbert16.PacketCalculus.CanonicalRoom
/-! # Finite context-domain cuts for source requests

The listed domains of a request determine one finite cut radius. A fixed
ball guard for each domain records the room needed when that domain is new.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–109`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The actual finite item-domain lists read by a request.
Source: `04-calculus.tex:46–77,95–109`. -/
def frameContextSourceDomains (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : List (Set (ComplexSpace n)) :=
  R.transitions.flatMap C.transitionDomains ++
    R.labels.toList.flatMap C.labelDomains ++ R.domainUses.flatMap C.useDomains

/-- A ball fixed by one domain, before any request or family is chosen.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–50`. -/
def frameContextDomainGuard (b : Space n) (U : Set (ComplexSpace n)) :
    Set (ComplexSpace n) :=
  Metric.ball (fun j => (b j : ℂ)) (cutRadius b U)

/-- Retain the entire core and append the fixed ball guards of its item
lists. No guard is generated from a guard appended by this construction.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,95–109`. -/
def frameContextCutCore (C : PacketCore Tag F n b) : PacketCore Tag F n b :=
  { C with
    transitionDomains := fun t => C.transitionDomains t ++
      (C.transitionDomains t).map (frameContextDomainGuard b)
    labelDomains := fun x => C.labelDomains x ++
      (C.labelDomains x).map (frameContextDomainGuard b)
    useDomains := fun u => C.useDomains u ++
      (C.useDomains u).map (frameContextDomainGuard b)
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
          (List.mem_map.mpr ⟨V, C.transitionDomains_budget t B V hB hV, rfl⟩) }

/-- The least cut radius of the actual finite domain lists, capped at one.
Source: `04-calculus.tex:46–77,95–109`. -/
def frameContextSourceRadius (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : ℝ :=
  listCutRadius b (frameContextSourceDomains C R)

/-- Intersect the two input boxes with balls of the finite cut radius and
of twice that radius. Repeated domain keys cause no proportional shrinking.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
def frameContextSourceRoom (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : OrdinaryRoom n b :=
  ballCutRoom R.ordinary (frameContextSourceRadius C R)
    (listCutRadius_pos b (frameContextSourceDomains C R))

/-- A source request on the finite context-domain cut, with every item and
numerical control unchanged. Source: `04-calculus.tex:46–77,95–109`. -/
def frameContextSourceRequest (C : PacketCore Tag F n b)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  R.withRoom (frameContextSourceRoom C R)

/-- Fitting the ordinary room preserves the items paid at the held joins.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:46–77. -/
theorem frameContextSourceRequest_heldItems (C : PacketCore Tag F n b)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (frameContextSourceRequest C R) (frameContextSourceRequest C Q) :=
  ⟨kept.labels, kept.uses, kept.normalizations, kept.transitions, kept.earlierTransitions⟩

end Hilbert16.FramePolynomial
