import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanItems
/-! # Enumerated uses of the finite initial plan -/

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The finite source plan includes the matching background fringe cut. -/
theorem initialPlan_backgroundUse (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (matchesAt : t.Matches sign j 0)
    (a : ℝ) (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
    ({sign := sign, label := PacketLabel.child j 0 a,
      backgroundNode := some l, owner := j, region := .fringe} : PacketDomainUse m) ∈
      (buildInitialSourcePlan C R).working.domainUses :=
  (buildInitialSourcePlan C R).background_child_use l sign j t ht matchesAt a ha

/-- A child of a selected source cut is read on its parent's fringe.
Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158. -/
theorem initialPlan_childRequested (C : PacketCore Tag F n b) (R : PacketRequest m n k b)
    (t : TransitionRequest m) (asked : t ∈ R.transitions)
    (a : ℝ) (cut : a ∈ (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms) :
    (buildInitialSourcePlan C R).working.RequestedMainLabel t.sign
      (PacketLabel.child t.band t.prefixValues a) :=
  Or.inr ⟨⟨t.sign, PacketLabel.child t.band t.prefixValues a, none, t.band, .fringe⟩,
    (buildInitialSourcePlan C R).child_use t asked a cut, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩

end Hilbert16.OneRateLayers
