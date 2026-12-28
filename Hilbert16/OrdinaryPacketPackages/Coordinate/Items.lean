import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceCuts
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceListsBudget
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceListsNhds
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateSourceListsOpen
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanTwoCallUses
/-!
# Item lists of the ordinary coordinate leaf

The coordinate leaf evaluates the base core on the preparation of its requests: the request with
the two transition uses of the coordinate tree at every transition (the parent use and the
zero-child fringe use), on the ordinary room cut to a ball about the germ. Before that, its source
plan adds the fixed zero uses, the background child uses of every transition, the band uses of the
requested labels, and the zero and parent labels, on a room cut to a ball whose
radius is fixed by the keys of the request (Pending/CoordinateSourceCuts.lean). Its own
coefficients are entire, so the ordinary room of a later finite request has to be placed inside
the base domains that the preparation and the source plan use (03-separation.tex:91–98). The
coordinate core lists them item by item: for a label pair its base domains on the base core, with
the key domains and the key ball of its band use; for a
domain use its base domains, the key domains of the use (with those of its own-band use and label
pair) and its key ball; and for a transition its base domains (the coefficient domains of the
terminal children in its window on the base core), the key domains and depth-three key balls of
the uses its source plan generates, and the base domains of its two transition uses and of their
labels.
Source: 03-separation.tex:91–98,1146–1162; 04-calculus.tex:46–77,90–158,210–285.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The source-cut lists of the coordinate core on the base core `C`: for a transition, the key
domains and depth-three key balls of the uses that its source plan generates; for a use, its key
domains and key ball at its own depth; for a label pair, the cut of its band use when it lies
below the last band.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
def coordinateSourceLists (C : PacketCore Tag F n b) : ItemDomainLists m n b where
  transition := coordinateSourceTransitionList C
  label := coordinateSourceLabelList C
  use := coordinateSourceUseList C
  transition_nhds := (coordinateSourceLists_nhds C).2.1
  label_nhds := fun _ _ h => by
    obtain ⟨y, _, used⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp used with key | ball
    · exact (coordinateSourceLists_nhds C).1 y _ key
    · obtain rfl := List.mem_singleton.mp ball
      exact Metric.ball_mem_nhds _ (keyRadius_pos C _ y)
  use_nhds := (coordinateSourceLists_nhds C).2.2
  transition_budget := coordinateSourceTransitionList_budget C
  transition_open := (coordinateSourceLists_open C).2.1
  label_open := fun _ _ h => by
    obtain ⟨y, _, used⟩ := List.mem_flatMap.mp h
    rcases List.mem_append.mp used with key | ball
    · exact (coordinateSourceLists_open C).1 y _ key
    · obtain rfl := List.mem_singleton.mp ball
      exact Metric.isOpen_ball
  use_open := (coordinateSourceLists_open C).2.2

/-- The list of a label pair of the coordinate core: its base domains on the base core `C`, and
the key domains and key ball of its band use.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–77. -/
def coordinateLabelLists (C : PacketCore Tag F n b) (x : Bool × PacketLabel m) :
    List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseLabel C (coordinateSourceLists C) x

/-- The list of a domain use of the coordinate core: its base domains on the base core `C`, its
key domains and its key ball.
Source: 03-separation.tex:91–98,106–112; 04-calculus.tex:46–77. -/
def coordinateUseLists (C : PacketCore Tag F n b) (u : PacketDomainUse m) :
    List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseUse C (coordinateSourceLists C) u

/-- The list of a transition of the coordinate core: its base domains on the base core `C` (the
window of the base tree and of the background trees, and the base core's own list), the key
domains and key balls of the uses that its source plan generates, and the base domains of its two
transition uses and of their label pairs.
Source: 03-separation.tex:91–98,106–112,1146–1162; 04-calculus.tex:46–77,101–158. -/
def coordinateTransitionLists (C : PacketCore Tag F n b) (t : TransitionRequest m) :
    List (Set (ComplexSpace n)) :=
  ItemDomainLists.baseTransition C (coordinateSourceLists C) t ++
    (coordinateTransitionPair t).flatMap fun u =>
      ItemDomainLists.baseUse C ItemDomainLists.empty u ++
        ItemDomainLists.baseLabel C ItemDomainLists.empty (u.sign, u.label)

end Hilbert16.OrdinaryPacketPackages
