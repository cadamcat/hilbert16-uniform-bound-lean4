import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BoundedOrdinaryRooms
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootRequest
/-
A finite plan whose ordinary room lies inside the empty-join root room.

The initial source plan already shrinks the ordinary room and retains the
join list. One further bounded refinement puts that room inside the working
room of the empty-join root request, so later anchors can be retargeted there.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The ordinary room of this plan sits inside the empty-join working room. -/
structure RootRoomPlan (D : PacketData C) (R : PacketRequest m n k b) where
  plan : PlannedPacketRequest C R
  inside : plan.working.ordinary.larger ⊆
    (D.plan (rootRequest D)).working.ordinary.smaller
  joins : plan.working.retainedJoins = R.retainedJoins

/-- Shrink the initial source room into the empty-join working room. -/
def rootRoomPlan (D : PacketData C) (R : PacketRequest m n k b) :
    RootRoomPlan D R :=
  let P := buildInitialSourcePlan C R
  let U0 := (D.plan (rootRequest D)).working.ordinary
  have hU0 : IsOpen U0.smaller := U0.smaller_open
  have hb : (fun j => (b j : ℂ)) ∈ U0.smaller := U0.contains_germ
  let room := P.working.ordinary.bounded_refinement_within U0.smaller hU0 hb
  let Q := room.choose
  have hQ : Q.larger ⊆ P.working.ordinary.smaller := room.choose_spec.1
  have hU : Q.larger ⊆ U0.smaller := room.choose_spec.2.1
  let W : PacketRequest m n k b := { P.working with ordinary := Q }
  { plan := {
      working := W
      refines := by
        rcases P.refines with ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm,
          hjet, htaylor, hback, hsmall, _, hreq⟩
        refine ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet, htaylor,
          hback, ?_, ?_, hreq⟩
        · intro x hx
          exact hsmall (hQ (Q.closure_inside (subset_closure hx)))
        · intro x hx
          exact R.ordinary.closure_inside (subset_closure (hsmall (hQ hx)))
      comparisons := P.comparisons
      comparisons_clockFree := P.comparisons_clockFree
      buffer_requests := P.buffer_requests
      safe_interval := P.safe_interval
      collar_window := P.collar_window
      truncation := P.truncation
      truncation_terms := P.truncation_terms
      child_use := P.child_use
      backgroundTruncation := P.backgroundTruncation
      backgroundTruncation_terms := P.backgroundTruncation_terms
      background_child_use := P.background_child_use }
    inside := hU
    joins := buildInitialSourcePlan_joins C R }

#print axioms rootRoomPlan

end Hilbert16.RootTargets
