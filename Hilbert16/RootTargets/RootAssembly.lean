import Hilbert16.RootTargets.RootFormula
import Hilbert16.RootTargets.RootSupply
import Hilbert16.ZeroTargets.AnchorTests
import Hilbert16.RootTargets.RootRetarget
import Hilbert16.RootTargets.RootPlan
/-
Retarget anchors from a shrunk ordinary room onto the empty-join root request.

The plan room's closure lies in the empty-join working room, so its smaller
room does too. Targets on the plan therefore retarget onto that working
request. Along a strictly monotone index, the anchor tests keep the original
points and lifts, and the transported histories form the selected coupling
once uniform bounds are supplied.
Source: 03-separation.tex:78–112,222–227,1211–1224.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.ZeroTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The plan's smaller room lies in the empty-join working room. -/
theorem rootRoom_smaller_subset (D : PacketData C) (R : PacketRequest m n k b) :
    (rootRoomPlan D R).plan.working.ordinary.smaller ⊆
      (D.plan (rootRequest D)).working.ordinary.smaller := by
  intro x hx
  exact (rootRoomPlan D R).inside
    ((rootRoomPlan D R).plan.working.ordinary.closure_inside (subset_closure hx))

/-- Targets on the shrunk plan, viewed on the empty-join working request. -/
def rootRetargetedTargets (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) :
    PacketTargets C (D.plan (rootRequest D)).working :=
  retargetPacketTargets T (retarget_room_subset T (rootRoom_smaller_subset D R))

/-- The anchor test reads the original point along the composed index. -/
theorem rootComapSupply_anchor_input (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)))
    (q : ℕ) :
    (S.tests.family.test q).input (S.tests.family.test q).workingAnchor =
      fun j => (T.point (sub (S.tests.subsequence q)) j : ℂ) :=
  S.tests.anchor_input q

/-- The anchor evaluation uses the original lift along the composed index. -/
theorem rootComapSupply_anchor_lift (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)))
    (q : ℕ) :
    (S.tests.evaluation q).lift true C.firstBand =
      T.lift (sub (S.tests.subsequence q)) := by
  have hfb : (rootRetargetedTargets D R (targetsComap T hsub)).firstBand = C.firstBand :=
    comap_firstBand T hsub
  have h1 := S.tests.anchor_lift q true
  rw [hfb] at h1
  exact h1

end Hilbert16.RootTargets
