import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootGeometry
import Hilbert16.RootTargets.RootPlan
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootRetarget
import Hilbert16.RootTargets.RootSelection
import Hilbert16.RootTargets.RootSupply
import Hilbert16.ZeroTargets.AnchorTests
import Hilbert16.ZeroTargets.TargetSubseq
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

theorem rootRetargetedTargets_point (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).point q = T.point q :=
  retargetPacketTargets_point T (retarget_room_subset T (rootRoom_smaller_subset D R)) q

theorem rootRetargetedTargets_lift (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).lift q = T.lift q :=
  retargetPacketTargets_lift T (retarget_room_subset T (rootRoom_smaller_subset D R)) q

theorem rootRetargetedTargets_actualValue (D : PacketData C)
    (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (q : ℕ) :
    (rootRetargetedTargets D R T).actualValue q = T.actualValue q :=
  retargetPacketTargets_actualValue T
    (retarget_room_subset T (rootRoom_smaller_subset D R)) q

/-- Anchor histories for a comapped, retargeted target sequence. -/
def rootComapSupply (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub) :
    RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)) :=
  rootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub))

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

/-- The transported history evaluation uses that same lift. -/
theorem rootComapSupply_history_lift (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)))
    (q : ℕ) :
    (rootHistoryEvaluation S.history S.request S.test_heq q).lift true C.firstBand =
      T.lift (sub (S.tests.subsequence q)) := by
  rw [rootHistoryEvaluation_lift S.history S.request S.test_heq q, S.lift_eq q]
  exact rootComapSupply_anchor_lift D R T hsub S q

/-- A strictly monotone index stays strictly monotone after the anchor subsequence. -/
theorem rootComapSupply_strictMono {sub₀ : ℕ → ℕ} (hsub₀ : StrictMono sub₀)
    {D : PacketData C} {R : PacketRequest m n k b}
    {T : PacketTargets C (rootRoomPlan D R).plan.working}
    {sub : ℕ → ℕ} {hsub : StrictMono sub}
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub))) :
    StrictMono (sub₀ ∘ S.tests.subsequence) :=
  hsub₀.comp S.tests.strictMono

/-- The original receding index stays strictly monotone on that subsequence. -/
theorem rootComapSupply_actual_indices (indices sub₀ : ℕ → ℕ)
    (hc₀ : StrictMono (indices ∘ sub₀))
    {D : PacketData C} {R : PacketRequest m n k b}
    {T : PacketTargets C (rootRoomPlan D R).plan.working}
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hc₀))) :
    StrictMono (indices ∘ (sub₀ ∘ S.tests.subsequence)) := by
  have hassoc : indices ∘ (sub₀ ∘ S.tests.subsequence) =
      (indices ∘ sub₀) ∘ S.tests.subsequence := rfl
  rw [hassoc]
  exact hc₀.comp S.tests.strictMono

/-- The selected first-band coupling of a comapped anchor supply. -/
def rootComapSelection (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)))
    (B : DifferentiatedPacketBounds S.tests.family
      (rootHistoryEvaluation S.history S.request S.test_heq))
    (U0 : ∀ q, FirstBandUniformData
      ((D.pathSupply.state (S.history q)).family)
      ((D.pathSupply.state (S.history q)).evaluation)
      ((D.pathSupply.state (S.history q)).bounds)) :
    SelectedCoupledFamily D.pathSupply
      (rootHistoryFamily S.history S.request S.test_heq
        (emptyJoinRoot_working_label D) B) :=
  rootAnchorSelection D (rootRetargetedTargets D R (targetsComap T hsub)) S B U0

/-- A real anchor of the comapped supply lies in the test's coupled domain. -/
theorem rootComapSupply_anchor_coupled (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working)
    {sub : ℕ → ℕ} (hsub : StrictMono sub)
    (S : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T hsub)))
    (q : ℕ) (sign : Bool) :
    (((S.tests.family.test q).workingAnchor : ℝ) : ℂ) ∈
      coupledDomain (S.tests.family.test q).geometry sign C.firstBand := by
  have hfb : (rootRetargetedTargets D R (targetsComap T hsub)).firstBand = C.firstBand :=
    comap_firstBand T hsub
  have hroom := S.tests.anchor_room q sign
  rw [hfb] at hroom
  exact real_mem_root_coupledDomain (S.tests.family.test q).geometry sign
    C.firstBand_zero hroom

/-- The receding index and one anchor supply for it. -/
structure RootAnchorChoice (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (indices : ℕ → ℕ) where
  sub₀ : ℕ → ℕ
  sub_strict : StrictMono sub₀
  comp_strict : StrictMono (indices ∘ sub₀)
  supply : RootAnchorSupply D (rootRetargetedTargets D R (targetsComap T comp_strict))

/-- Choose the receding index and the empty-join anchor supply. -/
def rootAnchorChoice (D : PacketData C) (R : PacketRequest m n k b)
    (T : PacketTargets C (rootRoomPlan D R).plan.working) (indices : ℕ → ℕ)
    (hind : Tendsto indices atTop atTop) : RootAnchorChoice D R T indices :=
  let hex := strictMono_pair_of_tendsto_atTop hind
  let sub₀ := hex.choose
  have hspec := hex.choose_spec
  have hcomp : StrictMono (indices ∘ sub₀) := hspec.2
  { sub₀ := sub₀
    sub_strict := hspec.1
    comp_strict := hcomp
    supply := rootComapSupply D R T hcomp }

#print axioms rootRoom_smaller_subset
#print axioms rootRetargetedTargets_point
#print axioms rootRetargetedTargets_lift
#print axioms rootRetargetedTargets_actualValue
#print axioms rootComapSupply
#print axioms rootComapSupply_anchor_input
#print axioms rootComapSupply_anchor_lift
#print axioms rootComapSupply_history_lift
#print axioms rootComapSupply_strictMono
#print axioms rootComapSupply_actual_indices
#print axioms rootComapSelection
#print axioms rootComapSupply_anchor_coupled
#print axioms rootAnchorChoice

end Hilbert16.RootTargets
