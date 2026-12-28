import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
import Hilbert16.CleanRoom.Calculus.SelectedKeeps
import Hilbert16.CleanRoom.Calculus.TerminalTrackedEarlier
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.Pending.UniformChildStep
import Hilbert16.Separation.Pending.UniformChildUpgrade
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-! # Uniform child upgrades which keep the family's rooms and lifts

A clean-room variant of `UniformChildUpgrade` with two more fields: the contour state of every upgrade has the lift of
the member, and the selected room of the band lies in the room of the family's member. The first holds by construction:
the contour state is the next family's member, which keeps the lifts along the child step. The second holds once the
next family's rooms of the band lie in the family's (nested successors). Then the selected geometry has the band
logarithms of the family's member on its room.
Source: `03-separation.tex:91–112,1065–1116,1240–1256,1336–1427`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- Tests equal up to their requests have the same rooms. -/
theorem room_eq_of_heq {R R' : PacketRequest m n k b} {T : PacketTest F n b R} {T' : PacketTest F n b R'}
    (hR : R = R') (h : HEq T T') (sign : Bool) (j : Fin m) : T.geometry.room sign j = T'.geometry.room sign j := by
  subst hR
  rw [eq_of_heq h]

/-- **A uniform child upgrade which keeps the family's rooms and lifts** (named clean-room variant): the contour state of
every upgrade has the lift of the member, and the selected room of the band lies in the room of the family's member. -/
structure KeptChildUpgrade {D : PacketData C} {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell) (c : ℝ)
    extends UniformChildUpgrade P c where
  contour_lift : ∀ q, ((D.pathSupply.state (upgrade q).contourHistory).evaluation ()).lift =
    ((P.member q).evaluation ()).lift
  rooms : ∀ q sign, ((upgrade q).selected.geometry.room sign p).domain ⊆
    ((P.source.family.test q).geometry.room sign p).domain

/-- **The kept upgrade from a child step with nested rooms.** An upgrade of a zero child on the next prefix family of a
child step keeps the lifts, and keeps the rooms once the next family's rooms of the band lie in the family's. -/
theorem exists_keptChildUpgrade_of_step (D : PacketData C) {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (c : ℝ) (hp : p.val + 1 < m) (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (P' : UniformPrefixFamily D ⟨p.val + 1, hp⟩ (Function.update ell p c))
    (I : ∀ q, ChildIsolation (P.member q) c (below.upgrades q) hp) (hnext : ∀ q, (I q).next = P'.member q)
    (lifts : ∀ q, (P'.source.evaluation q).lift = (P.source.evaluation q).lift)
    (nested : ∀ q sign, ((P'.source.family.test q).geometry.room sign p).domain ⊆
      ((P.source.family.test q).geometry.room sign p).domain) :
    Nonempty (KeptChildUpgrade P c) := by
  obtain ⟨U, hdonor⟩ := exists_uniform_child_upgrade_of_step D P c hp below zero P' I hnext
  refine ⟨⟨U, fun q => ?_, fun q sign w hw => ?_⟩⟩
  · rw [(hdonor q).1, P'.source.lifts q, lifts q]
    exact (UniformPrefixFamily.member_lift P q).symm
  · have h1 := (U.upgrade q).selected.domains sign p hw
    rw [(hdonor q).1, room_eq_of_heq (P'.source.request q) (P'.source.tests q) sign p] at h1
    exact nested q sign h1

/-- **Kept upgrades from nested successors.** A zero child is upgraded with kept rooms and lifts along a uniform prefix
family whose room fits the child requests, once every successor of the family at a child request can be chosen with
its rooms of the band inside the family's. -/
theorem exists_keptChildUpgrade (D : PacketData C) {p : Fin m} {ell : Space m} (P : UniformPrefixFamily D p ell)
    (c : ℝ) (hp : p.val + 1 < m) (below : UniformEarlierUpgrades P c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (hfits : ∀ ε (hε : 0 < ε), OrdinaryRoomFits C P.request (childRequestAt C P.request p ell c ε hε))
    (successors : ∀ R', LaterRequestExtension P.request R' → R'.ordinary = P.request.ordinary →
      OrdinaryRoomFits C P.request R' →
      ∃ R'', R'.Refines R'' ∧ LaterRequestExtension P.request R'' ∧
        R''.retainedJoins = R'.retainedJoins ∧ R'.collarWindowConstant ≤ R''.collarWindowConstant ∧
        ∃ minShift : ℝ, 0 ≤ minShift ∧ R''.backstep ≤ P.request.backstep + minShift ∧
          ∀ ρ : ℝ, minShift ≤ ρ →
            ∃ S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R'',
              S'.Exact ∧ S'.StartFloor ∧ P.source.Successor ρ S' ∧
              ExpressionsKept P.source.family S'.family ∧
              (∃ e ∈ S'.family.threshold.comparisons, e.1 = RateExpression.sinceAnchor) ∧
              UniformHorizontalPhase S'.family ∧ D.uniform_forward_anchors.certified R'' S' ∧
              ∀ q sign, ((S'.family.test q).geometry.room sign p).domain ⊆
                ((P.source.family.test q).geometry.room sign p).domain) :
    Nonempty (KeptChildUpgrade P c) := by
  obtain ⟨P', I, hnext, -, -, hkeeps, _, _, hspec⟩ := exists_uniform_child_step_keeping D P c hp below hfits
    (fun _ S' => ∀ q sign, ((S'.family.test q).geometry.room sign p).domain ⊆
      ((P.source.family.test q).geometry.room sign p).domain)
    (by
      intro _ _ demand later _ fits
      exact successors demand later rfl fits)
  exact exists_keptChildUpgrade_of_step D P c hp below zero P' I hnext (fun q => (hspec q).2.2) hkeeps

/-- The contour state of an upgrade has the input of the family's member. -/
theorem UniformChildUpgrade.contour_input_source {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {c : ℝ} (U : UniformChildUpgrade P c) (q : ℕ) :
    ((D.pathSupply.state (U.upgrade q).contourHistory).family.test ()).input = (P.source.family.test q).input := by
  rw [← UniformPrefixFamily.member_input P q]
  obtain ⟨hfree, -, -, -, -, hord⟩ := (U.upgrade q).contour_path
  funext w
  simp only [PacketTest.input, hfree, hord]

/-- **A kept upgrade keeps the family's logarithms**: the selected geometry has the band logarithms of the family's
member on its room of the band. -/
theorem KeptChildUpgrade.keeps_logs {D : PacketData C} {p : Fin m} {ell : Space m} {P : UniformPrefixFamily D p ell}
    {c : ℝ} (K : KeptChildUpgrade P c) (q : ℕ) (sign : Bool) :
    ∀ l, ∀ w ∈ ((K.upgrade q).selected.geometry.room sign p).domain,
      ((K.upgrade q).selected.geometry.determination sign p).logarithm l w =
        ((P.source.family.test q).geometry.determination sign p).logarithm l w := by
  intro l w hw
  rw [(K.upgrade q).selected.logarithms sign p]
  have hwC : w ∈ (((D.pathSupply.state (K.upgrade q).contourHistory).family.test ()).geometry.room sign p).domain :=
    (K.upgrade q).selected.domains sign p hw
  have hin : ((D.pathSupply.state (K.upgrade q).contourHistory).family.test ()).input w =
      (P.source.family.test q).input w := by
    rw [UniformChildUpgrade.contour_input_source K.toUniformChildUpgrade q]
  have hl : ((D.pathSupply.state (K.upgrade q).contourHistory).evaluation ()).lift = (P.source.evaluation q).lift := by
    rw [K.contour_lift q, UniformPrefixFamily.member_lift]
  exact logarithm_eq_of_same_input_lift (P.source.evaluation q)
    ((D.pathSupply.state (K.upgrade q).contourHistory).evaluation ()) (K.rooms q sign hw) hwC hin hl l

/-- **The nesting read of the leaf from a kept upgrade along the chain.** For a kept upgrade at a node of the zero-leaf
chain whose band rooms lie in the certified test's, the selected room of the band lies in the certified test's room and
the contour state has the member's lift: the first part of `NestedChainReads`. -/
theorem KeptChildUpgrade.nested_reads {D : PacketData C} {R₀ : PacketRequest m n k b} {S : ControlledHistoryFamily D R₀}
    (chain : UniformFirstLeafChain D 0 S) (p : Fin m) {c : ℝ} (K : KeptChildUpgrade (chain.node p) c) (sign : Bool)
    (node_rooms : ∀ q, (((chain.node p).source.family.test q).geometry.room sign p).domain ⊆
      ((S.family.test q).geometry.room sign p).domain) :
    ∀ q, ((K.upgrade q).selected.geometry.room sign p).domain ⊆ ((S.family.test q).geometry.room sign p).domain ∧
      ((D.pathSupply.state (K.upgrade q).contourHistory).evaluation ()).lift =
        (((chain.node p).member q).evaluation ()).lift :=
  fun q => ⟨(K.rooms q sign).trans (node_rooms q), K.contour_lift q⟩

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.room_eq_of_heq
#print axioms Hilbert16.CleanRoom.Cleanup.KeptChildUpgrade
#print axioms Hilbert16.CleanRoom.Cleanup.exists_keptChildUpgrade_of_step
#print axioms Hilbert16.CleanRoom.Cleanup.exists_keptChildUpgrade
#print axioms Hilbert16.CleanRoom.Cleanup.UniformChildUpgrade.contour_input_source
#print axioms Hilbert16.CleanRoom.Cleanup.KeptChildUpgrade.keeps_logs
#print axioms Hilbert16.CleanRoom.Cleanup.KeptChildUpgrade.nested_reads
