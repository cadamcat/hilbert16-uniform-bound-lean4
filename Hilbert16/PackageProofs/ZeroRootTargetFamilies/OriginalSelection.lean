import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.OriginalAnchors
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedState
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootUniform
/-!
# A selected coupling on the original root family

Each original family member supplies an exact finite path state. Adjoining
these states retains the complete original continuations and stores the
original evaluations, so the selected coupled functions agree everywhere.
The common family bounds remain the bounds of those same evaluations.

Source: 03-separation.tex:91–112,1211–1287,1335–1374; 04-calculus.tex:34–42.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.RootTargets

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Equal tests on equal requests have identical path and join metadata. -/
theorem same_test_metadata {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (hR : R = R') (hT : HEq T U) :
    SamePacketPath T U ∧ T.workingAnchor = U.workingAnchor ∧
    U.geometry.epsilon = T.geometry.epsilon ∧
    T.geometry.commonStart = U.geometry.commonStart ∧
    (∀ sign j, (U.geometry.room sign j).good = (T.geometry.room sign j).good) ∧
    (∀ sign j z, z ∈ (T.geometry.room sign j).collar →
      (U.geometry.room sign j).start < z.re → z ∈ (U.geometry.room sign j).collar) := by
  subst hR
  have ht : T = U := eq_of_heq hT
  subst ht
  exact ⟨samePacketPath_refl _, rfl, rfl, rfl, fun _ _ => rfl,
    fun _ _ _ hz _ => hz⟩

/-- A supplied actual state with the same test and lift retains its history. -/
def retained_state_of_same_test (V : PacketPathSupply C D) (h : V.History)
    (state : PacketPathState C)
    (hR : (V.state h).request = state.request)
    (hT : HEq ((V.state h).family.test ()) (state.family.test ()))
    (hlift : (state.evaluation ()).lift = ((V.state h).evaluation ()).lift) :
    RetainedPacketState V h := by
  have hmeta := same_test_metadata hR hT
  exact {
    backstep := (V.state h).request.backstep
    backstep_increases := le_rfl
    state := state
    request := hR.symm.trans (packetRequest_withBackstep_self _ le_rfl)
    extension := hR ▸ laterRequestExtension_refl (V.state h).request
    same_path := hmeta.1
    anchor := hmeta.2.1.le
    lifts := hlift
    epsilon := hmeta.2.2.1
    start := hmeta.2.2.2.1.le
    good := hmeta.2.2.2.2.1
    collars := hmeta.2.2.2.2.2 }

namespace OriginalRootAnchors

variable {T : PacketTargets C (D.plan (rootRequest D)).working}

/-- The actual original family member, with its original evaluation and
all of the common family's differentiated source data. -/
def memberState (S : OriginalRootAnchors D T) (q : ℕ) : PacketPathState C where
  request := (D.plan (rootRequest D)).working
  family := S.tests.family.reindex (fun _ : Unit => q)
  evaluation := fun _ => S.tests.evaluation q
  bounds := S.bounds.onSubfamily (fun _ : Unit => q)

/-- The original production's exact test/lift identities retain this actual member. -/
def retainedMember (S : OriginalRootAnchors D T) (q : ℕ) :
    RetainedPacketState D.pathSupply (S.history q) :=
  retained_state_of_same_test D.pathSupply (S.history q) (S.memberState q)
    (S.history_spec q).1 (S.history_spec q).2.1 (S.history_spec q).2.2.1.symm

/-- The retained witness stores this exact original member state. -/
theorem retainedMember_state (S : OriginalRootAnchors D T) (q : ℕ) :
    (S.retainedMember q).state = S.memberState q := rfl

end OriginalRootAnchors

/-- A first-band prefix on one actual history of the fixed root request. -/
def originalRootPrefix (V : PacketPathSupply C D) (h : V.History)
    (hreq : (V.state h).request = (D.plan (rootRequest D)).working) :
    SelectedCoupledPrefix V C.firstBand 0 := by
  let st := V.state h
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ st.request.labels := by
    intro sign
    rw [hreq]
    exact emptyJoinRoot_working_label D sign
  have hzeroth : [] ∈ st.request.derivatives := by
    rw [hreq]
    exact emptyJoinRoot_working_zeroth D
  have hfirst : ∀ slot, [slot] ∈ st.request.derivatives := by
    rw [hreq]
    exact emptyJoinRoot_working_first D
  have hsideweight : leadingSideWeight F ≤ st.request.minimumSideWeight := by
    rw [hreq]
    exact emptyJoinRoot_working_sideWeight D
  have hjetorder : 2 ≤ st.request.jetOrder := by
    rw [hreq]
    exact emptyJoinRoot_working_jetOrder D
  let raised := unitFamilyRaisedUniform st.family st.evaluation st.bounds
    hlabel hzeroth hfirst hsideweight hjetorder
  exact {
    history := h
    coupled := rootCoupledFamily st.family st.evaluation C.firstBand_zero hlabel raised.1
    control := rootQuantitativeControl st.family st.evaluation C.firstBand_zero
      raised.1 raised.2
    no_later_joins := by
      intro j hj
      rw [hreq, emptyJoinRoot_working_joins D] at hj
      exact (Finset.notMem_empty j hj).elim }

variable {T : PacketTargets C (D.plan (rootRequest D)).working}

/-- A continuing supply containing every old history and each actual original
family member, with its selected first-band coupling. -/
structure OriginalRootSelection (S : OriginalRootAnchors D T) where
  supply : PacketPathSupply C D
  old : D.pathSupply.History → supply.History
  old_state : ∀ h, supply.state (old h) = D.pathSupply.state h
  member : ℕ → supply.History
  member_state : ∀ q, supply.state (member q) = S.memberState q
  selected : SelectedCoupledFamily supply S.coupled
  selected_history : ∀ q, (selected.selected q).history = member q

/-- Adjoin actual original members once, preserving all old continuations
and obtaining global coupled-function equality from the stored evaluations. -/
def originalRootSelection (S : OriginalRootAnchors D T) : OriginalRootSelection S :=
  Classical.choice <| by
    obtain ⟨W, old, added, hold, hadded⟩ :=
      RetainedStateClosure.adjoin_retained_states D.pathSupply
    let member := fun q => added (S.history q) (S.retainedMember q)
    have hstate : ∀ q, W.state (member q) = S.memberState q := by
      intro q
      exact (hadded (S.history q) (S.retainedMember q)).trans (S.retainedMember_state q)
    have hreq : ∀ q, (W.state (member q)).request = (D.plan (rootRequest D)).working :=
      fun q => congrArg (fun st : PacketPathState C => st.request) (hstate q)
    let selectedPrefix := fun q => originalRootPrefix W (member q) (hreq q)
    refine ⟨{
      supply := W
      old := old
      old_state := hold
      member := member
      member_state := hstate
      selected := {
        selected := selectedPrefix
        request := hreq
        tests := ?_
        values := ?_
        lifts := ?_ }
      selected_history := fun _ => rfl }⟩
    · intro q
      change HEq ((W.state (member q)).family.test ()) (S.tests.family.test q)
      rw [hstate q]
      rfl
    · intro q sign
      exact congrArg (fun st : PacketPathState C => rootValue (st.evaluation ())) (hstate q)
    · intro q
      change ((W.state (member q)).evaluation ()).lift = (S.tests.evaluation q).lift
      exact congrArg (fun st : PacketPathState C => (st.evaluation ()).lift) (hstate q)

end Hilbert16.PackageProofs.ZeroRootTargetFamilies
