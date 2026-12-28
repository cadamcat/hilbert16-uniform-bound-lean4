import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagCalculus.RetainedPacketStates
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AdjoinRetainedPacketStates
import Hilbert16.Blueprint.Pending.BackstepFamilyBounds
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketDesign.Bridge
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootJoint
import Hilbert16.RootTargets.RootPacket
import Hilbert16.RootTargets.RootRequest
import Hilbert16.RootTargets.RootSupply
import Hilbert16.RootTargets.RootUniform
namespace Hilbert16.Blueprint

private lemma laterRequestExtension_withBackstep {m n k : ℕ} {b : Space n}
    (R : PacketRequest m n k b) (backstep : ℝ) (hle : R.backstep ≤ backstep) :
    LaterRequestExtension R (R.withBackstep backstep hle) := by
  refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h,
    le_rfl, fun _ => le_rfl, fun _ h => h, Finset.Subset.rfl, le_rfl,
    le_rfl, hle, fun _ h => h, fun _ h => h, fun _ h => h⟩, fun _ _ => le_rfl,
    fun _ h => h, le_rfl, le_rfl, ?_, fun _ ht _ => ht⟩
  intro r h1 h2
  exact (h2 h1).elim

private lemma withBackstep_congr {m n k : ℕ} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (h : R1 = R2)
    (bs : ℝ) (h1 : R1.backstep ≤ bs) (h2 : R2.backstep ≤ bs) :
    R1.withBackstep bs h1 = R2.withBackstep bs h2 := by
  subst h
  rfl

private lemma geometry_commonStart_eq {m k : ℕ} {F : FlagSignature m k}
    {P1 P2 : FreePath F} (hp : P1 = P2)
    {G1 : AngularGeometry P1} {G2 : AngularGeometry P2} (hg : HEq G1 G2) :
    G1.commonStart = G2.commonStart := by
  subst hp
  cases hg
  rfl

private lemma controlledPacketTests_path_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2) (q : ℕ) :
    (A1.test q).path = (A2.test q).path := by
  subst hR
  cases hA
  rfl

private lemma controlledPacketTests_ordinary_value_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2) (q : ℕ) :
    (A1.test q).ordinary.value = (A2.test q).ordinary.value := by
  subst hR
  cases hA
  rfl

private lemma controlledPacketTests_workingAnchor_eq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2) (q : ℕ) :
    (A1.test q).workingAnchor = (A2.test q).workingAnchor := by
  subst hR
  cases hA
  rfl

private lemma controlledPacketTests_geometry_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2) (q : ℕ) :
    HEq (A1.test q).geometry (A2.test q).geometry := by
  subst hR
  cases hA
  rfl

private lemma packetTest_path_eq_of_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {T1 : PacketTest F n b R1} {T2 : PacketTest F n b R2}
    (hT : HEq T1 T2) :
    T1.path = T2.path := by
  subst hR
  cases hT
  rfl

private lemma packetTest_ordinary_value_eq_of_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {T1 : PacketTest F n b R1} {T2 : PacketTest F n b R2}
    (hT : HEq T1 T2) :
    T1.ordinary.value = T2.ordinary.value := by
  subst hR
  cases hT
  rfl

private lemma packetTest_workingAnchor_eq_of_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {T1 : PacketTest F n b R1} {T2 : PacketTest F n b R2}
    (hT : HEq T1 T2) :
    T1.workingAnchor = T2.workingAnchor := by
  subst hR
  cases hT
  rfl

private lemma packetTest_geometry_heq_of_heq {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {T1 : PacketTest F n b R1} {T2 : PacketTest F n b R2}
    (hT : HEq T1 T2) :
    HEq T1.geometry T2.geometry := by
  subst hR
  cases hT
  rfl

private lemma evaluation_lift_eq_of_heq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {R1 R2 : PacketRequest m n k b} (hR : R1 = R2)
    {A1 : ControlledPacketTests F b R1 ℕ} {A2 : ControlledPacketTests F b R2 ℕ}
    (hA : HEq A1 A2)
    {E1 : ∀ i, PacketEvaluation C (A1.test i)} {E2 : ∀ i, PacketEvaluation C (A2.test i)}
    (hE : HEq E1 E2) (q : ℕ) :
    (E1 q).lift = (E2 q).lift := by
  subst hR
  cases hA
  cases hE
  rfl

private lemma packetPathState_request_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request = s2.request := by
  subst h
  rfl

private lemma packetPathState_test_heq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    HEq (s1.family.test ()) (s2.family.test ()) := by
  subst h
  rfl

private lemma packetPathState_lift_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    (s1.evaluation ()).lift = (s2.evaluation ()).lift := by
  subst h
  rfl

private lemma packetPathState_raw_jet_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) (sign : Bool) (α : PacketLabel m) :
    ((s1.evaluation ()).raw sign α).jet [] = ((s2.evaluation ()).raw sign α).jet [] := by
  subst h
  rfl

private lemma packetPathState_raw_subset {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) (sign : Bool) (p : Fin m) :
    ((s1.family.test ()).geometry.room sign p).domain ⊆
      (s1.evaluation ()).domain sign (PacketLabel.root m) ↔
    ((s2.family.test ()).geometry.room sign p).domain ⊆
      (s2.evaluation ()).domain sign (PacketLabel.root m) := by
  subst h
  rfl

private lemma packetPathState_retainedJoins_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request.retainedJoins = s2.request.retainedJoins := by
  subst h
  rfl

private lemma packetPathState_labels_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request.labels = s2.request.labels := by
  subst h
  rfl

private lemma packetPathState_derivatives_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request.derivatives = s2.request.derivatives := by
  subst h
  rfl

private lemma packetPathState_minimumSideWeight_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request.minimumSideWeight = s2.request.minimumSideWeight := by
  subst h
  rfl

private lemma packetPathState_jetOrder_eq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b}
    {s1 s2 : PacketPathState C} (h : s1 = s2) :
    s1.request.jetOrder = s2.request.jetOrder := by
  subst h
  rfl

private noncomputable def retainedPacketStateOfMember
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    {T : PacketTargets C
      (D.plan (Hilbert16.RootTargets.rootRequest D)).working}
    {S : Hilbert16.RootTargets.RootAnchorSupply D T}
    (J : Hilbert16.RootTargets.RootJointFamily S)
    (request : J.Rq = (D.plan (Hilbert16.RootTargets.rootRequest D)).working)
    (family : HEq J.A S.tests.family) (evaluation : HEq J.E S.tests.evaluation)
    (En : Hilbert16.RootTargets.RootEnlargedFamily J)
    (q : ℕ) :
    RetainedPacketState D.pathSupply (S.history (Hilbert16.RootTargets.jointTailShift J q)) := by
  let tailq := Hilbert16.RootTargets.jointTailShift J q
  let h := S.history tailq
  let bs := Hilbert16.RootTargets.jointTargetBackstep J
  have hRq : (D.pathSupply.state h).request = J.Rq :=
    (S.request tailq).trans request.symm
  have hle : (D.pathSupply.state h).request.backstep ≤ bs := by
    have hle0 := Hilbert16.RootTargets.jointTargetBackstep_le J
    rwa [← hRq] at hle0
  let state : PacketPathState C :=
    { request := J.Rq.withBackstep bs (Hilbert16.RootTargets.jointTargetBackstep_le J)
      family := (Hilbert16.RootTargets.jointEnlargeFamily J).reindex (fun _ => q)
      evaluation := fun _ => Hilbert16.RootTargets.jointEnlargeEvals J q
      bounds := (Hilbert16.RootTargets.rootEnlargedRaised En).1.onSubfamily (fun _ => q) }
  have hreq : state.request = (D.pathSupply.state h).request.withBackstep bs hle :=
    withBackstep_congr hRq.symm bs (Hilbert16.RootTargets.jointTargetBackstep_le J) hle
  have hpath : (state.family.test ()).path = ((D.pathSupply.state h).family.test ()).path := by
    have h1 : (state.family.test ()).path = (J.A.test tailq).path :=
      (Hilbert16.RootTargets.jointEnlarge_spec J q).1
    have h2 : (J.A.test tailq).path = (S.tests.family.test tailq).path :=
      controlledPacketTests_path_eq request family tailq
    have h3 : ((D.pathSupply.state h).family.test ()).path = (S.tests.family.test tailq).path :=
      packetTest_path_eq_of_heq (S.request tailq) (S.test_heq tailq)
    exact h1.trans (h2.trans h3.symm)
  have hord : (state.family.test ()).ordinary.value =
      ((D.pathSupply.state h).family.test ()).ordinary.value := by
    have h1 : (state.family.test ()).ordinary.value = (J.A.test tailq).ordinary.value :=
      (Hilbert16.RootTargets.jointEnlarge_spec J q).2.2.2.1
    have h2 : (J.A.test tailq).ordinary.value = (S.tests.family.test tailq).ordinary.value :=
      controlledPacketTests_ordinary_value_eq request family tailq
    have h3 : ((D.pathSupply.state h).family.test ()).ordinary.value =
        (S.tests.family.test tailq).ordinary.value :=
      packetTest_ordinary_value_eq_of_heq (S.request tailq) (S.test_heq tailq)
    exact h1.trans (h2.trans h3.symm)
  have hgeom : HEq (state.family.test ()).geometry
      ((D.pathSupply.state h).family.test ()).geometry := by
    have h1 : HEq (state.family.test ()).geometry (J.A.test tailq).geometry :=
      (Hilbert16.RootTargets.jointEnlarge_spec J q).2.2.2.2.2
    have h2 : HEq (J.A.test tailq).geometry (S.tests.family.test tailq).geometry :=
      controlledPacketTests_geometry_heq request family tailq
    have h3 : HEq ((D.pathSupply.state h).family.test ()).geometry
        (S.tests.family.test tailq).geometry :=
      packetTest_geometry_heq_of_heq (S.request tailq) (S.test_heq tailq)
    exact h1.trans (h2.trans h3.symm)
  have hanchor : ((D.pathSupply.state h).family.test ()).workingAnchor ≤
      (state.family.test ()).workingAnchor := by
    have h1 : (state.family.test ()).workingAnchor = (J.A.test tailq).workingAnchor :=
      (Hilbert16.RootTargets.jointEnlarge_spec J q).2.1
    have h2 : (J.A.test tailq).workingAnchor = (S.tests.family.test tailq).workingAnchor :=
      controlledPacketTests_workingAnchor_eq request family tailq
    have h3 : ((D.pathSupply.state h).family.test ()).workingAnchor =
        (S.tests.family.test tailq).workingAnchor :=
      packetTest_workingAnchor_eq_of_heq (S.request tailq) (S.test_heq tailq)
    exact le_of_eq (h3.trans (h2.symm.trans h1.symm))
  have hlifts : (state.evaluation ()).lift =
      ((D.pathSupply.state h).evaluation ()).lift := by
    have h1 : (state.evaluation ()).lift = (J.E tailq).lift := rfl
    have h2 : (J.E tailq).lift = (S.tests.evaluation tailq).lift :=
      evaluation_lift_eq_of_heq request family evaluation tailq
    have h3 : ((D.pathSupply.state h).evaluation ()).lift =
        (S.tests.evaluation tailq).lift :=
      S.lift_eq tailq
    exact h1.trans (h2.trans h3.symm)
  refine {
    backstep := bs
    backstep_increases := hle
    state := state
    request := hreq
    extension := ?_
    same_path := ⟨congrArg FreePath.freeLog hpath.symm,
      congrArg FreePath.referenceLog hpath.symm,
      congrArg FreePath.referenceBackground hpath.symm,
      congrArg FreePath.uncappedAnchor hpath.symm,
      congrArg FreePath.anchor hpath.symm,
      hord.symm⟩
    anchor := hanchor
    lifts := hlifts
    epsilon := funext (geometry_epsilon_eq hpath hgeom)
    start := le_of_eq (geometry_commonStart_eq hpath hgeom).symm
    good := fun sign j => congrArg BandRoom.good (geometry_room_eq hpath hgeom sign j)
    collars := fun sign j z hz _ =>
      Eq.mpr (congrArg (fun B => z ∈ BandRoom.collar B) (geometry_room_eq hpath hgeom sign j)) hz
  }
  rw [hreq]
  exact laterRequestExtension_withBackstep (D.pathSupply.state h).request bs hle

/-- The original-family identities are exactly the additional outputs of
root_joint_family_of_uniform_anchor_production. For each enlarged member,
restrict (rootEnlargedRaised En).1 to Unit and store it over S.history at
the tail index using retained_packet_state_of_family_member: request only
increases backstep, while path/geometry/functions/anchor/lifts are exact.
Adjoin these states once. The transported new history evaluations equal
the EXPLICIT jointEnlargeEvals; rootHistorySelectionRaised then supplies
the selected first-band coupling (empty retained joins). No initial source
family is produced by this adapter and no input equality is inverted.
Source: 03-separation.tex:91–112,1211–1287,1335–1374. -/
noncomputable def root_selected_from_original_anchor_family
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {D : PacketData C}
    {T : PacketTargets C
      (D.plan (Hilbert16.RootTargets.rootRequest D)).working}
    {S : Hilbert16.RootTargets.RootAnchorSupply D T}
    (J : Hilbert16.RootTargets.RootJointFamily S)
    (request : J.Rq = (D.plan (Hilbert16.RootTargets.rootRequest D)).working)
    (family : HEq J.A S.tests.family) (evaluation : HEq J.E S.tests.evaluation)
    (index : J.idx = id) (En : Hilbert16.RootTargets.RootEnlargedFamily J) :
    Σ' (W : PacketPathSupply C D), SelectedCoupledFamily W
      (Hilbert16.RootTargets.rootCoupledFamily (Hilbert16.RootTargets.jointEnlargeFamily J)
        (Hilbert16.RootTargets.jointEnlargeEvals J) C.firstBand_zero En.hlabel
        (Hilbert16.RootTargets.rootEnlargedRaised En).1) := by
  let hex := adjoin_retained_packet_states D.pathSupply
  let W := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let old := Classical.choose hex1
  let hex2 := Classical.choose_spec hex1
  let added := Classical.choose hex2
  have hold := (Classical.choose_spec hex2).1
  have hadded := (Classical.choose_spec hex2).2
  let S_q := fun q => retainedPacketStateOfMember J request family evaluation En q
  let hist_new := fun q => added (S.history (Hilbert16.RootTargets.jointTailShift J q)) (S_q q)
  let selected : ℕ → SelectedCoupledPrefix W C.firstBand 0 := fun q => by
    have hW : W.state (hist_new q) = (S_q q).state := hadded _ _
    let st := W.state (hist_new q)
    have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ st.request.labels := by
      intro sign
      rw [packetPathState_labels_eq hW]
      exact En.hlabel sign
    have hzeroth : [] ∈ st.request.derivatives := by
      rw [packetPathState_derivatives_eq hW]
      exact En.hzeroth
    have hfirst : ∀ slot, [slot] ∈ st.request.derivatives := by
      intro slot
      rw [packetPathState_derivatives_eq hW]
      exact En.hfirst slot
    have hsideweight : Hilbert16.RootTargets.leadingSideWeight F ≤ st.request.minimumSideWeight := by
      rw [packetPathState_minimumSideWeight_eq hW]
      exact En.hsideweight
    have hjetorder : 2 ≤ st.request.jetOrder := by
      rw [packetPathState_jetOrder_eq hW]
      exact En.hjetorder
    obtain ⟨B', U'⟩ := Hilbert16.RootTargets.unitFamilyRaisedUniform
      st.family st.evaluation st.bounds
      hlabel hzeroth hfirst hsideweight hjetorder
    have no_later_joins : ∀ j ∈ st.request.retainedJoins, j < C.firstBand := by
      intro j hj
      rw [packetPathState_retainedJoins_eq hW] at hj
      have hjoins : J.Rq.retainedJoins = ∅ := by
        rw [request]
        exact Hilbert16.RootTargets.emptyJoinRoot_working_joins D
      exact (Finset.notMem_empty j (hjoins ▸ hj)).elim
    exact {
      history := hist_new q
      coupled := Hilbert16.RootTargets.rootCoupledFamily st.family st.evaluation
        C.firstBand_zero hlabel B'
      control := Hilbert16.RootTargets.rootQuantitativeControl st.family st.evaluation
        C.firstBand_zero B' U'
      no_later_joins := no_later_joins
    }
  refine ⟨W, {
    selected := selected
    request := fun q => by
      have hW := hadded (S.history (Hilbert16.RootTargets.jointTailShift J q)) (S_q q)
      exact packetPathState_request_eq hW
    tests := fun q => by
      have hW := hadded (S.history (Hilbert16.RootTargets.jointTailShift J q)) (S_q q)
      exact packetPathState_test_heq hW
    values := fun q sign => by
      have hW := hadded (S.history (Hilbert16.RootTargets.jointTailShift J q)) (S_q q)
      exact congrArg (fun st : PacketPathState C =>
        Hilbert16.RootTargets.rootValue (st.evaluation ())) hW
    lifts := fun q => by
      have hW := hadded (S.history (Hilbert16.RootTargets.jointTailShift J q)) (S_q q)
      exact packetPathState_lift_eq hW
  }⟩

end Hilbert16.Blueprint
