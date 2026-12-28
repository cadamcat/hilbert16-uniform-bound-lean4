import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CarriedOnInputs
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Tools.JointLawActualOrdinaryTaylor
/-! # Families on the paths of carried families

A family on the same free paths and ordinary values, with later rays and with side powers which are at most the
former ones, is carried by the same chart: past the start of the rooms the ordinary value on the real axis is the real
reference. So the families on the selected histories of packet data are carried.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:78–112`; `04-calculus.tex:46–77,223–241,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {W W' : PacketRequest m n k b} {ι ι' : Type}

/-- Past the start of the rooms the real reference is the ordinary value on the real axis. -/
theorem ControlledPacketTests.reference_eq_value (A : ControlledPacketTests F b W ι) (i : ι) {t : ℝ}
    (past : (A.test i).workingAnchor - W.backstep < t) :
    (A.test i).ordinary.value t = fun j => ((A.test i).ordinary.real_reference t j : ℂ) := by
  refine (A.test i).ordinary.real_agreement t (A.ordinary_forward_strip i t ?_ past.le ?_)
  · rw [(A.test i).geometry_backstep]
    exact past
  · simpa using (A.test i).ordinary.halfWidth_positive

/-- Two families on one path and one ordinary value have the same real reference past both starts. -/
theorem SamePacketPath.reference_eq {A : ControlledPacketTests F b W ι} {B : ControlledPacketTests F b W' ι'} {i : ι}
    {j : ι'} (same : SamePacketPath (A.test i) (B.test j)) {t : ℝ} (past : (A.test i).workingAnchor - W.backstep < t)
    (past' : (B.test j).workingAnchor - W'.backstep < t) :
    (B.test j).ordinary.real_reference t = (A.test i).ordinary.real_reference t := by
  funext l
  have first := congrFun (A.reference_eq_value i past) l
  have second := congrFun (B.reference_eq_value j past') l
  rw [← same.2.2.2.2.2] at second
  exact Complex.ofReal_injective (second.symm.trans first)

variable {room : Set (Space (n + k))} {background : Space (n + k) → Space m} {sidePower : ℝ}

/-- A family whose tests lie on the paths of a carried family, with later rays and side powers which are at most the
given one, is carried. Source: `02-flags.tex:305–336,659–697`; `03-separation.tex:91–112`;
`04-calculus.tex:46–77,663–694`. -/
theorem CarriedFamily.on_paths {A : ControlledPacketTests F b W ι} {B : ControlledPacketTests F b W' ι'}
    (h : CarriedFamily room background sidePower A) (origin : ι' → ι)
    (same : ∀ i, SamePacketPath (A.test (origin i)) (B.test i))
    (later : ∀ i, (A.test (origin i)).geometry.commonStart ≤ (B.test i).geometry.commonStart)
    (side : ∀ i, (B.test i).geometry.sidePower ≤ sidePower)
    (taylor : Nonempty (OrdinaryTaylorControl B W'.taylorOrder)) : CarriedFamily room background sidePower B where
  tuned i := by
    have start := later i
    rw [(A.test (origin i)).geometry_backstep, (B.test i).geometry_backstep] at start
    exact ((h.tuned (origin i)).mono start).of_sameRaised (same i).1.symm (same i).2.2.2.2.1.symm
      (same i).2.2.2.1.symm (same i).2.1.symm (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (h.tuned (origin i)).tuned.follows l)
      ((A.test (origin i)).path_backstep.trans start)
  side_power := side
  references i t past := by
    have start := later i
    rw [(A.test (origin i)).geometry_backstep, (B.test i).geometry_backstep] at start
    have before := start.trans_lt past
    have old := h.references (origin i) t before
    rw [(same i).reference_eq before past, ← (same i).1, ← (same i).2.2.1]
    exact old
  taylor := taylor

/-- The answered family of a carried family is carried: it has the same inputs and side powers.
Source: `02-flags.tex:659–697`; `03-separation.tex:91–112`; `04-calculus.tex:46–77,663–694`. -/
theorem CarriedFamily.on_response {Tag : Type} {K : PacketCore Tag F n b} {A : ControlledPacketTests F b W ι}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} (h : CarriedFamily room background sidePower A)
    (O : FlagPacketResponse A seed) (later : ∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor)
    (taylor : Nonempty (OrdinaryTaylorControl O.family W.taylorOrder)) :
    CarriedFamily room background sidePower O.family :=
  h.on_paths id O.same_inputs (fun i => ((A.test i).geometry_backstep.trans_le
    (sub_le_sub_right (later i) _)).trans_eq (O.family.test i).geometry_backstep.symm) (fun i => (O.side_power i).trans_le (h.side_power i)) taylor

/-- The condition reads the tests alone. -/
theorem CarriedFamily.of_tests {A B : ControlledPacketTests F b W ι} (h : CarriedFamily room background sidePower A)
    (same : A.test = B.test) : CarriedFamily room background sidePower B where
  tuned i := congrFun same i ▸ h.tuned i
  side_power i := congrFun same i ▸ h.side_power i
  references i := congrFun same i ▸ h.references i
  taylor := by
    have taylor := h.taylor
    unfold OrdinaryTaylorControl at taylor ⊢
    rwa [same] at taylor

end Hilbert16.Blueprint

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {data : PacketData C} {V : PacketPathSupply C data} {W : PacketRequest m n k b} {ι : Type}

/-- A family on the paths of carried histories is carried by the chart of the data.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:78–112`; `04-calculus.tex:46–57,223–241,663–694`. -/
theorem CarriedHistories.carries (h : CarriedHistories data V) {A : ControlledPacketTests F b W ι}
    (history : ι → V.History) (same : ∀ i, SamePacketPath ((V.state (history i)).family.test ()) (A.test i))
    (later : ∀ i, ((V.state (history i)).family.test ()).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (side : ∀ i, (A.test i).geometry.sidePower ≤ ((V.state (history i)).family.test ()).geometry.sidePower)
    (taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)) : data.carrier.Carries A where
  tuned i := by
    have start := later i
    rw [((V.state (history i)).family.test ()).geometry_backstep, (A.test i).geometry_backstep] at start
    exact ((h (history i)).1.mono start).of_sameRaised (same i).1.symm (same i).2.2.2.2.1.symm
      (same i).2.2.2.1.symm (same i).2.1.symm (fun l => Hilbert16.CleanRoom.FreePath.monotoneOn_freeReferenceLog _ (h (history i)).1.tuned.follows l)
      (((V.state (history i)).family.test ()).path_backstep.trans start)
  side_power i := (side i).trans (h (history i)).2.1
  references i t past := by
    have start := later i
    rw [((V.state (history i)).family.test ()).geometry_backstep, (A.test i).geometry_backstep] at start
    have before := start.trans_lt past
    have old := (h (history i)).2.2 t before
    rw [(same i).reference_eq before past, ← (same i).1, ← (same i).2.2.1]
    exact old
  taylor := taylor

private theorem state_read {W₀ : PacketRequest m n k b} {H : PacketPathState C} {T : PacketTest F n b W₀}
    (request : H.request = W₀) (test : HEq (H.family.test ()) T)
    (motive : ∀ R : PacketRequest m n k b, PacketTest F n b R → Prop) (holds : motive W₀ T) :
    motive H.request (H.family.test ()) := by
  obtain ⟨R, family, _, _⟩ := H
  change R = W₀ at request
  subst request
  rw [eq_of_heq test]
  exact holds

/-- A family on the paths of a family whose tests are stored in carried histories is carried.
Source: `02-flags.tex:305–336,597–617,659–697`; `03-separation.tex:78–112,1211–1287`;
`04-calculus.tex:46–57,223–241,663–694`. -/
theorem CarriedHistories.carries_family (h : CarriedHistories data V) {W₀ : PacketRequest m n k b} {κ : Type}
    {S : ControlledPacketTests F b W₀ κ} {A : ControlledPacketTests F b W ι} (history : κ → V.History)
    (request : ∀ q, (V.state (history q)).request = W₀)
    (tests : ∀ q, HEq ((V.state (history q)).family.test ()) (S.test q)) (origin : ι → κ)
    (same : ∀ i, SamePacketPath (S.test (origin i)) (A.test i))
    (later : ∀ i, (S.test (origin i)).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (side : ∀ i, (A.test i).geometry.sidePower ≤ (S.test (origin i)).geometry.sidePower)
    (taylor : Nonempty (OrdinaryTaylorControl A W.taylorOrder)) : data.carrier.Carries A :=
  h.carries (fun i => history (origin i))
    (fun i => state_read (request _) (tests _) (fun _ T => SamePacketPath T (A.test i)) (same i))
    (fun i => state_read (request _) (tests _)
      (fun _ T => T.geometry.commonStart ≤ (A.test i).geometry.commonStart) (later i))
    (fun i => state_read (request _) (tests _)
      (fun _ T => (A.test i).geometry.sidePower ≤ T.geometry.sidePower) (side i)) taylor

#print axioms Hilbert16.Blueprint.CarriedFamily.on_paths
#print axioms CarriedHistories.carries_family

end Hilbert16.CleanRoom.JointGrowth
