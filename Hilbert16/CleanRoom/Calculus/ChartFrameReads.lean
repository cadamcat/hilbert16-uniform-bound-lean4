import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ChartFrameServed
import Hilbert16.CleanRoom.Calculus.ColumnJets
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.GraphOldFrameTrials
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationAdmission
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.RetestCommonFrameSeeds
import Hilbert16.CleanRoom.Tools.RetestFamilyAdmission
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # The retained packets read on the trials which a chart serves

Once a chart serves its frame, the joint law of a retained list evaluates every raw of the list on
the trials at the far points of every controlled family with explicit paths. The request of the list is
fixed first. The trials at all points beyond one threshold form one served family, and the points
beyond a second threshold are targets of the joint response. All trials on one free path are read at
one lift.
Source: `04-calculus.tex:46–77,223–241,663–705,839–869,927–939`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The evaluation of the chart on a family evaluates the frame of every retained packet. -/
def FrameServing.listSeed {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
    {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
    {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {T : FrameTrials C near order A}
    (S : FrameServing C mark power W T) (X : Fin s → FrameAtom C) (e : Fin s) (i : ι) :
    PacketFlagEvaluation (X e).core (S.actual.test i) :=
  Seed.onFrame (X e).background_frame (X e).logarithm_frame (S.seed i) ((S.seed i).lift true C.firstBand)

/-- Serve the common reference at the member reserves and read the joint
response on its literal restriction. A trial past the working cut and
ready at the far threshold is a target of that response.
Source: `04-calculus.tex:46–77,223–241,663–705,839–869,927–939`. -/
theorem ServesFrame.jointReads {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}
    (serve : ServesFrame C mark order power) {X : Fin s → FrameAtom C}
    {D : DatumFamily X} (receipts : ∀ e, DatumReceipts (D e)) (carriers : ∀ e, CarriedOn (D e) C power) :
      ∀ (R : PacketRequest m n k b) (Q : RequestSelection D R) (bound : ℕ), Q.working.jetOrder ≤ bound →
        Q.working.taylorOrder ≤ bound → (∀ j, Q.working.maximumJoinEpsilon j ≤ serve.ceiling bound j) →
        ∃ (near : Set (ComplexSpace n)) (side lead : ℝ) (jets : ℕ), IsOpen near ∧ complexify b ∈ near ∧ 0 ≤ lead ∧
        ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
          (A : ControlledPacketTests F b₁ R₁ ι),
          side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ Q.working.maximumJoinEpsilon j) →
          jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → R₁.backstep < Q.working.backstep →
          A.InAngularRooms → (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
          ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
          ∀ {near' : Set (ComplexSpace n)} (T : FrameTrials C near' order A), T.box ⊆ near →
            T.box ⊆ Q.working.ordinary.larger →
            ∃ (first far : RateThreshold m), CommonFar A far ∧
              ∃ (S : FrameServing C mark power Q.memberRequests.referenceRequest (T.reindex
                  (Subtype.val : {i // T.ServedWith first lead i} → ι))),
                let cut := Q.memberRequests.refines_referenceRequest
                let reading := S.actual.weaken cut rfl
                let seed := fun e a => FrameAtom.commonFlagSeed (X e) (weakenFlag (S.seed a) cut)
                ∃ late : RateThreshold m, CommonFar reading late ∧
                  JointResponse reading X seed late R (datumGrowth D) ∧
                  ∀ i, T.ServedWith far lead i →
                    ∃ here : T.ServedWith first lead i,
                      (reading.test ⟨i, here⟩).workingAnchor - Q.working.backstep ≤ (T.point i).re →
                      ForwardTarget reading late ⟨i, here⟩ (T.point i) := by
  intro R Q bound jetQ taylorQ below
  let reference := Q.memberRequests.referenceRequest
  have longer : Q.working.backstep ≤ reference.backstep :=
    Q.memberRequests.refines_referenceRequest.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨near, side, lead, jets, opened, inside, lead0, families⟩ := (serve.at bound reference jetQ taylorQ below).own
  refine ⟨near, side, lead, jets, opened, inside, lead0, fun {_ _ _ ι} A weight joins jet taylor back angular tuned
    inner less powers near' T held fit => ?_⟩
  obtain ⟨first, commonFirst, admits⟩ := families A weight joins jet taylor (back.trans_le longer) angular tuned
    inner less powers T held fit
  obtain ⟨S, _, _⟩ := admits _ (Subtype.val : {i // T.ServedWith first lead i} → ι)
    (fun a => a.property)
  have carried := S.chartCarries (fun a => (tuned a.val).rulesTo) fun a l =>
    FreePath.monotoneOn_freeReferenceLog _ (tuned a.val).rulesTo.tuned.follows l
  have referenceCarried : Q.memberRequests.CarriesReference S.actual := by
    intro e
    exact CarriedFamily.weaken ((carriers e).carries carried) (Q.memberRequests.memberAdmissionFits e) (fun _ => rfl)
  obtain ⟨late, commonLate, response⟩ :=
    Q.respond_on_reference receipts S.actual S.angular referenceCarried S.taylor S.seed
  refine ⟨first, ⟨first.comparisons ++ late.comparisons⟩, ?_, S, late, commonLate, response, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact commonFirst e h
    · exact commonLate e h
  · intro i ready
    have here : T.ServedWith first lead i := ready.weaken fun e he => List.mem_append_left _ he
    refine ⟨here, fun past => ⟨past, S.ready ⟨i, here⟩, ?_⟩⟩
    intro e he
    let a : {i // T.ServedWith first lead i} := ⟨i, here⟩
    change e.2 ≤ e.1.eval (S.actual.test a).path (T.point i).re
    have same := (commonLate e he).eval_congr (P := (A.test i).path) (Q := (S.actual.test a).path)
      (u := (T.point i).re) fun l => ⟨S.logarithm_eq a l, S.rate_eq a l⟩
    exact (ready.ready e (List.mem_append_right _ he)).trans_eq same.symm

#print axioms FrameServing.listSeed
#print axioms ServesFrame.jointReads

end Hilbert16.CleanRoom
