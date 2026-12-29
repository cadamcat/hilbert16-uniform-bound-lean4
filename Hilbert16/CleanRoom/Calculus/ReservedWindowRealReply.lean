import Hilbert16.CleanRoom.Calculus.ReservedWindowAdmissionReply
import Hilbert16.CleanRoom.Tools.JointLawWindowRealPaths
/-! # The prepared reply of a real-column family -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near box : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {ι κ : Type}

/-- Put the earlier real trials on their entire free paths, keeping
their exact test data and marks. This gives the admission before reading
any packet value at its selected working cut.
Source: `04-calculus.tex:42–77,223–241,663–694,795–855`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.exists_windowAdmission
    {R W : PacketRequest m n k b}
    {A : ControlledPacketTests F b R ι} {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ}
    {point : κ → RealPoint V.chart A O far gap}
    (Y : PointRays V.chart V.mark V.power W A O far point)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (compact : IsCompact box) (inside : box ⊆ near) (range : ∀ i, MapsTo (O.value i) (interpolationStrip O.width) box)
    (slow : O.SlowAbout (fun i => (A.test i).path.anchor) O.start) :
    let Q (i : κ) := FreePath.entireContinuation (Y.actual.test i).path (Y.actual.free_rules i)
    ∃ (B : ControlledPacketTests F b W κ) (flags : ∀ i, PacketFlagEvaluation C (B.test i)),
      WindowTrackedPath V near B (O.reindex fun i => (point i).member) box ∧ B.InAngularRooms ∧
        Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧ CommonFar B B.threshold ∧
        ∀ i, ∃ (agrees : AgreesAfter (Y.actual.test i).path (Q i) (Y.actual.test i).geometry.commonStart)
          (start : (Q i).start ≤ (Y.actual.test i).geometry.commonStart) (whole : (Q i).domain = univ),
          B.test i = (Y.actual.test i).onRay agrees start whole ∧ (flags i).lift = (Y.seed i).lift := by
  let Q (i : κ) := FreePath.entireContinuation (Y.actual.test i).path (Y.actual.free_rules i)
  have agrees (i : κ) : AgreesAfter (Y.actual.test i).path (Q i) (Y.actual.test i).geometry.commonStart :=
    ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have start (i : κ) : (Q i).start ≤ (Y.actual.test i).geometry.commonStart := (Y.actual.test i).geometry.path_start
  have whole (i : κ) : (Q i).domain = univ := rfl
  have pathRules (i : κ) : ExplicitPath (Q i) (Y.actual.test i).geometry.commonStart := by
    have old := explicit (point i).member
    have kept : ExplicitPath (Q i) ((A.test (point i).member).workingAnchor - R.backstep) :=
      old.of_same (Y.free_log i) (Y.anchor i) ((Y.marks i).trans old.free_marks) (Y.path_start i)
        (A.test (point i).member).path_backstep
    exact kept.mono ((point i).cut.trans (Y.started i))
  obtain ⟨B, flags, T, angular, taylor, common, tests⟩ :=
    Y.exists_windowTrackedPath compact inside range slow Q agrees start whole pathRules
  exact ⟨B, flags, T, angular, taylor, common, fun i => ⟨agrees i, start i, whole i, (tests i).1, (tests i).2⟩⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
