import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
/-! # Recording a scheduled strip on the initial frame

At an answer of the frame every measured strip with its actual
growth estimates is a certified family. Each member is recorded
on the very tests and evaluations of that strip.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {growth : PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)} {B : ScheduledScalarData V.carrier C growth} {x : B.Answer}
  (P : OwnAnswers V growth)

private theorem storeMember (a : P.answers.Answer) {R : PacketRequest m n k b}
    (exact : P.answers.working a = R)
    {A : ControlledPacketTests F b R ℕ} {E : ∀ q, PacketEvaluation C (A.test q)}
    (bounds : DifferentiatedPacketBounds A E) (tracked : WindowTrackedFamily V near growth A E)
    (q : ℕ) :
    ∃ t : TrackedState near P.answers, t.state =
      ⟨R, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q)⟩ := by
  subst R
  exact ⟨⟨a, A.reindex (fun _ => q), fun _ => E q, bounds.reindex (fun _ => q),
    (tracked.member q).members⟩, rfl⟩

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
