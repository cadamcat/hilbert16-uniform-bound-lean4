import Hilbert16.CleanRoom.Calculus.ScheduledSeeded
/-! # The induction on a reached list

Read the common frame and the measured answers of the enclosing
list at the same chart. Each visible field keeps its original
occurrence, even when the selection has repeats.
Source: `04-calculus.tex:197–241,623–652,663–694,927–939,1077–1087`. -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {X : Fin v → PacketCore Tag F n b}

theorem seededOn_of_recorded (h : ScheduledPreparedRecorded C X) :
    ∃ (V : ServedChart C) (order : ℕ), SeededOn V order X := by
  obtain ⟨count, L, index, same, room, V, near, order, law, _, measured, head⟩ := h.law
  obtain ⟨common, growth, shape, answers, short, full⟩ := measured
  exact ⟨V, order, common, near, count, L, index, same,
    ⟨⟨law, room, head, growth, shape, answers, short, full⟩⟩⟩

theorem sourcedOn_of_recorded (h : ScheduledPreparedRecorded C X)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (evolution : DirectWindowEvolution C) (regime : PacketRegimeWitness C) :
    ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
      (∃ U, CommonFrameRooms V U) ∧ ScheduledSourcedOn V near order X := by
  obtain ⟨V, order, chart⟩ := seededOn_of_recorded h
  obtain ⟨near, served⟩ := chart.restore close operands evolution regime
  exact ⟨V, near, order, chart.1, served⟩

end Hilbert16.CleanRoom.Route
