import Hilbert16.CleanRoom.Calculus.AngularPairedAtMarkedRecut
import Hilbert16.CleanRoom.Calculus.AngularPreparedNegativeLabel
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeConfiguration
import Hilbert16.CleanRoom.Calculus.AngularOwnAnswerReceipt
/-! # Finite negative-label values through a marked recut

The analytic estimate uses the original value at its lift, with the
seed admitted only at its receding reading cut.
Source: 03-separation.tex:1053–1115,1211–1255,1335–1427;
04-calculus.tex:42–77,504–537,735–817.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus JointGrowth ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The seed at the original angles has the determinations of the
word packet, with a side power allowed by its chart. -/
def NegativeLabelMarkedAdmission (power : ℝ) {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (marks : ι → Bool → Fin m → Tag) : Prop :=
  (∀ i, (A.test i).geometry.sidePower ≤ power) ∧
  ∃ seed : ∀ i, PacketFlagEvaluation C (A.test i), ∀ i, (seed i).lift = marks i

end Hilbert16.CleanRoom.Cleanup
