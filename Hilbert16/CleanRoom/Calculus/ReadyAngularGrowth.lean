import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
/-! # Rate-ready old packet growth on the original forward targets -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {flags : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Numerical comparisons use only the retained reference logarithms
and the original clock. Source: `04-calculus.tex:46–77,795–812`. -/
theorem PacketTest.SameInputs.ready_iff {T : PacketTest F n b R} {U : PacketTest F n b Q}
    (same : T.SameInputs U) (far : RateThreshold m) (t : ℝ) :
    far.Ready U.path t ↔ far.Ready T.path t := by
  have eval (e : RateExpression m) : e.eval T.path t = e.eval U.path t := by
    have logs := same.2.1
    have anchor := same.2.2.2.2.1
    induction e <;> simp_all [RateExpression.eval, FreePath.rate, FreePath.scale]
  simp only [RateThreshold.Ready, eval]

end Hilbert16.CleanRoom
