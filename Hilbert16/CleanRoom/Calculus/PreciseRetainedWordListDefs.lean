import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedWordFrame
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common geometry of answered derivative words

The answers for the actual word packets are read on restrictions of the
same served chart, with the original marks, carried families and side power.
Source: `04-calculus.tex:223–241,356–402,494–537,623–652`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected member of a precise answered list on the frame of a word. -/
structure PreciseRetainedWordList (hm : 0 < m) (V : ServedChart C) (D : PacketData C)
    (word : List (ComplexDerivativeSlot (n + k))) where
  size : ℕ
  atoms : Fin size → FrameAtom (retainedWordPacket hm C D word).1
  selected : Fin size
  core : (atoms selected).core = (retainedWordPacket hm C D word).1
  growth : Fin size → PacketRequest m n k b → ℝ
  shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : ListAnswers (retainedWordChart hm V D word) atoms growth
  precision : ∀ (answer : answers.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
    ∃ source join : Fin size → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧
      answers.PreciseAt answer angles source join

end Hilbert16.CleanRoom.JointGrowth
