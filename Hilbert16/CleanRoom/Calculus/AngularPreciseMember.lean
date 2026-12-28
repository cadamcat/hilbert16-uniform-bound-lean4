import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A selected member at fixed positive source and join rates -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b}

/-- One actual member of a list whose numerical lower rates are chosen
before the controlled tests of an answered request. -/
structure PreciseNativeMember (V : ServedChart C) (K : PacketCore Tag F n b) where
  size : ℕ
  atoms : Fin size → FrameAtom C
  selected : Fin size
  core : (atoms selected).core = K
  growth : Fin size → PacketRequest m n k b → ℝ
  shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : ListAnswers V atoms growth
  precision : ∀ (a : answers.Answer) (angles : Fin m → ℝ), (∀ j, 0 < angles j) →
    ∃ source join : Fin size → ℝ, (∀ e, 0 < source e ∧ 0 < join e) ∧ answers.PreciseAt a angles source join

end Hilbert16.CleanRoom.JointGrowth
