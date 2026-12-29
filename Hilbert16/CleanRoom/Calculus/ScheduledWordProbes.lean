import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReply
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedLiteralCleanup
import Hilbert16.CleanRoom.Calculus.SelectedBoundedReplyRead
import Hilbert16.CleanRoom.Calculus.ScheduledFullComparison
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowAtMarks
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PlainWindowReadAssembly
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralPlainReads
import Hilbert16.CleanRoom.Calculus.ScheduledWordWindow
/-! # The finite collection of analytic word probes

The possible lists of words up to a fixed length and the possible
subsets of retained joins are finite. A single ordinary neighborhood,
reserve, order and ceiling therefore suffice for the zero-prefix
window. No other items of a subsequent request occur in this choice.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Route
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}

def WordProbesAt (H : RegularOperation T coeff) (V : ServedChart C) (N : ℕ)
    (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) : Prop :=
  ∃ (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
    IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
    ∀ O Q : PacketRequest m n k b, Q.derivatives.sup List.length ≤ N →
      (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) → bound ≤ O.jetOrder → bound ≤ O.taylorOrder →
      ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
        settled.backstep = O.backstep ∧
        ∀ W : PacketRequest m n k b, ControlsIn settled W → W.backstep ≤ O.backstep →
          closure W.ordinary.larger ⊆ zone →
          AnalyticOperandReadsOnReference V H W (wordInventory Q) W.ordinary.larger reserve reserve0

end Hilbert16.CleanRoom.PositiveAnalytic
