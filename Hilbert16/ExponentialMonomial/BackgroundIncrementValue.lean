import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.ExponentialMonomial.Pending.DisplayedDeepBackgroundChildRequest
import Hilbert16.PacketCalculus.Pending.NextPhaseFringeMargin
import Hilbert16.ExponentialMonomial.Pending.BackgroundPositiveRoomJet
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceMargin
import Hilbert16.PacketCalculus.SourceChildEvaluations
import Hilbert16.ExponentialMonomial.Pending.CoreChildrenActualTruncation
/-! # The actual difference of two adjacent background determinations -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Retain the actual current and next background representatives at the
same independent input; no Taylor expansion is part of this function.
Source: 04-calculus.tex:141–158,315–346. -/
def backgroundRoomIncrement {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {sign : Bool} {j : Fin m} (hnext : j.val + 1 < m) (l : Fin m)
    (s : CurrentRoom C sign j) (S : CurrentRoom C sign ⟨j.val + 1, hnext⟩)
    (x : ComplexSpace (n + k)) : ℂ :=
  (C.background sign j l).value (s.background l) x -
    (C.background sign ⟨j.val + 1, hnext⟩ l).value (S.background l) x

end Hilbert16.ExponentialMonomial
