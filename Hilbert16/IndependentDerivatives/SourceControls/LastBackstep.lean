import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Tails
/-! # Domains of the last background exponential

Source: 03-separation.tex:1380–1392 and 04-calculus.tex:46–77,315–354.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

open private lastExpCoverage from Hilbert16.OwningSymbols.Pending.ExpBackgroundLast

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the last exponential the terminal coefficient domains, the selected
cut and the retained lift are independent of the backward interval.
Source: 04-calculus.tex:46–77,95–109,315–354. -/
theorem lastExp_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (hp0 : 0 < p.val) (hlast : p.val + 1 = m) (l : Fin m) :
    TailBackstepStable (expBackgroundLastTailCoreOf C D p hp0 hlast l) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers R _ W hw _ E _ cover := lastExpCoverage C p l (R := R) (W := W) hw E cover

end Hilbert16.IndependentDerivatives
