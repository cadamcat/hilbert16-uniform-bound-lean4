import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.PrefixLabels
/-!
# Background tail evaluations do not see forgotten demands

Source: 04-calculus.tex:93–109,141–158,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `funext sign α`; under the prefix both domains are the evaluation's background
raw domain (`backgroundEval_spec`, first part), and `(E.weaken h).backgroundRawDomain` is
`E.backgroundRawDomain` by `rfl` (`PacketEvaluation.weaken`, PreparedWeakeningData.lean);
outside the prefix both are `Set.univ` (`backgroundEval_domain_outside`). -/
/-- The chosen background tail evaluation along a test with forgotten demands has the same
domains as along the test itself. Source: 04-calculus.tex:93–109,141–158,356–390. -/
theorem backgroundEval_weaken (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W W' : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (hW' : (backgroundDemand l p π R).Refines W')
    (h : W.Refines W') (T : PacketTest F n b W') (E : PacketEvaluation C T) :
    (backgroundEval C l p π R hR W hW (T.weaken h) (E.weaken h)).domain =
      (backgroundEval C l p π R hR W' hW' T E).domain := by
  funext sign α
  by_cases hα : UnderPrefix p π α
  · have hleft :=
      ((backgroundEval_spec C l p π R hR W hW (T.weaken h) (E.weaken h)).1 sign α hα).1
    have hright :=
      ((backgroundEval_spec C l p π R hR W' hW' T E).1 sign α hα).1
    simpa using hleft.trans hright.symm
  · have hleft :=
      backgroundEval_domain_outside C l p π R hR W hW (T.weaken h) (E.weaken h) sign α hα
    have hright :=
      backgroundEval_domain_outside C l p π R hR W' hW' T E sign α hα
    exact hleft.trans hright.symm

end Hilbert16.OwningSymbols
