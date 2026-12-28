import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.ExpBackgroundEval
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
/-!
# Band evaluations of a background exponential do not see forgotten demands

Source: 04-calculus.tex:93–109,101–158,315–354.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/- Proof sketch. `funext sign α`; at the root both domains are the room domain of the test's
geometry (`expBackgroundEval_spec`, first part), and `(T.weaken h).geometry = T.geometry` by
`rfl` (`PacketTest.weaken`); off the root both are `Set.univ` on band `p` and `∅` elsewhere
(`expBackgroundEval_domain_off`). -/
/-- The chosen band evaluation of a background exponential along a test with forgotten demands
has the same domains as along the test itself. Source: 04-calculus.tex:93–109,101–158. -/
theorem expBackgroundEval_weaken (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R) (W W' : PacketRequest m n k b)
    (hW : (symbolDemand C p hp R).Refines W) (hW' : (symbolDemand C p hp R).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep) (T : PacketTest F n b W') (E : PacketEvaluation C T) :
    (expBackgroundEval C D p hp hp0 l next control BA R hR W hW (T.weaken h) (E.weaken h)).domain =
      (expBackgroundEval C D p hp hp0 l next control BA R hR W' hW' T E).domain := by
  funext sign α
  by_cases hroot : α = ⟨p.castSucc, 0⟩
  · subst α
    have hleft := (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW
      (T.weaken h) (E.weaken h)).1 sign
    have hright := (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W' hW' T E).1 sign
    rw [hleft, hright, T.weaken_room_of_backstep h hB]
  · by_cases hband : α.1.val = p.val
    · have hleft := (expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W hW
        (T.weaken h) (E.weaken h)).1 sign α hroot hband
      have hright := (expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W' hW'
        T E).1 sign α hroot hband
      rw [hleft, hright]
    · have hleft := (expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W hW
        (T.weaken h) (E.weaken h)).2 sign α hroot hband
      have hright := (expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W' hW'
        T E).2 sign α hroot hband
      rw [hleft, hright]

end

end Hilbert16.OwningSymbols
