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
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundEvaluation
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
/-!
# The chosen evaluation of a background exponential

Source: 04-calculus.tex:93–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (C : PacketCore Tag F n b) (D : PacketData C) (p : Fin m) (hp : p.val + 1 < m)
  (hp0 : 0 < p.val) (l : Fin m) (next : CoefTail C D (nextBand p hp) 0)
  (control : ExpBackgroundProductControl C D p hp l next)

/-- The chosen evaluation of a grafted background-exponential atlas on the band part. -/
def expBackgroundEval (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C p hp R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) : TailEvalOn (bandPart p 0 R) BA.atlas E :=
  (expBackgroundEvaluation_exists C D p hp hp0 l next control BA R hR W hW T E).choose.restrict
    (bandPart_labels_symbolDemand C p hp R) (bandPart_uses_symbolDemand C p hp R) le_rfl

theorem expBackgroundEval_spec (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C p hp R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    (∀ sign, (expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).domain sign
      ⟨p.castSucc, 0⟩ = (T.geometry.room sign p).domain) ∧
    (∀ sign word z, z ∈ (T.geometry.room sign p).domain →
      ((expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).raw sign
        ⟨p.castSucc, 0⟩).jet word z =
        complexIndependentJet word
          (repValue (liftedExp (C.background sign p l)) (E.lift sign p) (T.input z))
          (T.input z)) ∧
    ∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → ∀ word z,
      ((expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).raw sign α).jet word z = 0 :=
  ⟨(expBackgroundEvaluation_exists C D p hp hp0 l next control BA R hR W hW T E).choose_spec.1,
    (expBackgroundEvaluation_exists C D p hp hp0 l next control BA R hR W hW T E).choose_spec.2.1,
    (expBackgroundEvaluation_exists C D p hp hp0 l next control BA R hR W hW T E).choose_spec.2.2.1⟩

/-- Off the root the chosen evaluation has the whole plane on the rest of band `p` and the
empty set elsewhere. -/
theorem expBackgroundEval_domain_off (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C p hp R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    (∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → α.1.val = p.val →
      (expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).domain sign α = Set.univ) ∧
    ∀ sign α, α ≠ ⟨p.castSucc, 0⟩ → α.1.val ≠ p.val →
      (expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).domain sign α = ∅ :=
  (expBackgroundEvaluation_exists C D p hp hp0 l next control BA R hR W hW T E).choose_spec.2.2.2

/-- The selected exponential has its representative at every use of
the band part. Source: 04-calculus.tex:95–109,141–158,315–354. -/
theorem expBackgroundEval_covers (BA : BandAtlas (expBackgroundBandData C D p hp hp0 l next control))
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p 0 R) (W : PacketRequest m n k b)
    (hW : (symbolDemand C p hp R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) {sign : Bool} {α : PacketLabel m} {z : ℂ}
    (used : T.MainDemandAt (bandPart p 0 R) sign α z) :
    z ∈ (expBackgroundEval C D p hp hp0 l next control BA R hR W hW T E).domain sign α :=
  bandPart_domain (T := T)
    (expBackgroundEval_spec C D p hp hp0 l next control BA R hR W hW T E).1
    (expBackgroundEval_domain_off C D p hp hp0 l next control BA R hR W hW T E).1 used

end

end Hilbert16.OwningSymbols
