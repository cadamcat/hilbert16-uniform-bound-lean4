import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SumDefs
/-!
# Sum tail evaluations have the domains of their summands

Source: 04-calculus.tex:93–109,245–268,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `funext sign α`; `rw [hL.1 sign α, hL'.1 sign α, h₁, h₂]`. -/
/-- Two sum evaluations whose summand evaluations have equal domains have equal domains,
along any two tests. Source: 04-calculus.tex:93–109,245–268. -/
theorem sumEvalSpec_domain_congr_requests {C : PacketCore Tag F n b} {V₁ V₂ V : PacketAtlas Tag F n b}
    {S₁ S₂ S : PacketRequest m n k b} {W W' : PacketRequest m n k b}
    {T : PacketTest F n b W} {T' : PacketTest F n b W'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C T'}
    {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E} {L : TailEvalOn S V E}
    {X₁ X₂ X : PacketRequest m n k b}
    {L₁' : TailEvalOn X₁ V₁ E'} {L₂' : TailEvalOn X₂ V₂ E'} {L' : TailEvalOn X V E'}
    (hL : SumEvalSpec L₁ L₂ L) (hL' : SumEvalSpec L₁' L₂' L')
    (h₁ : L₁.domain = L₁'.domain) (h₂ : L₂.domain = L₂'.domain) :
    L.domain = L'.domain := by
  funext sign α
  rw [hL.1 sign α, hL'.1 sign α, h₁, h₂]

/-- Two sum evaluations whose summand evaluations have equal domains have equal domains,
along any two tests. Source: 04-calculus.tex:93–109,245–268. -/
theorem sumEvalSpec_domain_congr {C : PacketCore Tag F n b} {V₁ V₂ V : PacketAtlas Tag F n b}
    {S₁ S₂ S : PacketRequest m n k b} {W W' : PacketRequest m n k b}
    {T : PacketTest F n b W} {T' : PacketTest F n b W'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C T'}
    {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E} {L : TailEvalOn S V E}
    {L₁' : TailEvalOn S₁ V₁ E'} {L₂' : TailEvalOn S₂ V₂ E'} {L' : TailEvalOn S V E'}
    (hL : SumEvalSpec L₁ L₂ L) (hL' : SumEvalSpec L₁' L₂' L')
    (h₁ : L₁.domain = L₁'.domain) (h₂ : L₂.domain = L₂'.domain) :
    L.domain = L'.domain :=
  sumEvalSpec_domain_congr_requests hL hL' h₁ h₂

end Hilbert16.OwningSymbols
