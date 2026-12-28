import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.PacketCalculus.RawProductFunctions
/-!
# Product tail evaluations have the domains of their factors

Source: 04-calculus.tex:93–109,245–268,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `funext sign α`; at the root `α = ⟨p.castSucc, π + π'⟩` rewrite both sides by
`hL.1 sign`, `hL'.1 sign` and then `h₁`, `h₂`; elsewhere (`α = ⟨d, μ⟩`) by `hL.2 sign d μ hne`,
`hL'.2 sign d μ hne` and `h₁`, `h₂` under the `⋂` (the index type depends only on the atlases). -/
/-- Two product evaluations whose factor evaluations have equal domains have equal domains,
along any two tests. Source: 04-calculus.tex:93–109,245–268. -/
theorem productEvalDomains_congr_requests {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ S : PacketRequest m n k b} {W W' : PacketRequest m n k b}
    {T : PacketTest F n b W} {T' : PacketTest F n b W'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C T'}
    {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E}
    {L : TailEvalOn S (productAtlas hN₁ hN₂) E}
    {X₁ X₂ X : PacketRequest m n k b}
    {L₁' : TailEvalOn X₁ V₁ E'} {L₂' : TailEvalOn X₂ V₂ E'}
    {L' : TailEvalOn X (productAtlas hN₁ hN₂) E'}
    (hL : ProductEvalDomains hN₁ hN₂ L₁ L₂ L) (hL' : ProductEvalDomains hN₁ hN₂ L₁' L₂' L')
    (h₁ : L₁.domain = L₁'.domain) (h₂ : L₂.domain = L₂'.domain) :
    L.domain = L'.domain := by
  classical
  funext sign α
  rcases α with ⟨d, μ⟩
  by_cases hroot : (⟨d, μ⟩ : PacketLabel m) = ⟨p.castSucc, π + π'⟩
  · rw [hroot, hL.1 sign, hL'.1 sign, h₁, h₂]
  · rw [hL.2 sign d μ hroot, hL'.2 sign d μ hroot, h₁, h₂]

/-- Two product evaluations whose factor evaluations have equal domains have equal domains,
along any two tests. Source: 04-calculus.tex:93–109,245–268. -/
theorem productEvalDomains_congr {C : PacketCore Tag F n b} {p : Fin m} {π π' : Space p.val}
    {V₁ V₂ : PacketAtlas Tag F n b} (hN₁ : NormalAtlas p π V₁) (hN₂ : NormalAtlas p π' V₂)
    {S₁ S₂ S : PacketRequest m n k b} {W W' : PacketRequest m n k b}
    {T : PacketTest F n b W} {T' : PacketTest F n b W'}
    {E : PacketEvaluation C T} {E' : PacketEvaluation C T'}
    {L₁ : TailEvalOn S₁ V₁ E} {L₂ : TailEvalOn S₂ V₂ E}
    {L : TailEvalOn S (productAtlas hN₁ hN₂) E}
    {L₁' : TailEvalOn S₁ V₁ E'} {L₂' : TailEvalOn S₂ V₂ E'}
    {L' : TailEvalOn S (productAtlas hN₁ hN₂) E'}
    (hL : ProductEvalDomains hN₁ hN₂ L₁ L₂ L) (hL' : ProductEvalDomains hN₁ hN₂ L₁' L₂' L')
    (h₁ : L₁.domain = L₁'.domain) (h₂ : L₂.domain = L₂'.domain) :
    L.domain = L'.domain :=
  productEvalDomains_congr_requests hN₁ hN₂ hL hL' h₁ h₂

end Hilbert16.OwningSymbols
