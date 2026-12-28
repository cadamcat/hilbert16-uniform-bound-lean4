import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivAtlasDef
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.PrefixLabels
/-!
# Derivative tail evaluations have the domains of the tail and symbol evaluations

Source: 04-calculus.tex:93–109,245–268,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `funext sign α`, `Set.ext z`; rewrite `z ∈ L'.domain sign α` by `hL sign α z`
and `z ∈ L₀'.domain sign α` by `hL₀ sign α z`; the right sides agree after `rw [hd]` and
`hds q hq` (`congrFun` at the labels) inside the quantifiers (`simp only [hd, hds]` or
`Iff.of_eq` after `congr`). -/
/-- Two derivative evaluations whose tail and symbol evaluations have equal domains have equal
domains, along any two tests. Source: 04-calculus.tex:93–109,245–268,356–402. -/
theorem derivEvalDomains_congr_requests {C : PacketCore Tag F n b} {p : Fin m} (π : Space p.val)
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (V' : PacketAtlas Tag F n b)
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    {W W₀ : PacketRequest m n k b} {T : PacketTest F n b W} {T₀ : PacketTest F n b W₀}
    {E : PacketEvaluation C T} {E₀ : PacketEvaluation C T₀}
    {L : TailEvalOn S₁ V E} {Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E}
    {L' : TailEvalOn S V' E}
    {X₁ X : PacketRequest m n k b} {X₂ : Fin m → PacketRequest m n k b}
    {L₀ : TailEvalOn X₁ V E₀} {Ls₀ : ∀ q (h : p ≤ q), TailEvalOn (X₂ q) (σ q h).atlas E₀}
    {L₀' : TailEvalOn X V' E₀}
    (hL : DerivEvalDomains π V σ V' L Ls L') (hL₀ : DerivEvalDomains π V σ V' L₀ Ls₀ L₀')
    (hd : L.domain = L₀.domain) (hds : ∀ q (h : p ≤ q), (Ls q h).domain = (Ls₀ q h).domain) :
    L'.domain = L₀'.domain := by
  funext sign α
  apply Set.ext
  intro z
  rw [hL sign α z, hL₀ sign α z]
  constructor
  · rintro ⟨hbase, htail, hsym⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hd] using hbase
    · intro q hq hlt pr hpr hpref
      simpa only [hd] using htail q hq hlt pr hpr hpref
    · intro q hq hlt pr hpr hpref
      simpa only [hds q hq] using hsym q hq hlt pr hpr hpref
  · rintro ⟨hbase, htail, hsym⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hd.symm] using hbase
    · intro q hq hlt pr hpr hpref
      simpa only [hd.symm] using htail q hq hlt pr hpr hpref
    · intro q hq hlt pr hpr hpref
      simpa only [(hds q hq).symm] using hsym q hq hlt pr hpr hpref

/-- Two derivative evaluations whose tail and symbol evaluations have equal domains have equal
domains, along any two tests. Source: 04-calculus.tex:93–109,245–268,356–402. -/
theorem derivEvalDomains_congr {C : PacketCore Tag F n b} {p : Fin m} (π : Space p.val)
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (V' : PacketAtlas Tag F n b)
    {S₁ S : PacketRequest m n k b} {S₂ : Fin m → PacketRequest m n k b}
    {W W₀ : PacketRequest m n k b} {T : PacketTest F n b W} {T₀ : PacketTest F n b W₀}
    {E : PacketEvaluation C T} {E₀ : PacketEvaluation C T₀}
    {L : TailEvalOn S₁ V E} {Ls : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E}
    {L' : TailEvalOn S V' E}
    {L₀ : TailEvalOn S₁ V E₀} {Ls₀ : ∀ q (h : p ≤ q), TailEvalOn (S₂ q) (σ q h).atlas E₀}
    {L₀' : TailEvalOn S V' E₀}
    (hL : DerivEvalDomains π V σ V' L Ls L') (hL₀ : DerivEvalDomains π V σ V' L₀ Ls₀ L₀')
    (hd : L.domain = L₀.domain) (hds : ∀ q (h : p ≤ q), (Ls q h).domain = (Ls₀ q h).domain) :
    L'.domain = L₀'.domain :=
  derivEvalDomains_congr_requests π V σ V' hL hL₀ hd hds

end Hilbert16.OwningSymbols
