import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Domain restriction of the global free-node formulas -/

noncomputable section

namespace Hilbert16.Blueprint

/- Source: 02-flags.tex:288–336; 03-separation.tex:959–980.
Split the three outer alternatives and the capped/uncapped successor cases.
Keep every numeric and anchor certificate. Each global identity restricts to
z in P.domain by ignoring that domain premise. No continuation principle is used. -/
theorem GlobalFreeNodeRule.on_domain {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (q : ℕ) (P : FreePath F) (B : ℝ)
    (tuning : Fin k → ℝ) (l : Fin k) :
    GlobalFreeNodeRule A q P B tuning l → FreeNodeRule A q P B tuning l := by
  intro h
  rcases h with ⟨hlast, hformula⟩ |
    ⟨next, hnext, hcases⟩ |
    ⟨length, chain, terminal, hlen, hzero, hlast, hlinks, hboundary⟩
  · exact Or.inl ⟨hlast, fun z _ => hformula z⟩
  · rcases hcases with ⟨hnoCap, hgap, hanchor, hformula⟩ |
      ⟨d, child, hcap, htuning, hgap, hfloor, hanchor, hgapPos, hxPos, hformula⟩
    · exact Or.inr (Or.inl ⟨next, hnext,
        Or.inl ⟨hnoCap, hgap, hanchor, fun z _ => hformula z⟩⟩)
    · exact Or.inr (Or.inl ⟨next, hnext,
        Or.inr ⟨d, child, hcap, htuning, hgap, hfloor, hanchor, hgapPos, hxPos,
          fun z _ => hformula z⟩⟩)
  · exact Or.inr (Or.inr ⟨length, chain, terminal, hlen, hzero, hlast, hlinks,
      hboundary.1, hboundary.2.1, fun z _ => hboundary.2.2 z⟩)

end Hilbert16.Blueprint
