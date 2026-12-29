import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
/-! # The cap owner of a free predecessor without an uncapped datum -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint

/-- A nonterminal free node with no uncapped datum has an immediate
free successor, since the free boundary rule carries such a datum.
Source: `02-flags.tex:305–336`. -/
theorem initialFree_successor_free_of_no_datum
    {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (rules : FollowsFreeRules P) {i j : Fin m} (free : i ∈ Set.range F.freeNode)
    (adjacent : j.val = i.val + 1) (noDatum : P.uncappedAnchor i = none) :
    j ∈ Set.range F.freeNode := by
  obtain ⟨l, rfl⟩ := free
  obtain ⟨A, q, backstep, tuning, rule⟩ := rules
  have data := (rule l).on_domain A q P backstep tuning l
  rcases data with ⟨last, _⟩ | ⟨next, nextIndex, data⟩ |
    ⟨len, chain, terminal, lenPositive, chainFirst, chainLast, links, inputPositive, datum, _⟩
  · have jIn := j.isLt
    omega
  · exact ⟨next, Fin.ext (nextIndex.trans adjacent.symm)⟩
  · rw [noDatum] at datum
    contradiction

end Hilbert16.FramePolynomial.ChartRoomAssembly
