import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Pending.GlobalFreeRuleRestriction
/-! # The cap owner of a free predecessor without an uncapped datum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint

/-- A nonterminal free predecessor without an uncapped datum has an
actual cap owner, witnessed by its own free rule.
Source: `02-flags.tex:298–336,793–798`. -/
theorem initialFree_noDatum_cap_owner {m k : ℕ} {F : FlagSignature m k} (P : FreePath F)
    (rules : FollowsFreeRules P) {i j : Fin m} (free : i ∈ Set.range F.freeNode)
    (adjacent : j.val = i.val + 1) (noDatum : P.uncappedAnchor i = none) :
    ∃ (A : FlagSequence F) (d : Fin m) (child : Fin k), CapOwner A i d child := by
  obtain ⟨l, rfl⟩ := free
  obtain ⟨A, q, backstep, tuning, rule⟩ := rules
  have data := (rule l).on_domain A q P backstep tuning l
  rcases data with ⟨last, _⟩ | ⟨next, nextIndex, data⟩ |
    ⟨len, chain, terminal, lenPositive, chainFirst, chainLast, links, inputPositive, datum, _⟩
  · have jIn := j.isLt
    omega
  · rcases data with ⟨_, _, datum, _⟩ | ⟨d, child, owner, _⟩
    · rw [noDatum] at datum
      contradiction
    · exact ⟨A, d, child, owner⟩
  · rw [noDatum] at datum
    contradiction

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

#print axioms initialFree_successor_free_of_no_datum
#print axioms initialFree_noDatum_cap_owner

end Hilbert16.FramePolynomial.ChartRoomAssembly
