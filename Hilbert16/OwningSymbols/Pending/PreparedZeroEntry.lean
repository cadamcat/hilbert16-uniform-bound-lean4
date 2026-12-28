import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.DisplayedEnteringLabels
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.PrefixLabels
/-! # Entering prefixes at an earlier owning band

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private fixedZeroLabel_mem enteringDepth_le from Hilbert16.OwningSymbols.Pending.DisplayedEnteringLabels
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {j : Fin m} {L R : PacketRequest m n k b}

/-- A source restricted to the common zero prefix at a nonterminal
entering band can use the fixed signed zero labels of the earlier demand. -/
theorem RequestUnderPrefixAtOrBeyond.ownedEntriesWithFixedZeros
    (before : j.val + 1 < m)
    (prefixes : RequestUnderPrefixAtOrBeyond (⟨j.val + 1, before⟩ : Fin m) 0 R) :
    OwnedEntryPrefixesAt j (withZeros C L) R := by
  classical
  let r : Fin m := ⟨j.val + 1, before⟩
  have prefix_eq {x : PacketLabel m} (depth : r.val ≤ x.1.val)
      (agrees : UnderPrefix r 0 x) : labelAtDepth x r.val depth = ⟨r.castSucc, 0⟩ := by
    obtain ⟨_, coordinates⟩ := agrees
    exact Sigma.ext (Fin.ext rfl) (heq_of_eq (funext coordinates))
  refine ⟨?_, ?_, ?_⟩
  · intro l asked _ depth
    change (l.1, labelAtDepth l.2 r.val depth.le) ∈ (withZeros C L).labels
    rw [prefix_eq depth.le (prefixes.labels l asked depth.le)]
    exact Finset.mem_union_right _ (fixedZeroLabel_mem l.1 r)
  · intro u used _ owned later
    have depth := enteringDepth_le owned later
    left
    rw [labelAtDepth_congr _ (min_eq_right depth) (he := depth), prefix_eq depth (prefixes.uses u used depth)]
  · intro t asked _ depth
    change (t.sign, labelAtDepth ⟨t.band.castSucc, t.prefixValues⟩ r.val depth.le) ∈ (withZeros C L).labels
    rw [prefix_eq depth.le (prefixes.transitions t asked depth.le)]
    exact Finset.mem_union_right _ (fixedZeroLabel_mem t.sign r)

#print axioms RequestUnderPrefixAtOrBeyond.ownedEntriesWithFixedZeros

end Hilbert16.OwningSymbols
