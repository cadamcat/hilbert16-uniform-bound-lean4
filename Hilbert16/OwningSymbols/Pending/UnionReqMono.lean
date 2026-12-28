import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-! # The union of two requests is monotone in both

Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/- Proof sketch. Unpack `hX : X.Refines X'` and `hY : Y.Refines Y'` (PacketTests.lean:197–207, fourteen
conjuncts) and compare `unionReq` field by field (RequestUnion.lean:45–67), as in `unionReq_growthExtension`
(IndependentDerivatives/RootRequest.lean:70–107): labels, joins, derivatives, normalizations by
`Finset.union_subset_union`; uses, transitions and requirement lists by `List.mem_append` case splits;
side weight, jet and Taylor orders, backstep by `max_le_max`; join epsilons by `min_le_min`; the rooms by
`Set.inter_subset_inter` on the smaller and on the larger box of `roomInter`.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
/-- The union of finite requests is monotone in both requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109. -/
theorem unionReq_mono {X X' Y Y' : PacketRequest m n k b} (hX : X.Refines X')
    (hY : Y.Refines Y') : (unionReq X Y).Refines (unionReq X' Y') := by
  classical
  obtain ⟨hl, hrj, hd, hdu, hmsw, hε, ht, hnorm, hjet, htay, hback, hos, hol, hodr⟩ := hX
  obtain ⟨hl', hrj', hd', hdu', hmsw', hε', ht', hnorm', hjet', htay', hback', hos', hol', hodr'⟩ :=
    hY
  refine ⟨Finset.union_subset_union hl hl', Finset.union_subset_union hrj hrj',
    Finset.union_subset_union hd hd', ?_, max_le_max hmsw hmsw', ?_, ?_,
    Finset.union_subset_union hnorm hnorm', max_le_max hjet hjet', max_le_max htay htay',
    max_le_max hback hback', Set.inter_subset_inter hos hos', Set.inter_subset_inter hol hol', ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (hdu u h)
    · exact List.mem_append_right _ (hdu' u h)
  · intro j
    exact min_le_min (hε j) (hε' j)
  · intro t htm
    rcases List.mem_append.mp htm with h | h
    · exact List.mem_append_left _ (ht t h)
    · exact List.mem_append_right _ (ht' t h)
  · intro U hU
    rcases List.mem_append.mp hU with h | h
    · exact List.mem_append_left _ (hodr U h)
    · exact List.mem_append_right _ (hodr' U h)

end Hilbert16.OwningSymbols
