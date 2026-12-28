import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# The band demand of an owning symbol is monotone in the request

Source: 04-calculus.tex:101–127,356–390; 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Proof sketch. `symbolDemand C i hi R` (SymbolDemand.lean:56–68) is `R` with: labels the band-`i` labels of
`R` (a `filter`) and the two roots; uses the band-`i` uses of `R` (a `filter`) and `symbolBackgroundUses C i hi R`
(fixed root uses and, for each `t ∈ bandTransitions i R`, fringe uses of the background children below a bound
read from `t.budget`); derivatives `jetWords (n + k) (wordBound R + 1)`; transitions
`bandTransitions i R ++ (bandTransitions i R).flatMap symbolExtraTransitions`. Unpack `h : L.Refines R`
(PacketTests.lean:197–207). Filters, maps and `flatMap`s pass membership along `h`; `bandTransitions` is a filter
of `R.transitions`. Derivatives: `wordBound L ≤ wordBound R` (a `Finset.sup` of word lengths over a smaller set,
`Finset.sup_mono`), and `jetWords` is monotone in the bound (`mem_jetWords`). Every other conjunct is `h`'s.
Source: 04-calculus.tex:101–127. -/

private theorem wordBound_mono {L R : PacketRequest m n k b}
    (h : L.derivatives ⊆ R.derivatives) : wordBound L ≤ wordBound R :=
  Finset.sup_mono (f := List.length) h

private theorem jetWords_mono {d a b : ℕ} (h : a ≤ b) : jetWords d a ⊆ jetWords d b :=
  fun _w hw => mem_jetWords.mpr ((mem_jetWords.mp hw).trans h)

private theorem bandTransitions_mono {i : Fin m} {L R : PacketRequest m n k b}
    (h : ∀ t ∈ L.transitions, t ∈ R.transitions) {t : TransitionRequest m}
    (ht : t ∈ bandTransitions i L) : t ∈ bandTransitions i R := by
  obtain ⟨htL, hdec⟩ := List.mem_filter.mp ht
  exact List.mem_filter.mpr ⟨h t htL, hdec⟩

private theorem symbolBackgroundUses_mono (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) {L R : PacketRequest m n k b}
    (h : ∀ t ∈ L.transitions, t ∈ R.transitions) {u : PacketDomainUse m}
    (hu : u ∈ symbolBackgroundUses C i hi L) : u ∈ symbolBackgroundUses C i hi R := by
  rw [symbolBackgroundUses, List.mem_append] at hu
  rw [symbolBackgroundUses]
  rcases hu with hu | hu
  · exact List.mem_append_left _ hu
  · obtain ⟨t, ht, hu⟩ := List.mem_flatMap.mp hu
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, bandTransitions_mono h ht, hu⟩)

/-- The band demand of an owning symbol is monotone in the request.
Source: 04-calculus.tex:101–127,356–390; 03-separation.tex:91–112. -/
theorem symbolDemand_mono (C : PacketCore Tag F n b) (i : Fin m) (hi : i.val + 1 < m)
    {L R : PacketRequest m n k b} (h : L.Refines R) :
    (symbolDemand C i hi L).Refines (symbolDemand C i hi R) := by
  rcases h with ⟨hlab, hjoin, hderiv, huse, hside, heps, htr, hnorm, hjet, htay, hback, hsmall,
      hlarge, hreq⟩
  refine ⟨?_, hjoin, jetWords_mono (Nat.succ_le_succ (wordBound_mono hderiv)), ?_, hside, heps, ?_,
      hnorm, hjet, htay, hback, hsmall, hlarge, hreq⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hlab (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
    · exact Finset.mem_union_right _ hx
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ (List.mem_filter.mpr
        ⟨huse _ (List.mem_filter.mp hu).1, (List.mem_filter.mp hu).2⟩)
    · exact List.mem_append_right _ (symbolBackgroundUses_mono C i hi htr hu)
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact List.mem_append_left _ (bandTransitions_mono htr ht)
    · obtain ⟨t0, ht0, extra⟩ := List.mem_flatMap.mp ht
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨t0, bandTransitions_mono htr ht0, extra⟩)

end Hilbert16.OwningSymbols
