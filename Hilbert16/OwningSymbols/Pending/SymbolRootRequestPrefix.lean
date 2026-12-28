import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.SymbolDemand
/-! # The common zero prefix of an owning symbol's root demand

Source: 04-calculus.tex:101–127,141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem symbolDemand_underZeroPrefix (C : PacketCore Tag F n b) {i j : Fin m}
    (hi : i.val + 1 < m) (earlier : j ≤ i)
    {R : PacketRequest m n k b} (input : RequestUnderPrefix j 0 R) :
    RequestUnderPrefix j 0 (symbolDemand C i hi R) := by
  have zeroRoot : UnderPrefix j 0 (⟨i.castSucc, 0⟩ : PacketLabel m) :=
    ⟨Fin.le_iff_val_le_val.mp earlier, fun _ => rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    simp only [symbolDemand, Finset.mem_union, Finset.mem_filter] at asked
    rcases asked with ⟨selected, _⟩ | root
    · exact input.labels l selected
    · simp only [Finset.mem_insert, Finset.mem_singleton] at root
      rcases root with rfl | rfl <;> exact zeroRoot
  · intro u used
    simp only [symbolDemand, List.mem_append] at used
    rcases used with asked | added
    · exact input.uses u (List.mem_filter.mp asked).1
    · simp only [symbolBackgroundUses, List.mem_append, List.mem_map, List.mem_flatMap] at added
      rcases added with ⟨_, _, rfl⟩ | ⟨_, _, _, _, a, _, rfl⟩
      · exact zeroRoot
      · exact underPrefix_child zeroRoot a
  · intro t asked
    simp only [symbolDemand, List.mem_append] at asked
    rcases asked with old | added
    · exact input.transitions t (List.mem_filter.mp old).1
    · obtain ⟨origin, picked, expanded⟩ := List.mem_flatMap.mp added
      obtain ⟨listed, atBand⟩ := List.mem_filter.mp picked
      have index : origin.band = i := of_decide_eq_true atBand
      have originRoot : UnderPrefix j 0 (⟨origin.band.castSucc, 0⟩ : PacketLabel m) :=
        Eq.ndrec (motive := fun q : Fin m => UnderPrefix j 0 (⟨q.castSucc, 0⟩ : PacketLabel m))
          zeroRoot index.symm
      simp only [symbolExtraTransitions, List.mem_cons, List.not_mem_nil, or_false] at expanded
      rcases expanded with rfl | rfl | rfl
      · exact input.transitions origin listed
      · exact originRoot
      · exact originRoot

#print axioms symbolDemand_underZeroPrefix

end Hilbert16.OwningSymbols
