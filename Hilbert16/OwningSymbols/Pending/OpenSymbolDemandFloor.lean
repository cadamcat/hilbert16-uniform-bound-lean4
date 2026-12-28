import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.SymbolDemandFloor
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # Open domains for the symbol demand floor -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The labels of the symbol demand of an item-free request lie in its two roots. -/
private theorem symbolDemand_labels_subset (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (E : PacketRequest m n k b)
    (hE : E.ItemFree (PacketRequest.rootPair i 0)) :
    ∀ x ∈ (symbolDemand C i hi E).labels, x ∈ PacketRequest.rootPair i 0 := by
  unfold PacketRequest.ItemFree at hE
  obtain ⟨hl, -⟩ := hE
  intro x hx
  simp only [symbolDemand, Finset.mem_union, Finset.mem_filter] at hx
  rcases hx with ⟨hx, -⟩ | hx
  · exact hl hx
  · exact hx

/-- The symbol demand of an item-free request has no transitions. -/
private theorem symbolDemand_transitions_nil (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (E : PacketRequest m n k b)
    (hE : E.ItemFree (PacketRequest.rootPair i 0)) :
    (symbolDemand C i hi E).transitions = [] := by
  unfold PacketRequest.ItemFree at hE
  obtain ⟨-, -, hT, -⟩ := hE
  simp [symbolDemand, bandTransitions, hT]

/-- The domain uses of the symbol demand of an item-free request are the background uses at the
root label, one per sign and background tree. -/
private theorem symbolDemand_domainUses_fixed (C : PacketCore Tag F n b) (i : Fin m)
    (hi : i.val + 1 < m) (E : PacketRequest m n k b)
    (hE : E.ItemFree (PacketRequest.rootPair i 0)) (u : PacketDomainUse m)
    (hu : u ∈ (symbolDemand C i hi E).domainUses) :
    ∃ sl : Bool × Fin m, u = (⟨sl.1, ⟨i.castSucc, 0⟩, some sl.2, i, .band⟩ : PacketDomainUse m) := by
  unfold PacketRequest.ItemFree at hE
  obtain ⟨-, hD, hT, -⟩ := hE
  have hDU : (symbolDemand C i hi E).domainUses =
      (Finset.univ : Finset (Bool × Fin m)).toList.map fun sl =>
        (⟨sl.1, ⟨i.castSucc, 0⟩, some sl.2, i, .band⟩ : PacketDomainUse m) := by
    simp [symbolDemand, symbolBackgroundUses, bandTransitions, hD, hT]
  rw [hDU] at hu
  obtain ⟨sl, -, rfl⟩ := List.mem_map.mp hu
  exact ⟨sl, rfl⟩

/- Proof sketch. Use the two root label lists followed by the finite flatMap
of the band-use lists from `symbolDemand_floor`. Their openness follows from
`hlabel` and `huse`. Reuse the four DemandFloor clauses for exactly that list;
item-free requests have no requirements, uses or transitions of their own.
Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
/-- The symbol demand has a fixed floor of open neighbourhoods when the core's
label and use domains are open. Source: 03-separation.tex:91–98; 04-calculus.tex:46–54. -/
theorem symbolDemand_open_floor (C : PacketCore Tag F n b)
    (hlabel : ∀ x U, U ∈ C.labelDomains x → IsOpen U)
    (huse : ∀ u U, U ∈ C.useDomains u → IsOpen U)
    (i : Fin m) (hi : i.val + 1 < m) :
    ∃ Lst : List (Set (ComplexSpace n)),
      (∀ U ∈ Lst, U ∈ nhds (fun j => (b j : ℂ))) ∧
      (∀ U ∈ Lst, IsOpen U) ∧
      ∀ E : PacketRequest m n k b, E.ItemFree (PacketRequest.rootPair i 0) →
        DemandFloor C Lst E (symbolDemand C i hi E) := by
  refine ⟨C.labelDomains (true, ⟨i.castSucc, 0⟩) ++ C.labelDomains (false, ⟨i.castSucc, 0⟩) ++
    ((Finset.univ : Finset (Bool × Fin m)).toList.flatMap fun sl =>
      C.useDomains (⟨sl.1, ⟨i.castSucc, 0⟩, some sl.2, i, .band⟩ : PacketDomainUse m)), ?_, ?_, ?_⟩
  · intro U hU
    simp only [List.mem_append, List.mem_flatMap] at hU
    rcases hU with (hU | hU) | ⟨sl, -, hU⟩
    · exact C.labelDomains_nhds _ _ hU
    · exact C.labelDomains_nhds _ _ hU
    · exact C.useDomains_nhds _ _ hU
  · intro U hU
    simp only [List.mem_append, List.mem_flatMap] at hU
    rcases hU with (hU | hU) | ⟨sl, -, hU⟩
    · exact hlabel _ _ hU
    · exact hlabel _ _ hU
    · exact huse _ _ hU
  · intro E hE
    have hO : E.ordinaryDomainRequirements = [] := by
      have hE' := hE
      unfold PacketRequest.ItemFree at hE'
      exact hE'.2.2.2
    unfold DemandFloor
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign α hα hN
      exfalso
      rcases hN with ⟨hmem, -⟩ | ⟨u, hu, -, -, hlab⟩ | ⟨t, ht, -⟩
      · have hr := symbolDemand_labels_subset C i hi E hE _ hmem
        simp only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hr
        rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact (Fin.castSucc_lt_last i).ne hα
      · obtain ⟨sl, rfl⟩ := symbolDemand_domainUses_fixed C i hi E hE u hu
        subst hlab
        exact (Fin.castSucc_lt_last i).ne hα
      · rw [symbolDemand_transitions_nil C i hi E hE] at ht
        simp at ht
    · intro U hU _
      have hU' : U ∈ E.ordinaryDomainRequirements := hU
      rw [hO] at hU'
      simp at hU'
    · intro U hU
      rcases hU with ⟨t, ht, -, -⟩ | ⟨x, hx, -, hUx⟩ | ⟨u, hu, -, hUu⟩
      · rw [symbolDemand_transitions_nil C i hi E hE] at ht
        simp at ht
      · have hr := symbolDemand_labels_subset C i hi E hE x hx
        simp only [PacketRequest.rootPair, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hUx)))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hUx)))
      · obtain ⟨sl, rfl⟩ := symbolDemand_domainUses_fixed C i hi E hE u hu
        exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨sl, Finset.mem_toList.mpr (Finset.mem_univ _), hUu⟩))
    · intro V W hV hW _ _
      exact ⟨hV, hW⟩

end Hilbert16.OwningSymbols
