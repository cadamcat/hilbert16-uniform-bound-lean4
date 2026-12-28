import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Origins of the finite polynomial source items

Source: 03-separation.tex:91–98,132–147; 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem mem_mapped_band {A : PacketTuple C s} {p : PacketPolynomial s}
    {R : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ polySourceDomainUses A p R.mainBandUses ↔
      ∃ x ∈ R.labels, u ∈ polyLabelBandSources A p x := by
  constructor
  · intro hu
    obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp hu
    obtain ⟨x, hx, band⟩ := List.mem_flatMap.mp hv
    refine ⟨x, Finset.mem_toList.mp hx, ?_⟩
    unfold polyLabelBandSources
    split_ifs at band ⊢
    · obtain rfl := List.mem_singleton.mp band
      exact List.mem_flatMap.mpr ⟨_, List.mem_singleton_self _, mapped⟩
    · exact (List.not_mem_nil band).elim
  · rintro ⟨x, hx, hu⟩
    unfold polyLabelBandSources at hu
    split_ifs at hu with below
    · obtain ⟨v, hv, mapped⟩ := List.mem_flatMap.mp hu
      exact List.mem_flatMap.mpr ⟨v, List.mem_flatMap.mpr
        ⟨x, Finset.mem_toList.mpr hx, by rw [dite_eq_left below]; exact hv⟩, mapped⟩
    · exact (List.not_mem_nil hu).elim

/-- Each label is the original label or one of its raw sources. The only
additional label generators are the parents of the selected transitions. -/
theorem mem_polySourceStep_labels {A : PacketTuple C s} {p : PacketPolynomial s}
    {R : PacketRequest m n k b} {x : Bool × PacketLabel m} :
    x ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).labels ↔
      (∃ y ∈ R.labels, x ∈ polyLabelSources A p y) ∨
        ∃ t ∈ R.transitions, x ∈ polyLabelSources A p (polyTransitionParent t) := by
  classical
  let L := polyTransitionClosure A p R
  have original (y : Bool × PacketLabel m) :
      y ∈ L.labels ↔ y ∈ R.labels ∨ ∃ t ∈ R.transitions, polyTransitionParent t = y := by
    change y ∈ R.labels ∪ polyTransitionLabels R ↔ _
    rw [Finset.mem_union, polyTransitionLabels, List.mem_toFinset, List.mem_map]
    all_goals rfl
  change x ∈ L.labels ∪ polySourceLabels A p L ↔ _
  have mapped (y : Bool × PacketLabel m) :
      x ∈ polyLabelSources A p y ↔
        x = y ∨ x ∈ (polyRawSourcePrefixes A y.1 p y.2.1 y.2.2).image
          fun β => (y.1, (⟨y.2.1, β⟩ : PacketLabel m)) := by
    simp only [polyLabelSources, List.mem_cons, List.mem_map, Finset.mem_image, Finset.mem_toList]
  constructor
  · intro hx
    have read : ∃ y ∈ L.labels, x ∈ polyLabelSources A p y := by
      rcases Finset.mem_union.mp hx with direct | raw
      · exact ⟨x, direct, List.mem_cons_self⟩
      · obtain ⟨y, hy, hxy⟩ := Finset.mem_biUnion.mp raw
        exact ⟨y, hy, (mapped y).mpr (Or.inr hxy)⟩
    obtain ⟨y, hy, hyx⟩ := read
    rcases (original y).mp hy with listed | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨y, listed, hyx⟩
    · exact Or.inr ⟨t, ht, hyx⟩
  · intro hx
    have read : ∃ y ∈ L.labels, x ∈ polyLabelSources A p y := by
      rcases hx with ⟨y, hy, hxy⟩ | ⟨t, ht, htx⟩
      · exact ⟨y, (original y).mpr (Or.inl hy), hxy⟩
      · exact ⟨_, (original _).mpr (Or.inr ⟨t, ht, rfl⟩), htx⟩
    obtain ⟨y, hy, hyx⟩ := read
    rcases (mapped y).mp hyx with rfl | raw
    · exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, raw⟩)

/-- Each use comes from its actual item, with the ownership of a selected
transition retained on its output and operand fringes. -/
theorem mem_polySourceStep_uses {A : PacketTuple C s} {p : PacketPolynomial s}
    {R : PacketRequest m n k b} {u : PacketDomainUse m} :
    u ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).domainUses ↔
      (∃ v ∈ R.domainUses, u ∈ polyUseSources A p v) ∨
        (∃ x ∈ R.labels, u ∈ polyLabelBandSources A p x) ∨
        ∃ t ∈ R.transitions, u ∈ polyTransitionItemUses A p t := by
  classical
  let L := polyTransitionClosure A p R
  have literal (v : PacketDomainUse m) :
      v ∈ L.domainUses ↔ v ∈ R.domainUses ∨
        ∃ t ∈ R.transitions, v ∈ polyTransitionFringeUses A p t := by
    change v ∈ R.domainUses ++ polyTransitionUses A p R ↔ _
    rw [List.mem_append, polyTransitionUses, List.mem_flatMap]
    all_goals rfl
  have listed (x : Bool × PacketLabel m) :
      x ∈ L.labels ↔ x ∈ R.labels ∨ ∃ t ∈ R.transitions, polyTransitionParent t = x := by
    change x ∈ R.labels ∪ polyTransitionLabels R ↔ _
    rw [Finset.mem_union, polyTransitionLabels, List.mem_toFinset, List.mem_map]
    all_goals rfl
  have projected :
      u ∈ polySourceDomainUses A p L.domainUses ↔
        ∃ v ∈ L.domainUses, u ∈ polySourceDomainUses A p [v] := by
    unfold polySourceDomainUses
    simp only [List.mem_flatMap, List.mem_singleton, exists_eq_left]
  change u ∈ L.domainUses ++ polySourceDomainUses A p L.domainUses ++
    polySourceDomainUses A p L.mainBandUses ++
      R.transitions.flatMap (polySourceTransitionUsesAt A p) ↔ _
  simp only [List.mem_append, List.mem_flatMap, polyTransitionItemUses,
    mem_mapped_band, projected]
  constructor
  · rintro (((old | ⟨v, hv, hmap⟩) | ⟨x, hx, hband⟩) | ⟨t, ht, hcut⟩)
    · rcases (literal u).mp old with ou | ⟨t, ht, fringe⟩
      · exact Or.inl ⟨u, ou, List.mem_cons_self⟩
      · exact Or.inr (Or.inr ⟨t, ht, Or.inl (Or.inl ⟨u, fringe, List.mem_cons_self⟩)⟩)
    · rcases (literal v).mp hv with ov | ⟨t, ht, fringe⟩
      · exact Or.inl ⟨v, ov, List.mem_cons_of_mem _ hmap⟩
      · exact Or.inr (Or.inr ⟨t, ht, Or.inl (Or.inl ⟨v, fringe, List.mem_cons_of_mem _ hmap⟩)⟩)
    · rcases (listed x).mp hx with ox | ⟨t, ht, rfl⟩
      · exact Or.inr (Or.inl ⟨x, ox, hband⟩)
      · exact Or.inr (Or.inr ⟨t, ht, Or.inl (Or.inr hband)⟩)
    · exact Or.inr (Or.inr ⟨t, ht, Or.inr hcut⟩)
  · rintro (⟨v, hv, huse⟩ | ⟨x, hx, hband⟩ | ⟨t, ht, (⟨v, hv, huse⟩ | hband) | hcut⟩)
    · rcases List.mem_cons.mp huse with rfl | hmap
      · exact Or.inl (Or.inl (Or.inl ((literal u).mpr (Or.inl hv))))
      · exact Or.inl (Or.inl (Or.inr ⟨v, (literal v).mpr (Or.inl hv), hmap⟩))
    · exact Or.inl (Or.inr ⟨x, (listed x).mpr (Or.inl hx), hband⟩)
    · rcases List.mem_cons.mp huse with rfl | hmap
      · exact Or.inl (Or.inl (Or.inl ((literal u).mpr (Or.inr ⟨t, ht, hv⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨v, (literal v).mpr (Or.inr ⟨t, ht, hv⟩), hmap⟩))
    · exact Or.inl (Or.inr ⟨_, (listed _).mpr (Or.inr ⟨t, ht, rfl⟩), hband⟩)
    · exact Or.inr ⟨t, ht, hcut⟩

#print axioms mem_polySourceStep_labels
#print axioms mem_polySourceStep_uses

end Hilbert16.PacketCalculus
