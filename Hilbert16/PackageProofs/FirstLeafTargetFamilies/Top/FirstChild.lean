import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildIdentity
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.Retest.PrefixSupport
/-!
# The first child in a finite paired request

The selected exponent and the finitely many preceding children have a
least element. Neither original lateral tree has an earlier child below
it. Consequently the actual transition at that child has an empty earlier
sum, independently of the particular truncation chosen by its bounds.
Source: 03-separation.tex:1065–1102,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The least selected or preceding child in the paired finite request. -/
def leafFirstChild (C : PacketCore Tag F n b) (ν : Hilbert16.Retest.FlagExponent m)
    (p : Fin m) : ℝ := by
  classical
  let choices := insert (exponentCoordinates m ν p)
    (earlierChildSet_finite C p (exponentCoordinates m ν) (exponentCoordinates m ν p)).toFinset
  exact choices.min' (Finset.insert_nonempty _ _)

/-- The least child is among the original finite child demands. -/
theorem leafFirstChild_mem (C : PacketCore Tag F n b) (ν : Hilbert16.Retest.FlagExponent m)
    (p : Fin m) :
    leafFirstChild C ν p = exponentCoordinates m ν p ∨
      leafFirstChild C ν p ∈ earlierChildSet C p
        (exponentCoordinates m ν) (exponentCoordinates m ν p) := by
  classical
  have h := Finset.min'_mem (insert (exponentCoordinates m ν p)
    (earlierChildSet_finite C p (exponentCoordinates m ν) (exponentCoordinates m ν p)).toFinset)
    (Finset.insert_nonempty _ _)
  simpa only [leafFirstChild, Finset.mem_insert, Set.Finite.mem_toFinset] using h

/-- The selected child bounds this first finite child from above. -/
theorem leafFirstChild_le_selected (C : PacketCore Tag F n b)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) :
    leafFirstChild C ν p ≤ exponentCoordinates m ν p := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

/-- No original child on either side precedes the first finite child. -/
theorem leafFirstChild_no_earlier (C : PacketCore Tag F n b)
    (ν : Hilbert16.Retest.FlagExponent m) (p : Fin m) :
    earlierChildSet C p (exponentCoordinates m ν) (leafFirstChild C ν p) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hlt : t < leafFirstChild C ν p := ht.2
  have hselected : t < exponentCoordinates m ν p :=
    hlt.trans_le (leafFirstChild_le_selected C ν p)
  have hmem : t ∈ (earlierChildSet_finite C p (exponentCoordinates m ν)
      (exponentCoordinates m ν p)).toFinset := by
    simpa only [Set.Finite.mem_toFinset] using
      (show t ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p)
        from ⟨ht.1, hselected⟩)
  have hmin : leafFirstChild C ν p ≤ t :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem hmem)
  exact (not_lt.mpr hmin) hlt

/-- Every actual transition at the first child's budget has no earlier
terms on either side, with its original cutoff retained. -/
theorem leaf_first_child_earlier_filter_empty (C : PacketCore Tag F n b)
    (ν : Hilbert16.Retest.FlagExponent m) (sign : Bool) (p : Fin m)
    (U : PrefixTruncation C.tree sign p (prefixCoefficients (exponentCoordinates m ν) p)
      (leafChildTransition (exponentCoordinates m ν) sign p (leafFirstChild C ν p)).budget) :
    U.terms.filter (· < leafFirstChild C ν p) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hterm, hlt⟩ := Finset.mem_filter.mp ht
  have hchild := ((U.exact_terms t).mp hterm).1
  have hpaired : t ∈ C.tree.children true p (prefixCoefficients (exponentCoordinates m ν) p) ∪
      C.tree.children false p (prefixCoefficients (exponentCoordinates m ν) p) := by
    cases sign
    · exact Or.inr hchild
    · exact Or.inl hchild
  have hearlier : t ∈ earlierChildSet C p (exponentCoordinates m ν) (leafFirstChild C ν p) :=
    ⟨hpaired, hlt⟩
  rw [leafFirstChild_no_earlier C ν p] at hearlier
  exact hearlier

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
