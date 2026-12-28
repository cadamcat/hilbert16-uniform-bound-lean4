import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Sum of packet coefficient trees

A finite sum keeps every child that either summand keeps, and adds the
terminal germs. An absent child of both summands stays an absent leaf.
Source: `04-calculus.tex:184–196,245–277`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint

variable {m n : ℕ} {b : Space n}

/-- The raw tree of a sum. Children are the union, and terminal germs add. -/
def sumPacketTree (T1 T2 : PacketTree m n b) : PacketTree m n b where
  children := fun sign j α => T1.children sign j α ∪ T2.children sign j α
  children_left_finite := by
    intro sign j α M
    rw [Set.union_inter_distrib_right]
    exact Set.Finite.union
      (T1.children_left_finite sign j α M)
      (T2.children_left_finite sign j α M)
  array := fun sign => T1.array sign + T2.array sign
  absent_leaf := by
    intro sign ν j hmiss
    have h1 : ν j ∉ T1.children sign j (PacketLabel.takePrefix ν j) :=
      fun h => hmiss (Or.inl h)
    have h2 : ν j ∉ T2.children sign j (PacketLabel.takePrefix ν j) :=
      fun h => hmiss (Or.inr h)
    rw [Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply,
      T1.absent_leaf sign ν j h1, T2.absent_leaf sign ν j h2, add_zero]

/-- Terminal germs of a sum are the sums of the terminal germs. -/
theorem sumPacketTree_coeff (T1 T2 : PacketTree m n b) (sign : Bool)
    (ν : Hilbert16.Retest.FlagExponent m) :
    ((sumPacketTree T1 T2).array sign).coeff ν =
      (T1.array sign).coeff ν + (T2.array sign).coeff ν := by
  rw [sumPacketTree, Hilbert16.Retest.CoefficientArray.coeff_add, Pi.add_apply]

/-- A common cutoff truncates the sum at the union of the two child sets.
Source: `04-calculus.tex:184–196,291–312`. -/
def sumPrefixTruncation {T1 T2 : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} (P1 : PrefixTruncation T1 sign j α M)
    (P2 : PrefixTruncation T2 sign j α M) (hcut : P1.cutoff = P2.cutoff) :
    PrefixTruncation (sumPacketTree T1 T2) sign j α M where
  cutoff := P1.cutoff
  deeper := P1.deeper
  terms := P1.terms ∪ P2.terms
  exact_terms := by
    intro a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha1 | ha2
      · rcases (P1.exact_terms a).mp ha1 with ⟨hchild, hlt⟩
        exact ⟨Or.inl hchild, hlt⟩
      · rcases (P2.exact_terms a).mp ha2 with ⟨hchild, hlt⟩
        exact ⟨Or.inr hchild, hcut.symm ▸ hlt⟩
    · rintro ⟨hchild, hlt⟩
      rcases hchild with hchild | hchild
      · exact Finset.mem_union.mpr (Or.inl ((P1.exact_terms a).mpr ⟨hchild, hlt⟩))
      · have hlt2 : a < P2.cutoff := by
          rw [← hcut]
          exact hlt
        exact Finset.mem_union.mpr (Or.inr ((P2.exact_terms a).mpr ⟨hchild, hlt2⟩))

#print axioms sumPacketTree_coeff
#print axioms sumPrefixTruncation

end Hilbert16.PacketDesign
