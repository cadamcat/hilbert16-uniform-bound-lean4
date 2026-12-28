import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Formal coefficients on complete raw product fibers

The finite convolution can be summed over all reachable raw leaf pairs.
Terms with vanishing ordinary germs contribute zero without removing their
raw branches from the coefficient construction.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {b : Space n}

theorem rawProductIndex_mem (A B : RawCoefficientFamily Tag m n k b) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) (p : RawProductIndex A B sign d μ) :
    p.val ∈ rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ :=
  (finite_rawPrefixProductFiber A.tree B.tree sign (Nat.le_of_lt_succ d.isLt) μ).mem_toFinset.mp
    p.property

theorem exponentOfCoordinates_add (α β : Space m) :
    exponentOfCoordinates m (α + β) = exponentOfCoordinates m α + exponentOfCoordinates m β := by
  apply (exponentCoordinateEquiv m).symm.injective
  change exponentCoordinates m (exponentOfCoordinates m (α + β)) =
    exponentCoordinates m (exponentOfCoordinates m α + exponentOfCoordinates m β)
  funext i
  simp only [exponentCoordinates_ofCoordinates, coordinates_add, Pi.add_apply]

/-- The full raw fiber computes precisely the existing formal product.
It includes raw zero subtrees and permits negative exponent coordinates.
Source: 04-calculus.tex:245–268,280–313. -/
theorem rawProduct_leaf_coefficient (A B : RawCoefficientFamily Tag m n k b)
    (sign : Bool) (ν : Space m) :
    ((A.tree.array sign) * (B.tree.array sign)).coeff (exponentOfCoordinates m ν) =
      ∑ p : RawProductIndex A B sign (Fin.last m) ν,
        (A.tree.array sign).coeff (exponentOfCoordinates m p.val.1) *
          (B.tree.array sign).coeff (exponentOfCoordinates m p.val.2) := by
  classical
  rw [CoefficientArray.coeff_mul]
  have hraw := Finset.sum_coe_sort (rawProductFiberFinset A B sign (Fin.last m) ν)
    (fun p : Space m × Space m =>
      (A.tree.array sign).coeff (exponentOfCoordinates m p.1) *
        (B.tree.array sign).coeff (exponentOfCoordinates m p.2))
  refine Eq.trans ?_ hraw.symm
  apply Finset.sum_bij_ne_zero
    (fun p _ _ => (exponentCoordinates m p.1, exponentCoordinates m p.2))
  · intro p hp _
    obtain ⟨hleft, hright, hsum⟩ := Finset.mem_antidiagonal.mp hp
    apply (finite_rawPrefixProductFiber A.tree B.tree sign le_rfl ν).mem_toFinset.mpr
    refine ⟨nonzero_leaf_reachable A.tree sign p.1 hleft,
      nonzero_leaf_reachable B.tree sign p.2 hright, ?_⟩
    funext i
    have h := congrFun (congrArg (exponentCoordinates m) hsum) i
    simpa only [coordinates_add, exponentCoordinates_ofCoordinates, Pi.add_apply] using h
  · intro p hp hpn q hq hqn heq
    apply Prod.ext
    · exact (exponentCoordinateEquiv m).symm.injective (congrArg Prod.fst heq)
    · exact (exponentCoordinateEquiv m).symm.injective (congrArg Prod.snd heq)
  · intro p hp hpn
    have hp' := (finite_rawPrefixProductFiber A.tree B.tree sign le_rfl ν).mem_toFinset.mp hp
    refine ⟨(exponentOfCoordinates m p.1, exponentOfCoordinates m p.2), ?_, hpn, ?_⟩
    · apply Finset.mem_antidiagonal.mpr
      refine ⟨left_ne_zero_of_mul hpn, right_ne_zero_of_mul hpn, ?_⟩
      rw [← exponentOfCoordinates_add, hp'.2.2]
    · exact Prod.ext (exponentCoordinates_ofCoordinates m p.1)
        (exponentCoordinates_ofCoordinates m p.2)
  · intro p hp hpn
    simp only [exponentOfCoordinates_coordinates]

end Hilbert16.PacketCalculus

#print axioms Hilbert16.PacketCalculus.exponentOfCoordinates_add
#print axioms Hilbert16.PacketCalculus.rawProduct_leaf_coefficient
