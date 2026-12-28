import Hilbert16.AnalyticOperations.FormalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.RegularPacketOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A successive-prefix tree for analytic substitution coefficients -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set

private def supportChildren : {m : ℕ} → Set (Retest.FlagExponent m) →
    (j : Fin m) → Space j.val → Set ℝ
  | 0, _, j, _ => Fin.elim0 j
  | _ + 1, S, ⟨0, _⟩, _ => Retest.headSupport S
  | _ + 1, S, ⟨j + 1, h⟩, α =>
    supportChildren (Retest.tailSupport S (α 0)) ⟨j, by omega⟩ (Fin.tail α)

private theorem supportChildren_finite {m : ℕ} {S : Set (Retest.FlagExponent m)}
    (hS : Retest.PrefixLeftFinite S) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (supportChildren S j α ∩ Iic M).Finite := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => exact hS.1 M
    | succ j => exact ih (hS.2 (α 0)) ⟨j, by omega⟩ (Fin.tail α)

private theorem mem_supportChildren {m : ℕ} {S : Set (Retest.FlagExponent m)}
    (ν : Space m) (hν : exponentOfCoordinates m ν ∈ S) (j : Fin m) :
    ν j ∈ supportChildren S j (PacketLabel.takePrefix ν j) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rcases j with ⟨j, hj⟩
    cases j with
    | zero => exact ⟨exponentOfCoordinates (m + 1) ν, hν, rfl⟩
    | succ j =>
      change (Fin.tail ν) ⟨j, by omega⟩ ∈ supportChildren
        (Retest.tailSupport S (ν 0)) ⟨j, by omega⟩
        (PacketLabel.takePrefix (Fin.tail ν) ⟨j, by omega⟩)
      exact ih (Fin.tail ν) hν ⟨j, by omega⟩

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s}
  {B : ∀ i, PositivePacketEstimates (A.core i)}

/-- The analytic coefficient support gives a left-finite child set at
every fixed prefix. The zero child is retained even for a zero subtree. -/
def analyticPacketTree (H : RegularPacketOperation A B) : PacketTree m n b where
  children sign j α :=
    supportChildren (Function.support (analyticFormalArray H sign).coeff) j α ∪ {0}
  children_left_finite sign j α M := by
    rw [union_inter_distrib_right]
    exact (supportChildren_finite (analyticFormalArray H sign).prefixLeftFinite j α M).union
      ((finite_singleton 0).subset inter_subset_left)
  array := analyticFormalArray H
  absent_leaf sign ν j ha := by
    by_contra hν
    exact ha (Or.inl (mem_supportChildren ν hν j))

/-- The tree retains the exact analytic coefficient array. -/
theorem analyticPacketTree_array (H : RegularPacketOperation A B) :
    (analyticPacketTree H).array = analyticFormalArray H := rfl

/-- Every zero-prefix transition has an actual zero child, independently
of whether its terminal coefficient germ vanishes. -/
theorem analyticPacketTree_zero_child (H : RegularPacketOperation A B)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    0 ∈ (analyticPacketTree H).children sign j α := Or.inr rfl

/-- Strict-positive substitution makes the constructed tree positive. -/
theorem analyticPacketTree_positive (H : RegularPacketOperation A B) :
    (analyticPacketTree H).array.IsPositive := analyticFormalArray_positive H

end Hilbert16.AnalyticOperations
