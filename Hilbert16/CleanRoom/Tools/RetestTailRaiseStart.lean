import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # Restriction to a later zero prefix of an actual tail -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {start next : Fin (m+1)} {V : LaterTailAtlas Tag F n b start}

/-- Increasing the tail's starting depth only restricts its valid labels. -/
theorem IsLaterTailLabel.of_laterStart (le : start.val ≤ next.val) {α : PacketLabel m}
    (h : IsLaterTailLabel next α) : IsLaterTailLabel start α :=
  ⟨le.trans h.1,fun j hj => h.2 j (hj.trans_le le)⟩

private def earlierPrefixZero (d : Fin (m+1)) (ν : Hilbert16.Retest.FlagExponent m) : Prop :=
  ∀ j : Fin m, j.val < d.val → exponentCoordinates m ν j = 0

/-- The later zero slice keeps every syntactic child and suppresses only
the terminal arrays with a nonzero coordinate before the new start. -/
def PacketTree.laterZeroSlice (T : PacketTree m n b) (next : Fin (m+1)) : PacketTree m n b where
  children := T.children
  children_left_finite := T.children_left_finite
  array := fun sign =>
    { coeff := fun e => if earlierPrefixZero next e then (T.array sign).coeff e else 0
      prefixLeftFinite := (T.array sign).prefixLeftFinite.mono (by
        intro e he
        change (if earlierPrefixZero next e then (T.array sign).coeff e else 0) ≠ 0 at he
        intro eq
        exact he (by simp [eq])) }
  absent_leaf := by
    intro sign ν j absent
    change (if earlierPrefixZero next (exponentOfCoordinates m ν) then
      (T.array sign).coeff (exponentOfCoordinates m ν) else 0) = 0
    rw [T.absent_leaf sign ν j absent]
    simp

private def zeroOrdinaryForTail (b : Space n) : OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private theorem earlierZero_of_label (ν : Space m) (h : IsLaterTailLabel next (PacketLabel.leaf m ν)) :
    earlierPrefixZero next (exponentOfCoordinates m ν) := by
  intro j hj
  rw [exponentCoordinates_ofCoordinates]
  exact h.2 j hj

/-- Restrict to a later zero prefix, retaining the actual raw functions,
all of their domains and every valid ordinary representative. -/
def LaterTailAtlas.raiseStart (V : LaterTailAtlas Tag F n b start) (next : Fin (m+1))
    (le : start.val ≤ next.val) : LaterTailAtlas Tag F n b next where
  tree := V.tree.laterZeroSlice next
  raw := V.raw
  raw_independent := fun sign α h => V.raw_independent sign α (IsLaterTailLabel.of_laterStart le h)
  earlier_zero := by
    intro sign ν hn j hj
    have hz : earlierPrefixZero next ν := by
      by_contra ht
      exact hn (by change (if earlierPrefixZero next ν then (V.tree.array sign).coeff ν else 0) = 0; rw [if_neg ht])
    exact hz j hj
  coefficient := fun sign ν =>
    if h : earlierPrefixZero next (exponentOfCoordinates m ν) then
      ordinaryCoefficientRewrite (by change (V.tree.array sign).coeff _ = (if _ then _ else _); rw [if_pos h])
        (V.coefficient sign ν)
    else ordinaryCoefficientRewrite (by change (0 : ComplexOrdinaryGerm b) = (if earlierPrefixZero next (exponentOfCoordinates m ν) then (V.tree.array sign).coeff (exponentOfCoordinates m ν) else 0); rw [if_neg h]) (zeroOrdinaryForTail b)
  terminal_identity := by
    intro sign ν r x htail hx ho
    have h := earlierZero_of_label ν htail
    rw [dif_pos h] at ho ⊢
    exact V.terminal_identity sign ν r x (IsLaterTailLabel.of_laterStart le htail) hx ho
  absent_raw := fun sign j α a htail => V.absent_raw sign j α a (IsLaterTailLabel.of_laterStart le htail)

/-- The retained leaves of the later zero slice have the identical
ordinary coefficient germ. -/
theorem LaterTailAtlas.raiseStart_coefficient (V : LaterTailAtlas Tag F n b start)
    (next : Fin (m+1)) (le : start.val ≤ next.val) (sign : Bool) (ν : Space m)
    (h : IsLaterTailLabel next (PacketLabel.leaf m ν)) :
    ((V.raiseStart next le).tree.array sign).coeff (exponentOfCoordinates m ν) =
      (V.tree.array sign).coeff (exponentOfCoordinates m ν) := by
  change (if earlierPrefixZero next (exponentOfCoordinates m ν) then
    (V.tree.array sign).coeff (exponentOfCoordinates m ν) else 0) = _
  rw [if_pos (earlierZero_of_label ν h)]

#print axioms LaterTailAtlas.raiseStart
#print axioms LaterTailAtlas.raiseStart_coefficient

end Hilbert16.Blueprint
