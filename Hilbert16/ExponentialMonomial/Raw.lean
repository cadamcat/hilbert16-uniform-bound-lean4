import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Retest.MonomialShift
import Hilbert16.PacketCalculus.LateralMonomial
/-!
# Raw functions of the leading exponential monomial

The root is the actual first-band monomial. Each proper on-path prefix is
the own-band tail with earlier exponents set to zero, and every other label
is a constant. Constants do not depend on discarded free coordinates.
Source: 04-calculus.tex:95–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Classical
open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Read a full-length label as an exponent tuple. -/
def castLeaf (α : PacketLabel m) (h : α.1.val = m) : Space m :=
  fun i => α.2 (Fin.cast h.symm i)

/-- The exponent with coordinates before `j` cleared. -/
def tailExponent (γ : Space m) (j : Fin m) : Space m :=
  fun i => if i < j then 0 else γ i

theorem tailExponent_earlier (γ : Space m) (j : Fin m) :
    ∀ i, i < j → tailExponent γ j i = 0 := by
  intro i hi
  simp [tailExponent, hi]

theorem tailExponent_root (γ : Space m) (j : Fin m) (hj : j.val = 0) :
    tailExponent γ j = γ := by
  funext i
  have hlt : ¬ i < j := by
    intro hi
    have hval : i.val < j.val := (Fin.lt_def).mp hi
    rw [hj] at hval
    exact Nat.not_lt_zero _ hval
  simp [tailExponent, hlt]

/-- A length strictly between the root and the leaf determines a band. -/
def labelBand (α : PacketLabel m) (hm : α.1.val ≠ m) : Fin m :=
  ⟨α.1.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ α.1.isLt) hm⟩

/-- The whole label reproduces the displayed monomial. A packet label has
length at most `m`, so each coordinate index lands in `Fin m`. -/
def labelAgrees (γ : Space m) (α : PacketLabel m) : Prop :=
  ∀ i : Fin α.1.val,
    α.2 i = γ ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ α.1.isLt)⟩

theorem castLeaf_leaf (ν : Space m) :
    castLeaf (PacketLabel.leaf m ν) rfl = ν := by
  funext i
  simp [castLeaf, PacketLabel.leaf]

end Hilbert16.ExponentialMonomial
