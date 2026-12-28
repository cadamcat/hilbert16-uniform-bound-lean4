import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Packet coefficient trees

Raw child supports are fixed before a truncation request. Their terminal
coefficients are actual analytic germs, with separate lateral arrays.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- A prefix includes its length, from the root through the terminal level. -/
abbrev PacketLabel (m : ℕ) := (j : Fin (m + 1)) × Space j.val

namespace PacketLabel

def root (m : ℕ) : PacketLabel m := ⟨0, Fin.elim0⟩

def leaf (m : ℕ) (ν : Space m) : PacketLabel m := ⟨Fin.last m, ν⟩

def takePrefix {m : ℕ} (ν : Space m) (j : Fin m) : Space j.val :=
  fun i => ν ⟨i.val, lt_trans i.isLt j.isLt⟩

def child {m : ℕ} (j : Fin m) (α : Space j.val) (a : ℝ) : PacketLabel m :=
  ⟨⟨j.val + 1, by omega⟩, Fin.snoc α a⟩

/-- The exponent tuple of a terminal label. -/
def terminalExponent {m : ℕ} (α : PacketLabel m) (h : α.1 = Fin.last m) : Space m :=
  fun i => α.2 ⟨i.val, by rw [h]; exact i.isLt⟩

end PacketLabel

/-- The formal arrays use the analytic-germ subring, so zero means a zero germ.
Source: 03-separation.tex:66–76,214–220; 04-calculus.tex:245–277. -/
abbrev PairedArray (m n : ℕ) (b : Space n) :=
  Bool → Retest.CoefficientArray m (ComplexOrdinaryGerm b)

def PairedArray.IsZero {m n : ℕ} {b : Space n} (A : PairedArray m n b) : Prop :=
  ∀ sign ν, (A sign).coeff ν = 0

def PairedArray.IsPositive {m n : ℕ} {b : Space n} (A : PairedArray m n b) : Prop :=
  ∀ sign ν, ν < 0 → (A sign).coeff ν = 0

/-- The complete raw tree can include children whose whole terminal subtree
vanishes. Such children are retained as actual realizations, not discarded.
Source: 03-separation.tex:62–76,238–253. -/
structure PacketTree (m n : ℕ) (b : Space n) where
  children : Bool → (j : Fin m) → Space j.val → Set ℝ
  children_left_finite : ∀ sign j α M, (children sign j α ∩ Set.Iic M).Finite
  array : PairedArray m n b
  absent_leaf : ∀ sign (ν : Space m) (j : Fin m),
    ν j ∉ children sign j (PacketLabel.takePrefix ν j) →
      (array sign).coeff (exponentOfCoordinates m ν) = 0

/-- A fixed finite truncation at a prefix, with the exact child set retained. -/
structure PrefixTruncation {m n : ℕ} {b : Space n} (T : PacketTree m n b)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) where
  cutoff : ℝ
  deeper : M < cutoff
  terms : Finset ℝ
  exact_terms : ∀ a : ℝ, a ∈ terms ↔ a ∈ T.children sign j α ∧ a < cutoff

end Hilbert16.Blueprint
