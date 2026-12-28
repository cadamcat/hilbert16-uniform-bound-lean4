import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MonomialProducts
/-! # Current monomials named by earlier scalar stores -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ}

namespace PacketFormula

/-- Recognize a monomial, including a product of earlier named
monomials. Each index is looked up before writing the new slot.
Source: `05-elimination.tex:264–269,283–293,452–461`. -/
def pureExponent (known : ℕ → Option (Space m)) : PacketFormula d n m k → Option (Space m)
  | .base i => known i.val
  | .monomial γ => some γ
  | .mul f g => do
      let γ ← f.pureExponent known
      let ν ← g.pureExponent known
      return γ + ν
  | _ => none

/-- Replace a known monomial slot by its exact current exponent
before collecting the exponents in each term. Analytic arguments
and independent jets have their own arithmetic boundaries. -/
def expose (known : ℕ → Option (Space m)) : PacketFormula d n m k → PacketFormula d n m k
  | .base i => match known i.val with | some γ => .monomial γ | none => .base i
  | .add f g => .add (f.expose known) (g.expose known)
  | .mul f g => .mul (f.expose known) (g.expose known)
  | .deriv i f => .deriv i (f.expose known)
  | .freeDeriv i f => .freeDeriv i (f.expose known)
  | .analytic s G O fs => .analytic s G O (fun i => (fs i).expose known)
  | f => f

end PacketFormula

namespace Factors

/-- Slot indices persist through substitution. The scale inputs
of a stored monomial are read at the current background, never at
a frozen anchor. Source: `05-elimination.tex:48–58,419–423`. -/
def remember (known : ℕ → Option (Space m)) : Instruction → ℕ → Option (Space m)
  | .absorb (count := d) (m := M) f =>
      if h : M = m then
        Function.update known d
          ((f.map id id id (fun γ => γ ∘ Fin.cast h.symm)).pureExponent known)
      else known
  | _ => known

def named (m : ℕ) (ps : List Instruction) : ℕ → Option (Space m) :=
  ps.foldl remember (fun _ => none)

theorem named_append (ps qs : List Instruction) :
    named m (ps ++ qs) = qs.foldl remember (named m ps) := by
  simp only [named,List.foldl_append]

theorem named_monomial (ps : List Instruction) (γ : Space m) :
    named m (ps ++ [.absorb (.monomial γ : PacketFormula d n m k)]) d = some γ := by
  simp [named_append,remember,PacketFormula.map,PacketFormula.pureExponent]

end Factors

def PacketFormula.exposed (ps : List Instruction) (f : PacketFormula d n m k) :=
  f.expose (Factors.named m ps)

#print axioms Factors.named_monomial

end Hilbert16.CleanRoom
