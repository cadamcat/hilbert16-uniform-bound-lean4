import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
/-!
# Equalities of terminal isolation data

Equality of selected prefixes and heterogeneous equality of isolations
preserve their actual values, tests and domains.
Source: 03-separation.tex:1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem terminal_isolation_next_eq {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') : I.next = I'.next := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  exact congrArg TerminalIsolation.next (eq_of_heq hI)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
