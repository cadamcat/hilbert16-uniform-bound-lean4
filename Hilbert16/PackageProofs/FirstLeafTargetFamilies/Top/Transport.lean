import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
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

theorem terminal_isolation_value_eq {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (sign : Bool) (z : ℂ) : I.value sign z = I'.value sign z := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  exact congrArg (fun J => J.value sign z) (eq_of_heq hI)

theorem terminal_isolation_coupledInterior_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (z : ℂ) (first : Fin m)
    (hz : z ∈ coupledInterior I'.next.test.geometry true first p) :
    z ∈ coupledInterior I.next.test.geometry true first p := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  have h_eq : I = I' := eq_of_heq hI
  rw [h_eq]
  exact hz

theorem terminal_isolation_terminalCoupledDomain_mem {D : PacketData C}
    {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}
    {G G' : SelectedCoupledPrefix D.pathSupply p ell} (hG : G = G')
    {e : EarlierTerminalZero G a} {e' : EarlierTerminalZero G' a}
    {I : TerminalIsolation G a last e} {I' : TerminalIsolation G' a last e'}
    (hI : HEq I I') (z : ℂ)
    (hz : z ∈ terminalCoupledDomain I'.narrowing.geometry true p) :
    z ∈ terminalCoupledDomain I.narrowing.geometry true p := by
  cases hG
  have he : e = e' := Subsingleton.elim e e'
  cases he
  have h_eq : I = I' := eq_of_heq hI
  rw [h_eq]
  exact hz

theorem samePacketPath_input_eq {R R' : PacketRequest m n k b}
    (T : PacketTest F n b R) (U : PacketTest F n b R')
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
