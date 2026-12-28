import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketDesign.CentralArithmetic
import Hilbert16.PacketDesign.SumTree
import Hilbert16.Retest.FormalArray
/-!
# Atlas of a sum of two packet realizations

The raw function at each label is the sum of the two raw functions, on the
intersection of their rooms, and the terminal germs add. A child absent from
both trees stays zero.
Source: `04-calculus.tex:184–196,245–277`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Sum of two holomorphic ordinary-coefficient representatives. -/
def ordinaryCoefficientAdd {c1 c2 : ComplexOrdinaryGerm b}
    (C1 : OrdinaryCoefficient n b c1) (C2 : OrdinaryCoefficient n b c2) :
    OrdinaryCoefficient n b (c1 + c2) where
  domain := C1.domain ∩ C2.domain
  domain_open := C1.domain_open.inter C2.domain_open
  contains_germ := ⟨C1.contains_germ, C2.contains_germ⟩
  value := fun x => C1.value x + C2.value x
  analytic := (C1.analytic.mono inter_subset_left).add
    (C2.analytic.mono inter_subset_right)
  coefficient_germ := by
    change ((fun t : Space n => C1.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) +
      ((fun t : Space n => C2.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) = _
    rw [C1.coefficient_germ, C2.coefficient_germ]
    rfl

/-- The packet atlas of a sum. Tags stay the tags of the first summand. -/
def sumPacketAtlas (A1 A2 : PacketAtlas Tag F n b) : PacketAtlas Tag F n b where
  tree := sumPacketTree A1.tree A2.tree
  raw := fun sign α => sumLifted (A1.raw sign α) (A2.raw sign α)
  raw_independent := fun sign α =>
    sumLifted_independentBefore (A1.raw_independent sign α) (A2.raw_independent sign α)
  central := sumLifted A1.central A2.central
  central_holomorphic := fun r =>
    (A1.central_holomorphic r.left).mono inter_subset_left |>.add
      ((A2.central_holomorphic r.right).mono inter_subset_right)
  root_coverage := by
    intro sign r x hx
    obtain ⟨s1⟩ := A1.root_coverage sign r.left x hx.1
    obtain ⟨s2⟩ := A2.root_coverage sign r.right x hx.2
    refine ⟨{
      representative := ⟨s1.representative, s2.representative, ?_⟩
      contains := ⟨s1.contains, s2.contains⟩
      same_lift := ?_ }⟩
    · rw [s1.same_lift, s2.same_lift, r.tag_eq]
    · exact s1.same_lift
  root_identity := by
    intro sign lift x r s
    have h1 := A1.root_identity sign lift x
      { representative := r.representative.left
        contains := r.contains.1
        same_lift := r.same_lift }
      { representative := s.representative.left
        contains := s.contains.1
        same_lift := s.same_lift }
    have h2tag : (A2.raw sign (PacketLabel.root m)).tag r.representative.right = lift :=
      r.representative.tag_eq.symm.trans r.same_lift
    have h2cent : A2.central.tag s.representative.right = lift :=
      s.representative.tag_eq.symm.trans s.same_lift
    have h2 := A2.root_identity sign lift x
      { representative := r.representative.right
        contains := r.contains.2
        same_lift := h2tag }
      { representative := s.representative.right
        contains := s.contains.2
        same_lift := h2cent }
    change (A1.raw sign (PacketLabel.root m)).value r.representative.left x +
      (A2.raw sign (PacketLabel.root m)).value r.representative.right x =
      A1.central.value s.representative.left x +
        A2.central.value s.representative.right x
    unfold RepresentativeAt.value at h1 h2
    rw [h1, h2]
  coefficient := fun sign ν =>
    Hilbert16.PacketCalculus.ordinaryCoefficientRewrite
      (sumPacketTree_coeff A1.tree A2.tree sign (exponentOfCoordinates m ν)).symm
      (ordinaryCoefficientAdd (A1.coefficient sign ν) (A2.coefficient sign ν))
  terminal_identity := by
    intro sign ν r x hx hord
    have h1 := A1.terminal_identity sign ν r.left x hx.1 hord.1
    have h2 := A2.terminal_identity sign ν r.right x hx.2 hord.2
    change (A1.raw sign (PacketLabel.leaf m ν)).value r.left x +
      (A2.raw sign (PacketLabel.leaf m ν)).value r.right x =
      (A1.coefficient sign ν).value (fun j => x (Fin.castAdd k j)) +
        (A2.coefficient sign ν).value (fun j => x (Fin.castAdd k j))
    rw [h1, h2]
  absent_raw := by
    intro sign j α a hmiss r x hx
    have h1 : a ∉ A1.tree.children sign j α := fun h => hmiss (Or.inl h)
    have h2 : a ∉ A2.tree.children sign j α := fun h => hmiss (Or.inr h)
    have z1 := A1.absent_raw sign j α a h1 r.left x hx.1
    have z2 := A2.absent_raw sign j α a h2 r.right x hx.2
    change (A1.raw sign (PacketLabel.child j α a)).value r.left x +
      (A2.raw sign (PacketLabel.child j α a)).value r.right x = 0
    rw [z1, z2, add_zero]

#print axioms sumPacketAtlas
#print axioms ordinaryCoefficientAdd

end Hilbert16.PacketDesign
