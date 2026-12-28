import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.FactorRequest
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeEvaluation
/-! # Common open domains of the selected derivative operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set
open Hilbert16.Blueprint Hilbert16.LocalElimination
open Hilbert16.RetestCompatibility.DerivativePassive.FreeSymbols

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {R W : PacketRequest m n k b} {t : PacketTest F n b W}
  (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k)) (E : PacketEvaluation C t)

/-- Use the actual domains of the finite list, including at a label
absent from the request. Coverage will be asserted only at the
requested labels and uses. Source: `04-calculus.tex:95–109,223–241,
245–268,356–402`. -/
def factorDomain (s : Bool) (α : PacketLabel m) : Set ℂ :=
  {z | ∀ a ∈ derivativeAtoms C law i s α, z ∈ a.domain E}

private theorem factor_open (s : Bool) (d : Fin (m+1)) (v : RawKey d) :
    IsOpen ((factorAtom C s d v).domain E) := by
  rcases v with ⟨_|l,α⟩
  · exact E.domain_open s ⟨d,α⟩
  · exact E.backgroundRawDomain_open l s ⟨d,α⟩

private theorem current_open (s : Bool) (d : Fin (m+1)) (a : PacketAtom C)
    (ha : a ∈ bandAtoms C s d) : IsOpen (a.domain E) := by
  unfold bandAtoms at ha
  split at ha
  · rename_i h
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> exact free_bandRoom_domain_isOpen (t.geometry.room s ⟨d.val,h⟩)
  · contradiction

theorem factorDomain_open (s : Bool) (α : PacketLabel m) :
    IsOpen (factorDomain law i E s α) := by
  classical
  let atoms := derivativeAtoms C law i s α
  have all (a : PacketAtom C) (ha : a ∈ atoms) : IsOpen (a.domain E) := by
    rcases List.mem_append.mp ha with f | c
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp f
      exact factor_open E s α.1 v
    · exact current_open E s α.1 a c
  have eq : factorDomain law i E s α = ⋂ a : atoms.toFinset, a.val.domain E := by
    ext z
    simp only [factorDomain,mem_setOf_eq,mem_iInter,Subtype.forall,List.mem_toFinset,atoms]
  rw [eq]
  exact isOpen_iInter_of_finite fun a => all a.val (List.mem_toFinset.mp a.property)

/-- The selected occurrence supplies the main or background factor
on the owning band at the covered point.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–268,356–402. -/
theorem requested_factor (paid : (factorRequest C law i R).Refines W)
    (s : Bool) (α : PacketLabel m) (ha : (s,α) ∈ requestedLabels R)
    (v : RawKey α.1) (hv : v ∈ derivativeKeys C law i s α)
    (j : Fin m) (owner : j.val = α.1.val ∨ α.1.val = m)
    {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z)
    (hz : z ∈ (t.geometry.room s j).belowSide) :
    z ∈ (factorAtom C s α.1 v).domain E := by
  have req := factorUse_mem C law i paid s α ha v hv j owner
  have guard : (factorUse s α.1 v j).Owned := owner.imp_right Or.inr
  rcases v with ⟨_|l,β⟩
  · exact cover.1 s ⟨α.1, β⟩ (Or.inr ⟨_, req, rfl, rfl, rfl, guard, hz⟩)
  · exact cover.2 _ req l rfl guard hz

/-- At a nonterminal label the requested owning band covers all
factors and the current room. At a terminal label the factors
are available over each owner. Source: `04-calculus.tex:95–109,
128–133,245–268`. -/
theorem requested_factorDomain (paid : (factorRequest C law i R).Refines W)
    (s : Bool) (α : PacketLabel m) (ha : (s,α) ∈ requestedLabels R)
    (j : Fin m) (owner : j.val = α.1.val ∨ α.1.val = m)
    {z : ℂ} (cover : t.CoverAt E.domain E.backgroundRawDomain z)
    (hz : z ∈ (t.geometry.room s j).belowSide) : z ∈ factorDomain law i E s α := by
  intro a h
  rcases List.mem_append.mp h with f | c
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp f
    exact requested_factor law i E paid s α ha v hv j owner cover hz
  · unfold bandAtoms at c
    split at c
    · rename_i hd
      have eq : (⟨α.1.val,hd⟩ : Fin m) = j :=
        Fin.ext (owner.resolve_right hd.ne).symm
      obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp c
      simp only [List.mem_cons,List.not_mem_nil,or_false,eq] at hl
      rcases hl with rfl | rfl <;> exact hz.1
    · contradiction

#print axioms factorDomain_open
#print axioms requested_factorDomain

end Hilbert16.CleanRoom.Calculation
