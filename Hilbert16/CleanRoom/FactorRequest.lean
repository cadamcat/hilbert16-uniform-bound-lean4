import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.LocalElimination.TestLaws
/-! # Finite preparation of the derivative operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

def requestedLabels (R : PacketRequest m n k b) : List (Bool × PacketLabel m) :=
  R.labels.toList ++ R.domainUses.map (fun u => (u.sign,u.label))

def factorUse (s : Bool) (d : Fin (m+1)) (v : RawKey d) (j : Fin m) : PacketDomainUse m :=
  ⟨s,⟨d,v.2⟩,v.1,j,.band⟩

def owners (d : Fin (m+1)) : List (Fin m) :=
  (Finset.univ : Finset (Fin m)).toList.filter fun j => j.val = d.val ∨ d.val = m

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- Charge the main and background factors of each requested raw
to their owning band, or to every possible owning band for ordinary
terminal coefficients. Source: `04-calculus.tex:95–109,128–133,
245–268,356–402`. -/
def factorUses (R : PacketRequest m n k b) : List (PacketDomainUse m) :=
  (requestedLabels R).flatMap fun w =>
    (derivativeKeys C law i w.1 w.2).flatMap fun v =>
      (owners w.2.1).map (factorUse w.1 w.2.1 v)

open Classical in
def factorRequest (R : PacketRequest m n k b) : PacketRequest m n k b :=
  let uses := factorUses C law i R
  { R with
    labels := R.labels ∪ (uses.filterMap (fun u =>
      if u.backgroundNode = none then some (u.sign,u.label) else none)).toFinset
    domainUses := R.domainUses ++ uses }

theorem factorRequest_extends (R : PacketRequest m n k b) :
    R.Refines (factorRequest C law i R) := by
  exact ⟨Finset.subset_union_left,Finset.Subset.refl _,Finset.Subset.refl _,
    fun _ h => List.mem_append_left _ h,le_rfl,fun _ => le_rfl,fun _ h => h,
    Finset.Subset.refl _,le_rfl,le_rfl,le_rfl,Set.Subset.rfl,Set.Subset.rfl,fun _ h => h⟩

theorem factorUse_mem {R W : PacketRequest m n k b}
    (h : (factorRequest C law i R).Refines W)
    (s : Bool) (α : PacketLabel m) (ha : (s,α) ∈ requestedLabels R)
    (v : RawKey α.1) (hv : v ∈ derivativeKeys C law i s α)
    (j : Fin m) (owner : j.val = α.1.val ∨ α.1.val = m) :
    factorUse s α.1 v j ∈ W.domainUses := by
  apply h.2.2.2.1
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨(s,α),ha,List.mem_flatMap.mpr
    ⟨v,hv,List.mem_map.mpr ⟨j,by simpa [owners] using owner,rfl⟩⟩⟩

theorem requested_of_refines {R W : PacketRequest m n k b} (h : R.Refines W)
    {w : Bool × PacketLabel m} (hw : w ∈ requestedLabels R) :
    w ∈ requestedLabels W := by
  rcases List.mem_append.mp hw with a | b
  · exact List.mem_append_left _ (Finset.mem_toList.mpr (h.1 (Finset.mem_toList.mp a)))
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp b
    exact List.mem_append_right _ (List.mem_map.mpr ⟨u,h.2.2.2.1 u hu,rfl⟩)

#print axioms factorRequest_extends
#print axioms factorUse_mem

end Hilbert16.CleanRoom.Calculation
