import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SelectedTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Atoms required at one sample of an independent derivative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {R : PacketRequest m n k b} {t : PacketTest F n b R}

def factorAtom (C : PacketCore T F n b) (sign : Bool) (j : Fin (m+1)) (v : RawKey j) :
    PacketAtom C :=
  match v.1 with
  | none => .raw sign ⟨j,v.2⟩
  | some i => .backgroundRaw i sign ⟨j,v.2⟩

theorem factorAtom_function (sign : Bool) (j : Fin (m+1)) (v : RawKey j) :
    (factorAtom C sign j v).function = keyValue C sign j v := by
  rcases v with ⟨_|l,α⟩ <;> rfl

theorem factorAtom_lift (E : PacketEvaluation C t) (sign : Bool)
    (j : Fin (m+1)) (α : Space j.val) (v : RawKey j) :
    ((factorAtom C sign j v).evaluation E).lift = (E.raw sign ⟨j,α⟩).lift := by
  induction j using Fin.lastCases with
  | last =>
    rcases v with ⟨_|l,β⟩
    · exact (E.raw_terminal_lift sign β).trans (E.raw_terminal_lift sign α).symm
    · exact (E.backgroundRaw_terminal_lift l sign β).trans (E.raw_terminal_lift sign α).symm
  | cast j =>
    rcases v with ⟨_|l,β⟩
    · exact (E.raw_lift sign j β).trans (E.raw_lift sign j α).symm
    · exact (E.backgroundRaw_lift l sign j β).trans (E.raw_lift sign j α).symm

def bandAtoms (C : PacketCore T F n b) (sign : Bool) (d : Fin (m+1)) :
    List (PacketAtom C) :=
  if h : d.val < m then
    (Finset.univ : Finset (Fin m)).toList.flatMap fun i =>
      [.background sign ⟨d.val,h⟩ i, .logarithm sign ⟨d.val,h⟩ i]
  else []

theorem bandAtoms_mem (sign : Bool) (j i : Fin m) :
    PacketAtom.background sign j i ∈ bandAtoms C sign j.castSucc ∧
    PacketAtom.logarithm sign j i ∈ bandAtoms C sign j.castSucc := by
  unfold bandAtoms
  rw [dite_eq_left (show j.castSucc.val < m from j.isLt)]
  constructor
  · exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_self ..⟩
  · exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩

/-- The non-raw atoms of a band read the domains of their own evaluations.
Source: `04-calculus.tex:95–109,141–158`. -/
theorem bandAtoms_occursAt {a : PacketAtom C} {sign : Bool} {level : Fin (m + 1)}
    (ha : a ∈ bandAtoms C sign level) (z : ℂ) : a.OccursAt t z := by
  unfold bandAtoms at ha
  split at ha
  · obtain ⟨j, _, member⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> trivial
  · cases ha

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

def derivativeKeys (sign : Bool) (α : PacketLabel m) : List (RawKey α.1) :=
  (selected_derivative_terms C law i sign α.1 α.2).choose

/-- All factors are requested together. Include the current band
only for nonterminal labels, where the ambient logarithms and
backgrounds can enter the mixed formula.
Source: `04-calculus.tex:95–109,223–241,356–402`. -/
def derivativeAtoms (sign : Bool) (α : PacketLabel m) : List (PacketAtom C) :=
  (derivativeKeys C law i sign α).map (factorAtom C sign α.1) ++ bandAtoms C sign α.1

#print axioms factorAtom_lift
#print axioms derivativeAtoms

end Hilbert16.CleanRoom.Calculation
