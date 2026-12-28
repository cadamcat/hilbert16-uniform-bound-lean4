import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SelectedTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.LocalElimination.TestLaws
/-! # Transporting the calculated derivative on the selected complex lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b (D.plan R).working ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {K : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily A E atoms points K) (q : ι)

/-- Use the representative supplied by the returned evaluation.
The independent point is unchanged, so the comparison uses the full
germ at that point. Source: `04-calculus.tex:95–109,223–241,692–705`. -/
theorem atom_transfer (a : PacketAtom C) (ha : a ∈ atoms) :
    Transfers a.function ((A.test q).input (points q)) (a.evaluation (E q)).lift
      (a.evaluation (L.evaluation q)).lift := by
  intro r
  obtain ⟨s,_⟩ := (a.evaluation (L.evaluation q)).sample_representative (L.domains q a ha)
  exact ⟨⟨s.representative,L.input q ▸ s.contains,s.same_lift⟩,L.germs q a ha r s⟩

theorem band_transfer (sign : Bool) (α : PacketLabel m)
    (listed : ∀ a ∈ bandAtoms C sign α.1, a ∈ atoms) :
    BandAgreement C sign α.1 ((A.test q).input (points q))
      ((E q).raw sign α).lift ((L.evaluation q).raw sign α).lift := by
  rcases α with ⟨d,β⟩
  intro j eq i
  change j.castSucc = d at eq
  subst d
  rw [(E q).raw_lift, (L.evaluation q).raw_lift]
  obtain ⟨bg,lg⟩ := bandAtoms_mem (C := C) sign j i
  constructor
  · rw [← (E q).background_lift sign j i,← (L.evaluation q).background_lift sign j i]
    exact atom_transfer L q (.background sign j i) (listed _ bg)
  · rw [← (E q).logarithm_lift sign j i,← (L.evaluation q).logarithm_lift sign j i]
    exact atom_transfer L q (.logarithm sign j i) (listed _ lg)

theorem factor_transfer (sign : Bool) (α : PacketLabel m) (v : RawKey α.1)
    (listed : factorAtom C sign α.1 v ∈ atoms) :
    Transfers (keyValue C sign α.1 v) ((A.test q).input (points q))
      ((E q).raw sign α).lift ((L.evaluation q).raw sign α).lift := by
  have move := atom_transfer L q _ listed
  rw [factorAtom_lift (E q) sign α.1 α.2, factorAtom_lift (L.evaluation q) sign α.1 α.2,
    factorAtom_function] at move
  exact move

/-- Only atoms on the one returned lift are compared. The mixed
factors in each collision therefore have the same determination,
including at terminal depth. Source: `04-calculus.tex:245–268,
356–402,692–705`. -/
theorem derivative_transfer (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
    (sign : Bool) (α : PacketLabel m)
    (listed : ∀ a ∈ derivativeAtoms C law i sign α, a ∈ atoms) :
    Transfers ((complexDerivative C law i).raw sign α) ((A.test q).input (points q))
      ((E q).raw sign α).lift ((L.evaluation q).raw sign α).lift := by
  apply (selected_derivative_terms C law i sign α.1 α.2).choose_spec
  · exact band_transfer L q sign α fun a ha => listed a (List.mem_append_right _ ha)
  · intro v hv
    exact factor_transfer L q sign α v (listed _ (List.mem_append_left _
      (List.mem_map.mpr ⟨v,hv,rfl⟩)))

#print axioms derivative_transfer

end Hilbert16.CleanRoom.Calculation
