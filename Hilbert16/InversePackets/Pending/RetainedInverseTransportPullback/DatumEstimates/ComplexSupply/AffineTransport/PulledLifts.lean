import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Output
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.PulledAtoms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Tests
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.GeneratedEvaluations
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Availability
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Sources
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Affine lifts from the retained full source evaluations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates.AffineSupply

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Carry a lift of the actual full source family and evaluations through
the affine change in both its input and output. The same returned lift
retains its controls, rooms, finite jets, histories, atom germs, affine
constraints and admitted full source evaluations.
Source: 04-calculus.tex:93–122,185–241,663–794. -/
theorem pull_retained_liftFamily_admitted (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (W : SupplyRooms P.core P.data)
    (evRooms : DatumEvaluationRooms P.core P.data)
    {Q : PacketRequest m n k c} {ι : Type}
    (A : ControlledPacketTests F b (P.data.plan (pushRequest b c L Q)).working ι)
    (E : ∀ i, PacketEvaluation P.core (A.test i))
    (atoms : List (PacketAtom (affineCore b c L P.core))) (points : ι → ℂ)
    (K : ComplexPathLiftControl) (T : PacketRequest m n k c)
    (hanchor : ∀ i, (A.test i).workingAnchor ≤ (points i).re)
    (hangular : ∀ i, ∃ sign band, points i ∈ ((A.test i).geometry.room sign band).domain)
    (C : ComplexPacketLiftFamily (D := P.data) (R := pushRequest b c L Q)
      A E (atoms.map (oldAtom b c L)) points K)
    (hadmitted : evRooms.accepts C.request ι C.family C.evaluation)
    (hreq : C.request = pushRequest b c L T)
    (hrooms : W.holds C.request _ C.family.test)
    (hconstr : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint b M ((A.test i).ordinary.value z)) →
        (∀ z, OrdinaryConstraint b M ((C.family.test i).ordinary.value z)) ∧
          ∀ u, OrdinaryConstraint b M
            (fun j => ((C.family.test i).ordinary.real_reference u j : ℂ))) :
    ∃ C' : ComplexPacketLiftFamily (D := pullDatum b c L P) (R := Q)
        (pullControlled b c L A) (fun i => pullEvaluation b c L (E i)) atoms points
        (pullLiftControl b c L K),
      C'.supply = pullDatumAvailability b c L P C.supply ∧
      (∀ i, (C'.family.test i).geometry.room = (C.family.test i).geometry.room) ∧
      C'.request = T ∧
      ((affineRooms c L P W).holds C'.request _ C'.family.test) ∧
      (∀ i (j : Fin n),
        (∀ z, ((pullControlled b c L A).test i).ordinary.value z j = 0) →
          (∀ z, (C'.family.test i).ordinary.value z j = 0) ∧
            ∀ u, (C'.family.test i).ordinary.real_reference u j = 0) ∧
      (∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
        (∀ z, OrdinaryConstraint c M (((pullControlled b c L A).test i).ordinary.value z)) →
          (∀ z, OrdinaryConstraint c M ((C'.family.test i).ordinary.value z)) ∧
            ∀ u, OrdinaryConstraint c M
              (fun j => ((C'.family.test i).ordinary.real_reference u j : ℂ))) ∧
      HEq C'.family (pullControlled b c L C.family) ∧
      HEq C'.evaluation (fun i => pullEvaluation b c L (C.evaluation i)) ∧
      (affineEvaluationRooms L P evRooms).accepts C'.request ι C'.family C'.evaluation := by
  obtain ⟨request, family, evaluation, covers, order, supply, history, history_request,
    history_test, history_lifts, freeLog, jets, input, anchor, ready, common_bound, small_jets,
    geometry_error, polylog_bound, buffer_bound, domains, germs⟩ := C
  dsimp only at hreq hrooms hconstr hadmitted
  subst hreq
  have hpoint : ∀ i, ((points i).re : ℂ) ∈ (A.test i).ordinary.domain ∧
      ((points i).re : ℂ) ∈ (family.test i).ordinary.domain := by
    intro i
    obtain ⟨sign, band, -⟩ := hangular i
    exact ⟨re_mem_ordinary_domain A i sign band (hanchor i),
      re_mem_ordinary_domain family i sign band (anchor i)⟩
  have hnew : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
      (∀ z, OrdinaryConstraint c M
        (((pullControlled b c L A).test i).ordinary.value z)) →
        (∀ z, OrdinaryConstraint c M
          ((pullPacketTest b c L (family.test i)).ordinary.value z)) ∧
          ∀ u, OrdinaryConstraint c M
            (fun j => ((pullPacketTest b c L (family.test i)).ordinary.real_reference u j : ℂ)) := by
    intro i
    apply pull_constraints c L (pullPacketTest b c L (A.test i)) (family.test i)
    simpa only [pushPacketTest_pullPacketTest] using hconstr i
  refine ⟨{
    request := T
    family := pullControlled b c L family
    evaluation := fun i => pullEvaluation b c L (evaluation i)
    covers := covers
    order := order
    supply := pullDatumAvailability b c L P supply
    history := history
    history_request := fun i => congrArg (pullRequest b c L) (history_request i)
    history_test := fun i => heq_pullPacketTest b c L (history_request i) (history_test i)
    history_lifts := history_lifts
    freeLog := freeLog
    jets := fun i => testsJetEquivalent_pull L (hpoint i).1 (hpoint i).2 (jets i)
    input := fun i => ?_
    anchor := anchor
    ready := ready
    common_bound := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left common_bound (inverseBound_pos L).le)
    small_jets := fun w u => mul_le_mul_of_nonneg_left (small_jets w u) (inverseBound_pos L).le
    geometry_error := geometry_error
    polylog_bound := polylog_bound
    buffer_bound := buffer_bound
    domains := fun i a ha =>
      (congrArg (points i ∈ ·) (oldAtom_domain b c L (evaluation i) a)).mpr
        (domains i (oldAtom b c L a) (List.mem_map_of_mem ha))
    germs := fun i a ha r r' => ?_ },
    rfl, (fun _ => rfl), rfl, ?_, fun i j hj =>
      pull_zero_of_constraints ((pullControlled b c L A).test i).ordinary
        (pullPacketTest b c L (family.test i)).ordinary (hnew i) j hj,
    hnew, HEq.rfl, HEq.rfl,
    ⟨{ family := family
       evaluation := evaluation
       admitted := hadmitted
       output_family := rfl
       output_evaluation := HEq.rfl }⟩⟩
  · -- Both input paths are carried by the same inverse affine map.
    calc (pullPacketTest b c L (family.test i)).input (points i)
        = complexAffinePacketInput k c b L.symm
            (complexAffinePacketInput k b c L
              ((pullPacketTest b c L (family.test i)).input (points i))) :=
          (complexAffinePacketInput_left_inv b c L _).symm
      _ = complexAffinePacketInput k c b L.symm ((A.test i).input (points i)) := by
        rw [pullPacketTest_input, input i]
      _ = complexAffinePacketInput k c b L.symm
            (complexAffinePacketInput k b c L
              ((pullPacketTest b c L (A.test i)).input (points i))) := by
        rw [pullPacketTest_input]
      _ = (pullPacketTest b c L (A.test i)).input (points i) :=
        complexAffinePacketInput_left_inv b c L _
  · -- Germs use representatives of the actual full source evaluations.
    have hx := pullPacketTest_input b c L (A.test i) (points i)
    have hy := pullPacketTest_input b c L (family.test i) (points i)
    exact germ_of_pull_pull b c L (E i) (evaluation i) a hx hy r r'
      (germs i (oldAtom b c L a) (List.mem_map_of_mem ha)
        (oldPullAtomRepresentative b c L (E i) a r hx)
        (oldPullAtomRepresentative b c L (evaluation i) a r' hy))
  · -- The full affine test, including its real reference, is recovered.
    exact W.holds_of_eq hrooms (fun i => pushPacketTest_pullPacketTest (c := c) L (family.test i))

end Hilbert16.InversePackets.DatumEstimates.AffineSupply
