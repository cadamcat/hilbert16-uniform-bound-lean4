import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.EvaluationRooms
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.RestrictionTransport.ResponseInputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Bounds
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
import Hilbert16.OrdinaryPacketPackages.Restriction.Evaluation
/-! # Complex continuation on a product room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Hilbert16.OrdinaryPacketPackages

private theorem cut_refines {C : PacketCore Tag F n b} (D : ProductRoom C)
    {R Q : PacketRequest m n k b} (h : R.Refines Q) :
    (D.cut R).Refines (D.cut Q) := by
  apply refines_requestWithRoom h
  · exact fun x hx => ⟨h.2.2.2.2.2.2.2.2.2.2.2.1 hx.1, hx.2⟩
  · exact fun x hx => ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1, hx.2⟩

private def restriction_lift {C : PacketCore Tag F n b} (D : ProductRoom C)
    (P : PacketData C) (W : PacketRegimeWitness D.core)
    {Q : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (P.plan (D.cut Q)).working ι}
    {E : ∀ i, PacketEvaluation D.core (A.test i)}
    {atoms : List (PacketAtom D.core)} {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily (D := P) A (fun i => D.ofEval (E i))
      (atoms.map D.ofAtom) points K)
    (T : PacketRequest m n k b) (hT : L.request = D.cut T) :
    ComplexPacketLiftFamily (D := D.restrictedData P W) (R := Q) A E atoms points K := by
  rcases L with ⟨request, family, evaluation, covers, order, supply, history,
    history_request, history_test, history_lifts, freeLog, jets, input, anchor, ready,
    common_bound, small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩
  dsimp only at hT
  subst request
  exact {
    request := T
    family := family
    evaluation := fun i => D.toEval (evaluation i)
    covers := covers
    order := order
    supply := D.restrictedAvailability P.plan supply
    history := history
    history_request := history_request
    history_test := history_test
    history_lifts := history_lifts
    freeLog := freeLog
    jets := jets
    input := input
    anchor := anchor
    ready := ready
    common_bound := common_bound
    small_jets := small_jets
    geometry_error := geometry_error
    polylog_bound := polylog_bound
    buffer_bound := buffer_bound
    domains := by
      intro i a ha
      have h := domains i (D.ofAtom a) (List.mem_map_of_mem ha)
      cases a <;> exact h
    germs := by
      intro i a ha r r'
      cases a <;> exact germs i _ (List.mem_map_of_mem ha) r r' }

/-- The datum restricted to a product room keeps the complex-point
continuation: its rooms are those of the original datum at the cut request.
Source: 04-calculus.tex:46–77,185–241; 05-elimination.tex:35–39. -/
theorem restriction_complexSupply {C : PacketCore Tag F n b} (D : ProductRoom C)
    (P : PacketData C) (W : PacketRegimeWitness D.core) (V : RoomComplexPathSupply C P) :
    Nonempty (RoomComplexPathSupply D.core (D.restrictedData P W)) := by
  let rooms : SupplyRooms D.core (D.restrictedData P W) := {
    holds := fun R => V.rooms.holds (D.cut R)
    family_of := fun R ι A => V.rooms.family_of (D.cut R) ι A
    selected_angular := fun R ι A admission E =>
      V.rooms.selected_angular (D.cut R) ι A admission (fun i => D.ofFlagEval (E i)) }
  refine ⟨{
    rooms := rooms
    evaluations := restrictionEvaluationRooms D P W V.evaluations
    ready := fun R Q => V.ready (D.cut R) (D.cut Q)
    ready_exists := ?_
    ready_enlarge := ?_
    refines := fun R Q h => (D.refines_cut R).trans (V.refines _ _ h)
    retained_joins := fun R Q h => V.retained_joins (D.cut R) (D.cut Q) h
    buffer_requests := fun R Q h => V.buffer_requests (D.cut R) (D.cut Q) h
    safe_interval := fun R Q h => V.safe_interval (D.cut R) (D.cut Q) h
    collar_window := fun R Q h => V.collar_window (D.cut R) (D.cut Q) h
    order := fun R Q h => V.order _ _ h
    planned := fun R Q h => (restriction_planned_controls_iff D P W R Q).mpr (V.planned _ _ h)
    controlled_response := fun R Q hQ ι A seed hA hr hT => by
      obtain ⟨Rs, hacc, hrooms, htaylor, hordinary, hanchor, hcuts, hgrowth, hkeeps⟩ :=
        V.controlled_response (D.cut R) (D.cut Q) hQ ι A
          (fun i => D.ofFlagEval (seed i)) hA hr hT
      exact ⟨restrictionResponse D Rs, hacc, hrooms, htaylor,
        restrictionResponse_ordinary D Rs hordinary,
        restrictionResponse_anchor_later D Rs hanchor, hcuts,
        fun L hL => D.toLabelGrowth (hgrowth L (D.growthExtension_cut hL)), hkeeps⟩
    lifts := ?_ }⟩
  · intro R
    obtain ⟨Q, hQ⟩ := V.ready_exists (D.cut R)
    exact ⟨Q, V.ready_enlarge _ _ _ hQ (D.refines_cut Q) rfl
      (fun _ hp => hp) le_rfl le_rfl⟩
  · intro R Q Q' h hQ hj hb hs hc
    exact V.ready_enlarge _ _ _ h (cut_refines D hQ) hj hb hs hc
  · intro R Q hQ ι A E hE hA hr hTaylor atoms horder μ
    obtain ⟨K, H, hH, lift⟩ := V.lifts (D.cut R) (D.cut Q) hQ ι A
      (fun i => D.ofEval (E i)) hE hA hr hTaylor (atoms.map D.ofAtom) horder μ
    refine ⟨K, H, hH, ?_⟩
    intro points hanchor sampled hready hdomains hatoms hoccurs hnonreal hangular hsamples
    have hatoms' : ∀ i a, a ∈ atoms.map D.ofAtom →
        points i ∈ a.domain (D.ofEval (E i)) := by
      intro i a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      rw [D.ofAtom_domain]
      exact hatoms i a' ha'
    have hoccurs' : ∀ i a, a ∈ (atoms.map D.ofAtom) → a.OccursAt (A.test i) (points i) := by
      intro i a ha
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
      cases a' <;> exact hoccurs i _ ha'
    obtain ⟨L, hrequest, hrooms, hadmitted, hpref, hzero, hconstraints⟩ :=
      lift points hanchor sampled hready hdomains hatoms' hoccurs' hnonreal hangular hsamples
    rcases L with ⟨request, family, evaluation, covers, order, supply, history,
      history_request, history_test, history_lifts, freeLog, jets, input, anchor, ready,
      common_bound, small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩
    dsimp only at hrequest
    subst request
    refine ⟨restriction_lift D P W
      ⟨D.cut R, family, evaluation, covers, order, supply, history, history_request,
        history_test, history_lifts, freeLog, jets, input, anchor, ready, common_bound,
        small_jets, geometry_error, polylog_bound, buffer_bound, domains, germs⟩ R rfl, rfl, hrooms, hadmitted,
        ⟨fun h U hU => D.toLabelGrowth (hpref.growth h U hU), hpref.bands⟩, hzero, hconstraints⟩

end Hilbert16.InversePackets.DatumEstimates
