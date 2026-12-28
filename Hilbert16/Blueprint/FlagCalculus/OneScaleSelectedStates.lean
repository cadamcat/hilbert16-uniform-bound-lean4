import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteOrdinarySources
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorFamilies
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryRoomStrips
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.FlagCalculus.ReindexedTests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.Blueprint.Pending.HorizontalDomainRoomStrip
import Hilbert16.Blueprint.Pending.InterpolantDerivBound
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftStrip
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Pending.SingleFreeGlobalRules
import Hilbert16.Blueprint.Systems
/-! # Selected source states retaining their original interpolation family -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A source state stores the actual interpolant before future finite
requests. Its current test is one completion of that SAME function, on
the same entire one-scale clock. Source: 04-calculus.tex:34–77,704–794. -/
structure OneScaleSelectedData (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)) where
  request : PacketRequest 1 1 1 (0 : Space 1)
  original : OrdinaryInterpolationRequest 1 (0 : Space 1)
  scheme : OrdinaryInterpolationScheme original
  scale_small : scheme.scale ≤ 1
  inputs : OrdinaryInterpolationFamilyInput scheme ℕ
  selected : ControlledOrdinaryInterpolants inputs
  member : ℕ
  test : PacketTest singleFreeSignature 1 0 (buildInitialSourcePlan C request).working
  ordinary : test.ordinary = selected.completeTest member (buildInitialSourcePlan C request).working.jetOrder
  clockStart : ℝ
  clockAnchor : ℝ
  clock_valid : clockStart < clockAnchor
  clock : test.path = sourceFreePath clockStart clockAnchor clock_valid
  background : ∀ sign j l z, z ∈ (test.geometry.room sign j).domain →
    (test.geometry.determination sign j).background z l = 0

/-- A member of the actual initial family supplies the full selected-state
record. No future-state or packet-data object is a premise. -/
def OneScaleAnchorFamily.selectedData
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)}
    {R : PacketRequest 1 1 1 (0 : Space 1)}
    {T : PacketTargets C (buildInitialSourcePlan C R).working}
    (A : OneScaleAnchorFamily T (buildInitialSourcePlan C R).comparisons) (i : ℕ) :
    OneScaleSelectedData C := by
  let anchor := (A.inputs.datum i).anchor
  let start := anchor - (buildInitialSourcePlan C R).working.backstep
  have hanchor : start < anchor := sub_lt_self _ (buildInitialSourcePlan C R).working.backstep_positive
  exact
    { request := R
      original := realAnchorInterpolationRequest (buildInitialSourcePlan C R).working.ordinary
        (buildInitialSourcePlan C R).working.jetOrder (buildInitialSourcePlan C R).working.backstep
        (buildInitialSourcePlan C R).working.backstep_nonnegative
      scheme := A.scheme
      scale_small := by
        have hp := A.scheme.pole_margin
        change 2 * A.scheme.scale * 1 < Real.pi / 4 at hp
        linarith [Real.pi_lt_four]
      inputs := A.inputs
      selected := A.selected
      member := i
      test := A.tests.family.test i
      ordinary := by rw [A.family]; rfl
      clockStart := start
      clockAnchor := anchor
      clock_valid := hanchor
      clock := by rw [A.family]; rfl
      background := by
        intro sign j l z hz
        rw [A.family] at hz ⊢
        exact A.background sign j l z (AngularGeometry.restrictStart_domain_subset _ _ (A.far i).le hz) }

/-- The selected state has an actual controlled singleton family at its
current finite order, with all real jets bounded on their full domains. -/
theorem OneScaleSelectedData.controlled_exists
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)} (H : OneScaleSelectedData C) :
    ∃ A : ControlledPacketTests singleFreeSignature 0 (buildInitialSourcePlan C H.request).working Unit,
      ∀ u, A.test u = H.test := by
  classical
  obtain ⟨V, bound, hbound, htest, hjets⟩ :=
    completeOrdinarySourceFamily H.scale_small H.selected
      (buildInitialSourcePlan C H.request).working.jetOrder
  let ordinary := V.reindex (fun _ : Unit => H.member)
  have selectedTaylor := selectedInterpolants_ordinaryDerivativeTaylor H.selected
    (buildInitialSourcePlan C H.request).working.taylorOrder
    (m := 1) (fun i _ _ => (H.selected.selected i).test.domain) (fun _ _ _ _ hz => hz)
  have ordinaryTaylor : OrdinaryDerivativeTaylor (fun _ : Unit => H.test.ordinary)
      (fun _ sign j => (H.test.geometry.room sign j).domain)
      (buildInitialSourcePlan C H.request).working.taylorOrder :=
    selectedTaylor.restrict (fun _ => H.member)
      (fun _ => congrArg OrdinaryTest.value H.ordinary)
      (fun _ => congrArg OrdinaryTest.real_reference H.ordinary)
      (fun _ sign j z hz => by
        have inside := (H.test.room_ordinary_range hz).1
        rw [H.ordinary] at inside
        exact inside) le_rfl
  let A := oneScaleControlledTests (fun _ : Unit => H.test)
    (fun _ => H.clock.symm ▸ followsFreeRules_single_exp
      (sourceFreePath H.clockStart H.clockAnchor H.clock_valid) (fun _ => rfl) rfl) ordinary
    (fun _ => H.ordinary.trans (htest H.member).symm)
    bound H.test.geometry.constant hbound
    (by
      intro i j a ha u hu
      rw [H.ordinary, ← htest H.member]
      exact hjets H.member j a ha u)
    (fun _ => le_rfl) H.test.geometry.error (fun _ _ => le_rfl)
    (fun _ => H.background)
    (by intro i u l; rw [H.clock]; rfl)
    H.test.geometry.polylogPower (fun _ => le_rfl)
    H.test.geometry.bufferPower (fun _ => le_rfl)
    (fun _ => PacketTest.horizontalDomain_roomStrip H.test _
      (by rw [H.ordinary]; exact (H.selected.selected H.member).domain)
      (by rw [H.ordinary]; exact (H.selected.selected H.member).width))
    (-H.test.path.anchor) (fun _ => le_of_eq (neg_neg _))
    (OrdinaryRoomGrowth.of_deriv_bound (fun _ : Unit => H.test) oneScaleSourceThreshold
      H.test.geometry.bufferPower (fun _ => le_rfl) (H.scheme.constant * H.scheme.radius)
      (fun _ sign j z hz _ _ => by
        have hdom := (H.test.room_ordinary_range hz).1
        rw [H.ordinary] at hdom ⊢
        exact H.selected.deriv_le H.member z hdom))
    (OrdinaryRoomDrift.of_strip_deriv (fun _ : Unit => H.test) (H.scheme.constant * H.scheme.radius)
      (fun _ => (PacketTest.horizontalDomain_roomStrip H.test _
        (by rw [H.ordinary]; exact (H.selected.selected H.member).domain)
        (by rw [H.ordinary]; exact (H.selected.selected H.member).width)).forward)
      (fun _ => (PacketTest.horizontalDomain_roomStrip H.test _
        (by rw [H.ordinary]; exact (H.selected.selected H.member).domain)
        (by rw [H.ordinary]; exact (H.selected.selected H.member).width)).width)
      (fun _ z hz _ _ => by
        have hdom : z ∈ H.test.ordinary.domain := hz
        rw [H.ordinary] at hdom ⊢
        exact H.selected.deriv_le H.member z hdom)) ordinaryTaylor
  exact ⟨A, fun _ => rfl⟩

/-- A selected source state: its data and the controlled singleton family it is read from (the
chosen family of `OneScaleSelectedData.controlled_exists`, or the member of a family of selected
states, which keeps that family's common data). -/
structure OneScaleSelectedState (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    extends OneScaleSelectedData C where
  controlled : ControlledPacketTests singleFreeSignature 0
    (buildInitialSourcePlan C request).working Unit
  controlled_test : ∀ u, controlled.test u = test

/-- The state of selected data, with the already constructed singleton family. -/
def OneScaleSelectedData.toState
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)} (H : OneScaleSelectedData C) :
    OneScaleSelectedState C :=
  { H with
    controlled := Classical.choose H.controlled_exists
    controlled_test := Classical.choose_spec H.controlled_exists }

/-- A member of the actual initial family supplies the full selected state. -/
def OneScaleAnchorFamily.selectedState
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)}
    {R : PacketRequest 1 1 1 (0 : Space 1)}
    {T : PacketTargets C (buildInitialSourcePlan C R).working}
    (A : OneScaleAnchorFamily T (buildInitialSourcePlan C R).comparisons) (i : ℕ) :
    OneScaleSelectedState C :=
  (A.selectedData i).toState

theorem OneScaleSelectedState.controlled_exists
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)} (H : OneScaleSelectedState C) :
    ∃ A : ControlledPacketTests singleFreeSignature 0 (buildInitialSourcePlan C H.request).working Unit,
      ∀ u, A.test u = H.test :=
  ⟨H.controlled, H.controlled_test⟩

#print axioms OneScaleAnchorFamily.selectedState
#print axioms OneScaleSelectedState.controlled_exists

end Hilbert16.Blueprint
