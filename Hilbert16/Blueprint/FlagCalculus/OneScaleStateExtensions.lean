import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.GeometryPathTransport
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OneScaleClockTransfer
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.ProlongedSourceTests
import Hilbert16.Blueprint.FlagCalculus.SourceGeometryExtensions
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Actual future states on the same selected affine source functions -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Every later request has an actual selected state with the SAME ordinary
and free functions, a later working anchor and every retained good join.
The original interpolation family remains stored in the resulting state.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
theorem OneScaleSelectedState.extension
    {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)} (H : OneScaleSelectedState C)
    (R : PacketRequest 1 1 1 (0 : Space 1))
    (later : LaterRequestExtension (buildInitialSourcePlan C H.request).working R) :
    ∃ K : OneScaleSelectedState C, K.request = R ∧ SamePacketPath H.test K.test ∧
      H.test.workingAnchor ≤ K.test.workingAnchor ∧
      ∀ j ∈ (buildInitialSourcePlan C H.request).working.retainedJoins,
        K.test.geometry.epsilon j = H.test.geometry.epsilon j ∧
          ∀ sign, (K.test.geometry.room sign j).good = (H.test.geometry.room sign j).good := by
  classical
  let future := (buildInitialSourcePlan C R).working
  let G0 := H.test.geometry.changePath H.clock
  have hzero : ∀ sign j l z, z ∈ (G0.room sign j).domain →
      (G0.determination sign j).background z l = 0 := by
    intro sign j l z hz
    simp only [G0, AngularGeometry.changePath_room] at hz
    simpa only [G0, AngularGeometry.changePath_background] using H.background sign j l z hz
  have hepsilon0 : ∀ j, G0.epsilon j ≤
      (buildInitialSourcePlan C H.request).working.maximumJoinEpsilon j := by
    intro j
    simpa only [G0, AngularGeometry.changePath_epsilon] using H.test.join_epsilon_guard j
  obtain ⟨Q, horder, hweight, hepsilon, hbackground, -, hjoins⟩ := sourceGeometryExtension
    H.clockStart H.clockAnchor H.clock_valid G0
    (buildInitialSourcePlan C H.request).working future
    (buildInitialSourcePlan_laterExtension C later) hepsilon0 hzero
  let G := Q.changePath H.clock.symm
  have horderG : future.jetOrder + future.taylorOrder ≤ G.jetOrder := by
    simpa only [G, AngularGeometry.changePath_jetOrder] using horder
  have hweightG : future.minimumSideWeight ≤ G.sideWeight := by
    simpa only [G, AngularGeometry.changePath_sideWeight] using hweight
  have hepsilonG : ∀ j, G.epsilon j ≤ future.maximumJoinEpsilon j := by
    intro j
    simpa only [G, AngularGeometry.changePath_epsilon] using hepsilon j
  have hbackgroundG : ∀ sign j l z, z ∈ (G.room sign j).domain →
      (G.determination sign j).background z l = 0 := by
    intro sign j l z hz
    simp only [G, AngularGeometry.changePath_room] at hz
    simpa only [G, AngularGeometry.changePath_background] using hbackground sign j l z hz
  let I := H.selected.selected H.member
  obtain ⟨T, hpath, hordinary, hanchor, _, hepsilonT, hgoodT, hdomainT, _, hbackgroundT, _⟩ :=
    prolongedSourceTest (H.inputs.bump_positive H.member) (H.inputs.bump_le H.member) I G future
      horderG hweightG hepsilonG H.test.workingAnchor
  let K : OneScaleSelectedState C := OneScaleSelectedData.toState
    { H.toOneScaleSelectedData with
      request := R
      test := T
      ordinary := hordinary
      clock := hpath.trans H.clock
      background := by
        intro sign j l z hz
        rw [hbackgroundT sign j]
        exact hbackgroundG sign j l z (hdomainT sign j hz) }
  refine ⟨K, rfl, ?_, hanchor, ?_⟩
  · change SamePacketPath H.test T
    unfold SamePacketPath
    rw [hpath]
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [H.ordinary, hordinary]
    rfl
  · intro j hj
    refine ⟨?_, ?_⟩
    · change T.geometry.epsilon j = H.test.geometry.epsilon j
      rw [hepsilonT]
      simpa only [G, G0, AngularGeometry.changePath_epsilon] using (hjoins j hj).1
    · intro sign
      change (T.geometry.room sign j).good = (H.test.geometry.room sign j).good
      rw [hgoodT sign j]
      simpa only [G, G0, AngularGeometry.changePath_room] using (hjoins j hj).2 sign

#print axioms OneScaleSelectedState.extension

end Hilbert16.Blueprint
