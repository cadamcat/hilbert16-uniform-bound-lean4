import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.InterpolantStripReturn
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometrySeeds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later requests on the original ordinary interpolant and free path -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- A later ordinary room and higher finite jet order require only a
later start and working anchor. The actual ordinary/free functions,
determinations, join epsilon, good contours and collars are retained.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77. -/
theorem prolongedSourceTest {n : ℕ} {P : FreePath singleFreeSignature}
    {Q : OrdinaryInterpolationRequest n (0 : Space n)} {S : OrdinaryInterpolationScheme Q}
    {D : OrdinaryInterpolationDatum Q} {c₀ : ℝ} (hc₀ : 0 < c₀) (hscale : c₀ ≤ S.scale)
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant)
    (G : AngularGeometry P) (R : PacketRequest 1 n 1 (0 : Space n))
    (order : R.jetOrder + R.taylorOrder ≤ G.jetOrder)
    (weight : R.minimumSideWeight ≤ G.sideWeight)
    (epsilon : ∀ j, G.epsilon j ≤ R.maximumJoinEpsilon j) (oldAnchor : ℝ) :
    ∃ T : PacketTest singleFreeSignature n 0 R,
      T.path = P ∧ T.ordinary = I.completeTest hc₀ hscale (by have := S.pole_margin; linarith) R.jetOrder ∧ oldAnchor ≤ T.workingAnchor ∧
      HEq T.geometry.determination G.determination ∧ T.geometry.epsilon = G.epsilon ∧
      (∀ sign j, (T.geometry.room sign j).good = (G.room sign j).good) ∧
      (∀ sign j, (T.geometry.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j, (T.geometry.room sign j).collar ⊆ (G.room sign j).collar) ∧
      (∀ sign j, (T.geometry.determination sign j).background = (G.determination sign j).background) ∧
      (∀ sign j, (T.geometry.determination sign j).logarithm = (G.determination sign j).logarithm) := by
  obtain ⟨ordinaryStart, hroom⟩ := I.uniform_strip_room hc₀ hscale R.ordinary.larger
    R.ordinary.larger_open (R.ordinary.closure_inside (subset_closure R.ordinary.contains_germ))
  obtain ⟨stripStart, hGstrip, hstrip⟩ := G.single_tail_width Q.width Q.width_positive
  let start := max ordinaryStart stripStart
  let work := max (max oldAnchor P.anchor)
    (max (start + R.backstep + 1) (I.test.start + R.backstep))
  have hwold : oldAnchor ≤ work := (le_max_left _ _).trans (le_max_left _ _)
  have hwanchor : P.anchor ≤ work := (le_max_right _ _).trans (le_max_left _ _)
  have hwgeometry : start < work - R.backstep := by
    have h : start + R.backstep + 1 ≤ work := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hwordinary : I.test.start ≤ work - R.backstep := by
    have h : I.test.start + R.backstep ≤ work := (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hGstart : G.commonStart ≤ work - R.backstep :=
    hGstrip.trans ((le_max_right _ _).trans hwgeometry.le)
  obtain ⟨H, hstart, hdet, _, hweight', _, hepsilon, _, _, horder, _, _, hrooms,
    hdomains, hcollars, _⟩ :=
    angular_start_restriction_proof 1 1 singleFreeSignature P G (work - R.backstep) hGstart
  have hHstrip : ∀ sign j z, z ∈ (H.room sign j).domain → z ∈ interpolationStrip Q.width := by
    intro sign j z hz
    rw [hdomains sign j] at hz
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hstrip sign z hz.1 ((le_max_right _ _).trans (hwgeometry.le.trans hz.2.le))
  let T : PacketTest singleFreeSignature n 0 R :=
    { path := P
      ordinary := I.completeTest hc₀ hscale (by have := S.pole_margin; linarith) R.jetOrder
      workingAnchor := work
      working_anchor_after_tuning := hwanchor
      geometry := H
      geometry_order := by rw [horder]; exact order
      side_weight_guard := by rw [hweight']; exact weight
      join_epsilon_guard := by intro j; rw [hepsilon]; exact epsilon j
      full_ordinary_range := by
        intro sign j z hz _
        have hzstrip := hHstrip sign j z hz
        refine ⟨?_, ?_⟩
        · change z ∈ I.test.domain
          rw [I.domain]
          exact hzstrip
        · change I.test.value z ∈ R.ordinary.larger
          apply hroom z hzstrip
          have hzstart := hz.1
          rw [H.common_start sign j, hstart] at hzstart
          exact (le_max_left _ _).trans (hwgeometry.le.trans hzstart.le)
      backstep_room := hwordinary
      path_backstep := G.path_start.trans hGstart
      geometry_backstep := hstart }
  refine ⟨T, rfl, rfl, hwold, heq_of_eq hdet, hepsilon, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j
    exact (hrooms sign j).2.2.1
  · intro sign j z hz
    rw [hdomains sign j] at hz
    exact hz.1
  · intro sign j z hz
    rw [hcollars sign j] at hz
    exact hz.1
  · intro sign j
    change (H.determination sign j).background = (G.determination sign j).background
    rw [hdet]
  · intro sign j
    change (H.determination sign j).logarithm = (G.determination sign j).logarithm
    rw [hdet]

#print axioms prolongedSourceTest

end Hilbert16.Blueprint
