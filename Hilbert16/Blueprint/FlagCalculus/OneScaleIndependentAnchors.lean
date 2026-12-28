import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceBandEvaluation
import Hilbert16.Blueprint.FlagCalculus.AffineSourceCoreGoal
import Hilbert16.Blueprint.FlagCalculus.AffineSourceCoreWitness
import Hilbert16.Blueprint.FlagCalculus.AffineTargetClocks
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorFamilies
import Hilbert16.Blueprint.FlagCalculus.OneScaleAnchorTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleControlledTests
import Hilbert16.Blueprint.FlagCalculus.OneScaleGeometrySeeds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.RealAnchorInterpolation
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.EvaluationWindow
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Actual independent anchor tests from the original affine sources -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Original affine-source representatives construct the entire initial
independent-test family through EVERY real target sequence. The fixed
geometry and interpolation constants precede that sequence; no PacketData,
evaluation, trial germ or source capability is assumed.
Source: 03-separation.tex:78–112; 04-calculus.tex:704–794. -/
theorem oneScaleInitialAnchorFamily
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff)
    {R : PacketRequest 1 1 1 (0 : Space 1)} (P : InitialSourcePlan C R)
    (empty_comparisons : P.comparisons = []) (T : PacketTargets C P.working) :
    Nonempty (OneScaleAnchorFamily T P.comparisons) := by
  classical
  obtain ⟨seed, G, horder, hweight, hepsilon, hbackground, hstrip⟩ :=
    oneScaleSourceGeometry (P.working.jetOrder + P.working.taylorOrder)
      P.working.minimumSideWeight P.working.minimumSideWeight_positive
      P.working.maximumJoinEpsilon P.working.maximumJoinEpsilon_positive 1 zero_lt_one
  obtain ⟨S, _, hinterpolate⟩ := real_anchor_interpolation P.working.ordinary
    P.working.jetOrder P.working.backstep P.working.backstep_nonnegative
  have hlate : ∀ᶠ i in atTop,
      G.commonStart < T.single_anchor i - P.working.backstep ∧
      Real.exp (Real.exp (T.single_anchor i)) = T.flag.scale i 0 := by
    filter_upwards [T.single_anchor_diverges.eventually
      (eventually_gt_atTop (G.commonStart + P.working.backstep)),
      T.single_anchor_free_eventually] with i hi hfree
    exact ⟨by linarith, hfree⟩
  obtain ⟨first, hfirst⟩ := eventually_atTop.mp hlate
  let index : ℕ → ℕ := fun i => i + first
  have hindex : StrictMono index := fun i j hij => Nat.add_lt_add_right hij first
  have htail : ∀ i, first ≤ index i := by intro i; dsimp [index]; omega
  let anchor : ℕ → ℝ := fun i => T.single_anchor (index i)
  let ordinary : ℕ → Space 1 := fun i j => T.point (index i) (Fin.castAdd 1 j)
  have hroom : ∀ i, (fun j => (ordinary i j : ℂ)) ∈ P.working.ordinary.smaller :=
    fun i => T.ordinary_range (index i)
  have hunit : ∀ i, ‖ordinary i‖ ≤ 1 := fun i => T.initial_source_ordinary_unit P (index i)
  let inputs := realAnchorInterpolationFamilyInput S anchor ordinary hroom hunit
  obtain ⟨U⟩ := hinterpolate ℕ anchor ordinary hroom hunit
  have hfar : ∀ i, G.commonStart < (inputs.datum i).anchor - P.working.backstep :=
    fun i => (hfirst (index i) (htail i)).1
  let family := oneScaleAnchorPacketFamily seed G horder hweight hepsilon hstrip hbackground U hfar
  have evaluations : ∀ i, ∃ E : PacketEvaluation C (family.test i),
      E.coverageThreshold = ⟨[]⟩ := by
    intro i
    apply affineSourceBandEvaluation_covered C raw_coverage background_zero logarithm_coverage
      logarithm_value nocutoffs (family.test i)
    intro sign j l z hz
    exact hbackground sign j l z (AngularGeometry.restrictStart_domain_subset _ _ (hfar i).le hz)
  choose evaluation threshold using evaluations
  let tests : IndependentAnchorTests T P.comparisons := by
    refine {
      subsequence := index
      strictMono := hindex
      family := family
      evaluation := evaluation
      comparisons := ?_
      coverage := ⟨⟨[]⟩, (fun _ he => by cases he), fun i _ hw =>
        (evaluation i).coverAtOfWindow (by rw [threshold i]; exact hw)⟩
      anchor_input := ?_
      anchor_room := fun i sign => (family.test i).root_anchor_room T.firstBand T.firstBand_zero sign
      anchor_lift := fun _ _ => Subsingleton.elim _ _
      anchors_far := ?_
      threshold_clockFree := ?_ }
    · rw [empty_comparisons]
      intro e he
      cases he
    · intro i
      have hhit := oneScaleAnchorPacketTest_anchor seed G horder hweight hepsilon hstrip
        (U.selected i) (hfar i)
      refine hhit.trans ?_
      ext j
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · simp only [Fin.append_left]
        rfl
      · have hl : l = 0 := Subsingleton.elim _ _
        subst l
        have hfree := (hfirst (index i) (htail i)).2.trans
          (T.affine_free_scale domain logarithm_value (index i))
        simpa only [Fin.append_right, realAnchorInterpolationFamilyInput_anchor] using
          congrArg Complex.ofReal hfree
    · intro e he
      change e ∈ oneScaleSourceThreshold.comparisons at he
      have he' : e = (.logarithm 0, 0) ∨ e = (.speed 0, 0) := by
        simpa [oneScaleSourceThreshold] using he
      have hanchor : Tendsto anchor atTop atTop := T.single_anchor_diverges.comp hindex.tendsto_atTop
      rcases he' with rfl | rfl
      · change Tendsto (fun i => Real.exp (anchor i)) atTop atTop
        exact Real.tendsto_exp_atTop.comp hanchor
      · change Tendsto (fun i => deriv Real.exp (anchor i)) atTop atTop
        simpa only [Real.deriv_exp, Function.comp_def] using Real.tendsto_exp_atTop.comp hanchor
    · intro e he
      change e ∈ oneScaleSourceThreshold.comparisons at he
      have he' : e = (.logarithm 0, 0) ∨ e = (.speed 0, 0) := by
        simpa [oneScaleSourceThreshold] using he
      rcases he' with rfl | rfl <;> exact trivial
  exact ⟨{
    tests := tests
    seed := seed
    geometry := G
    order := horder
    weight := hweight
    epsilon := hepsilon
    strip := hstrip
    background := hbackground
    scheme := S
    inputs := inputs
    selected := U
    far := hfar
    family := rfl }⟩

theorem oneScaleIndependentAnchors
    (C : PacketCore Unit singleFreeSignature 1 (0 : Space 1))
    (domain : C.realDomain = {x | 0 < x (Fin.natAdd 1 (0 : Fin 1))})
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff)
    {R : PacketRequest 1 1 1 (0 : Space 1)} (P : InitialSourcePlan C R)
    (empty_comparisons : P.comparisons = []) (T : PacketTargets C P.working) :
    Nonempty (IndependentAnchorTests T P.comparisons) := by
  obtain ⟨family⟩ := oneScaleInitialAnchorFamily C domain raw_coverage background_zero
    logarithm_coverage logarithm_value nocutoffs P empty_comparisons T
  exact ⟨family.tests⟩

/-- The explicit nonzero affine core supplies whole initial anchor
families on EVERY finite request, with actual target points and retained
interpolants. No packet-data or source-capability premise is required. -/
theorem affine_initial_tests_nonvacuity :
    ∃ C : PacketCore Unit singleFreeSignature 1 (0 : Space 1),
      ∀ R : PacketRequest 1 1 1 (0 : Space 1),
        ∃ T : PacketTargets C (buildInitialSourcePlan C R).working,
          Nonempty (OneScaleAnchorFamily T (buildInitialSourcePlan C R).comparisons) := by
  obtain ⟨C, W, hdomain, _, _, hcutoff, _, _, _, hraw, _, hbackground,
    hlogarithm, hlogarithm_value, _, _⟩ := affine_source_core_proof
  refine ⟨C, ?_⟩
  intro R
  let P := buildInitialSourcePlan C R
  obtain ⟨T⟩ := W.targets_nonempty P.working
  exact ⟨T, oneScaleInitialAnchorFamily C hdomain hraw hbackground hlogarithm
    hlogarithm_value hcutoff P rfl T⟩

#print axioms oneScaleInitialAnchorFamily
#print axioms oneScaleIndependentAnchors
#print axioms affine_initial_tests_nonvacuity

end Hilbert16.Blueprint
