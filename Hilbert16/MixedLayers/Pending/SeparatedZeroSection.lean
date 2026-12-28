import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedFlag
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The zero-section margin of a separated chart choice -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The closure of a coefficient box lies in the closed box of the same radii. -/
private theorem zeroSection_closure_box_subset (S : MixedSpec) (amp inr pr : ℝ) :
    closure (mixedCoefficientBox S amp inr pr) ⊆
      {x : MixedCoefficientPoint S | ‖x.1‖ ≤ amp ∧ ‖x.2.1‖ ≤ amp ∧
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ ≤ inr ∧ ‖x.2.2.2 - complexify S.parameterCenter‖ ≤ pr} := by
  refine closure_minimal ?_ ?_
  · intro x hx
    unfold mixedCoefficientBox at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  · rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    refine (isClosed_le ?_ continuous_const).inter ((isClosed_le ?_ continuous_const).inter
      ((isClosed_le ?_ continuous_const).inter (isClosed_le ?_ continuous_const)))
    · exact continuous_norm.comp continuous_fst
    · exact continuous_norm.comp (continuous_fst.comp continuous_snd)
    · exact continuous_norm.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const)
    · exact continuous_norm.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const)

/-- The closure of a coefficient box lies in the coefficient box with doubled radii. -/
private theorem zeroSection_closure_box_subset_wide (S : MixedSpec) {amp inr pr : ℝ}
    (ha : 0 < amp) (hi : 0 < inr) (hp : 0 < pr) :
    closure (mixedCoefficientBox S amp inr pr) ⊆ mixedCoefficientBox S (2 * amp) (2 * inr) (2 * pr) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := zeroSection_closure_box_subset S amp inr pr hx
  unfold mixedCoefficientBox
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The complexified coefficient layout is continuous in the ambient complex direction. -/
private theorem zeroSection_continuous_layout (C : MixedCertificate K S) :
    Continuous (mixedComplexLayout C) := by
  unfold mixedComplexLayout
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).smul continuous_const

/-- **Zero-section margin of a separated chart choice**: the presentation of every charge is defined and
bounded on a uniform polydisc about the zero section over the box room.
Source: `08-mixed.tex:1240–1246`. -/
theorem MixedSeparatedChart.zero_section_bound (X : MixedSeparatedChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ∀ w ∈ X.boxRoom,
      ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
        (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
        y ∈ mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) ∧
          ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  have hρ0 : 0 < X.baseRooms.radius ν := X.baseRooms.radius_pos ν
  have hamp : 0 < (mixedTreeSize G).amplitude := (mixedTreeSize G).amplitude_positive
  have hinp : 0 < (mixedTreeSize G).inputRadius := (mixedTreeSize G).input_positive
  have hpar : 0 < (mixedTreeSize G).parameterRadius := (mixedTreeSize G).parameter_positive
  -- the closed ball of the box room lies in the ordinary domain of the base data
  have hball : Metric.closedBall (fun j => (b j : ℂ)) X.radius ⊆ X.baseData.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith [X.radius_pos])).trans X.ball_inside
  -- the coefficient point of the base data is continuous on the ordinary domain
  have hvalues : ContinuousOn (fun w : ComplexSpace n => fun j : Fin a => (X.baseData.bounded j).value w)
      X.baseData.ordinaryDomain := by
    rw [continuousOn_pi]
    intro j
    exact (X.baseData.bounded j).analytic.continuousOn.mono (fun w hw => mem_iInter.mp hw.2 j)
  set g : ComplexSpace n → MixedCoefficientPoint S :=
    fun w => (mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2 with hgdef
  have hg : ContinuousOn g (Metric.closedBall (fun j => (b j : ℂ)) X.radius) :=
    (continuous_snd.comp_continuousOn' ((zeroSection_continuous_layout C).comp_continuousOn' hvalues)).mono hball
  -- a compact set of ordinary inputs whose coefficient points lie in the closed box
  set Z : Set (ComplexSpace n) := Metric.closedBall (fun j => (b j : ℂ)) X.radius ∩
    (g ⁻¹' closure (mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
      (mixedTreeSize G).parameterRadius)) with hZdef
  have hZclosed : IsClosed Z :=
    hg.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_closure
  have hZcpt : IsCompact Z :=
    (isCompact_closedBall _ _).of_isClosed_subset hZclosed Set.inter_subset_left
  have hboxZ : ∀ w ∈ X.boxRoom, w ∈ Z := by
    intro w hw
    obtain ⟨⟨_, hwb⟩, hwc⟩ := hw
    exact ⟨Metric.ball_subset_closedBall hwb, Set.mem_preimage.mpr (subset_closure hwc)⟩
  -- on the zero section over `Z` the wide room holds: the three margins vanish at `y.1 = 0`
  have hzero : ∀ w ∈ Z, ((0 : Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ), w) ∈
      mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) := by
    intro w hw
    obtain ⟨hwb, hwc⟩ := hw
    have hwc' : g w ∈ closure (mixedCoefficientBox S (mixedTreeSize G).amplitude
        (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius) := hwc
    have hbox : g w ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius) :=
      zeroSection_closure_box_subset_wide S hamp hinp hpar hwc'
    refine ⟨hball hwb, hbox, ?_, ?_, ?_, ?_⟩
    · norm_num [mixedSepThetaL]
    · norm_num [mixedSepThetaH]
    · norm_num [mixedSepDelta, hρ0]
    · norm_num [hρ0]
  -- thickening of the compact set `{0} × Z` inside the open wide room
  set U := mixedSepWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν) with hUdef
  have hU : IsOpen U := X.baseRooms.wide_open ν
  have hK0 : IsCompact (({0} : Set (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ)) ×ˢ Z) :=
    isCompact_singleton.prod hZcpt
  have hK0U : (({0} : Set (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ)) ×ˢ Z) ⊆ U := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hzero w hw
  obtain ⟨δ, hδ, hδsub⟩ := hK0.exists_thickening_subset_open hU hK0U
  have hcthick : Metric.cthickening (δ / 2)
      (({0} : Set (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ)) ×ˢ Z) ⊆ U :=
    (Metric.cthickening_subset_thickening' hδ (half_lt_self hδ) _).trans hδsub
  have hcont : ContinuousOn (X.baseRooms.presentation ν hν).value U :=
    (X.baseRooms.wide_analytic ν hν).continuousOn
  obtain ⟨M, hM⟩ := (hK0.cthickening (r := δ / 2)).exists_bound_of_continuousOn (hcont.mono hcthick)
  refine ⟨δ / 2, M, half_pos hδ, ?_⟩
  intro w hw y hy1 hy2
  have hyK : y ∈ Metric.cthickening (δ / 2)
      (({0} : Set (Fin (X.baseRooms.size ν + 2 * m + 2) → ℂ)) ×ˢ Z) := by
    refine Metric.mem_cthickening_of_dist_le y
      ((0 : Fin (X.baseRooms.presentation ν hν).count → ℂ), w) (δ / 2) _
      ⟨Set.mem_singleton _, hboxZ w hw⟩ ?_
    rw [Prod.dist_eq]
    dsimp only
    refine max_le ?_ ?_
    · rw [dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 hy1
    · rw [dist_eq_norm]
      exact hy2
  exact ⟨hcthick hyK, hM y hyK⟩

end Hilbert16.MixedLayers
