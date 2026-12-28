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
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableFlag
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # The zero-section margin of a proportional chart choice -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- A continuous real function on a closed ball, bounded by `t` on a subset of the ball,
is bounded by `t` on the closure of that subset. -/
private lemma closure_le_of_continuousOn_closedBall {c : ComplexSpace n} {r : ℝ}
    {B : Set (ComplexSpace n)} (hB : B ⊆ Metric.closedBall c r) {f : ComplexSpace n → ℝ}
    (hf : ContinuousOn f (Metric.closedBall c r)) {t : ℝ} (hBt : ∀ w ∈ B, f w ≤ t) :
    ∀ w ∈ closure B, f w ≤ t := by
  have hclosed : IsClosed (Metric.closedBall c r ∩ f ⁻¹' Set.Iic t) :=
    hf.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hsub : closure B ⊆ Metric.closedBall c r ∩ f ⁻¹' Set.Iic t :=
    closure_minimal (fun w hw => ⟨hB hw, hBt w hw⟩) hclosed
  exact fun w hw => (hsub hw).2

/-- The ordinary domain of chart data lies in the domain of each bounded argument. -/
private lemma ordinaryDomain_subset_bounded {E : FlagChartExtension D}
    (Y : MixedChartData A E) (j : Fin a) :
    Y.ordinaryDomain ⊆ (Y.bounded j).domain := by
  intro w hw
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hw
  exact hw.2 j

/-- The ordinary domain of chart data lies in the domain of each clock. -/
private lemma ordinaryDomain_subset_clock {E : FlagChartExtension D}
    (Y : MixedChartData A E) (j : Fin 2) :
    Y.ordinaryDomain ⊆ (Y.clock j).domain := by
  intro w hw
  simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter] at hw
  fin_cases j
  · exact hw.1.1.2
  · exact hw.1.2

/-- The complexified coefficient point of the bounded arguments is continuous on any set
inside the ordinary domain. -/
private lemma continuousOn_layout_point {E : FlagChartExtension D} (Y : MixedChartData A E)
    {s : Set (ComplexSpace n)} (hs : s ⊆ Y.ordinaryDomain) :
    ContinuousOn (fun w => (mixedComplexLayout C (fun j => (Y.bounded j).value w)).2) s := by
  have hL : Continuous (mixedComplexLayout C) := by
    unfold mixedComplexLayout
    exact continuous_finsetSum _ fun j _ => (continuous_apply j).smul continuous_const
  have hg : ContinuousOn (fun w => fun j => (Y.bounded j).value w) s := by
    refine continuousOn_pi.2 fun j => ?_
    exact (Y.bounded j).analytic.continuousOn.mono (hs.trans (ordinaryDomain_subset_bounded Y j))
  exact (continuous_snd.comp hL).comp_continuousOn hg

/-- The detuning is continuous on any set inside the ordinary domain. -/
private lemma continuousOn_detuning_point {E : FlagChartExtension D} (Y : MixedChartData A E)
    (c₀ : ℝ) {s : Set (ComplexSpace n)} (hs : s ⊆ Y.ordinaryDomain) :
    ContinuousOn (fun w => mixedDetuning Y c₀ w) s := by
  unfold mixedDetuning
  exact ((Y.clock 1).analytic.continuousOn.mono (hs.trans (ordinaryDomain_subset_clock Y 1))).sub
    (continuousOn_const.mul
      ((Y.clock 0).analytic.continuousOn.mono (hs.trans (ordinaryDomain_subset_clock Y 0))))

/-- **Zero-section margin of a proportional chart choice**: the presentation of every charge is defined
and bounded on a uniform polydisc about the zero section over the box room, in the small arguments and the
ordinary inputs together.
Source: `08-mixed.tex:1240–1246` (common compact boxes at positive distance from the larger analytic
domains, with common suprema). -/
theorem MixedComparableChart.zero_section_bound (X : MixedComparableChart G c₀ word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ ρ M : ℝ, 0 < ρ ∧ ∀ w ∈ X.boxRoom,
      ∀ y : (Fin (X.baseRooms.presentation ν hν).count → ℂ) × ComplexSpace n,
        (∀ t, ‖y.1 t‖ ≤ ρ) → ‖y.2 - w‖ ≤ ρ →
        y ∈ mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν)
            X.baseRooms.detuningBound ∧
          ‖(X.baseRooms.presentation ν hν).value y‖ ≤ M := by
  classical
  have hr : 0 < X.radius := X.radius_pos
  -- the closed chart ball lies in the ordinary domain
  have hcb : Metric.closedBall (fun j => (b j : ℂ)) X.radius ⊆ X.baseData.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans X.ball_inside
  -- the box room lies in the chart ball, so its closure is compact
  have hbox_sub : X.boxRoom ⊆ Metric.closedBall (fun j => (b j : ℂ)) X.radius := by
    intro w hw
    simp only [MixedComparableChart.boxRoom, Set.mem_inter_iff, Set.mem_setOf_eq] at hw
    exact Metric.ball_subset_closedBall hw.1.2
  have hK : closure X.boxRoom ⊆ Metric.closedBall (fun j => (b j : ℂ)) X.radius :=
    closure_minimal hbox_sub Metric.isClosed_closedBall
  have hKc : IsCompact (closure X.boxRoom) :=
    IsCompact.of_isClosed_subset (isCompact_closedBall _ _) isClosed_closure hK
  -- the box inequalities at the points of the box room
  have hmem : ∀ w ∈ X.boxRoom,
      ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.1‖ < (mixedTreeSize G).amplitude ∧
      ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.2.1‖ < (mixedTreeSize G).amplitude ∧
      ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.2.2.1 - (S.stateCenter : ℂ)‖ <
        (mixedTreeSize G).inputRadius ∧
      ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.2.2.2 - complexify S.parameterCenter‖ <
        (mixedTreeSize G).parameterRadius ∧
      ‖mixedDetuning X.baseData c₀ w‖ < X.baseRooms.detuningBound / 2 := by
    intro w hw
    simp only [MixedComparableChart.boxRoom, Set.mem_inter_iff, Set.mem_setOf_eq] at hw
    obtain ⟨h1, h2, h3, h4⟩ := hw.2.1
    exact ⟨h1, h2, h3, h4, hw.2.2⟩
  -- continuity of the layout and of the detuning on the closed chart ball
  have hΦ := continuousOn_layout_point X.baseData hcb
  have hD := continuousOn_detuning_point X.baseData c₀ hcb
  -- the box inequalities pass to the closure of the box room
  have hc3 : ContinuousOn (fun w => ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.2.2.1 -
      (S.stateCenter : ℂ)‖) (Metric.closedBall (fun j => (b j : ℂ)) X.radius) :=
    (hΦ.snd.snd.fst.sub continuousOn_const).norm
  have hc4 : ContinuousOn (fun w => ‖(mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2.2.2.2 -
      complexify S.parameterCenter‖) (Metric.closedBall (fun j => (b j : ℂ)) X.radius) :=
    (hΦ.snd.snd.snd.sub continuousOn_const).norm
  have hcl1 := closure_le_of_continuousOn_closedBall hbox_sub hΦ.fst.norm
    (t := (mixedTreeSize G).amplitude) (fun v hv => (hmem v hv).1.le)
  have hcl2 := closure_le_of_continuousOn_closedBall hbox_sub hΦ.snd.fst.norm
    (t := (mixedTreeSize G).amplitude) (fun v hv => (hmem v hv).2.1.le)
  have hcl3 := closure_le_of_continuousOn_closedBall hbox_sub hc3
    (t := (mixedTreeSize G).inputRadius) (fun v hv => (hmem v hv).2.2.1.le)
  have hcl4 := closure_le_of_continuousOn_closedBall hbox_sub hc4
    (t := (mixedTreeSize G).parameterRadius) (fun v hv => (hmem v hv).2.2.2.1.le)
  have hcl5 := closure_le_of_continuousOn_closedBall hbox_sub hD.norm
    (t := X.baseRooms.detuningBound / 2) (fun v hv => (hmem v hv).2.2.2.2.le)
  -- on the closure of the box room, the zero section lies in the wide room
  have hzero : ∀ w ∈ closure X.boxRoom,
      ((0 : Fin (X.baseRooms.presentation ν hν).count → ℂ), w) ∈
        mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν)
          X.baseRooms.detuningBound := by
    intro w hw
    have h1 := hcl1 w hw
    have h2 := hcl2 w hw
    have h3 := hcl3 w hw
    have h4 := hcl4 w hw
    have h5 := hcl5 w hw
    have hA := (mixedTreeSize G).amplitude_positive
    have hI := (mixedTreeSize G).input_positive
    have hP := (mixedTreeSize G).parameter_positive
    have hρ := X.baseRooms.radius_pos ν
    have hH := X.baseRooms.detuningBound_pos
    simp only [mixedWideRoom, mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨hcb (hK hw), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · linarith
    · unfold mixedTheta
      show ‖∑ l : Fin m, (mixedRatioCoeff A l : ℂ) * (0 : ℂ) + (X.baseData.clock 0).value w * (0 : ℂ)‖ < 1 / 2
      simp only [mul_zero, Finset.sum_const_zero, zero_add, norm_zero]
      norm_num
    · show ‖(0 : ℂ)‖ < 2 * X.baseRooms.radius ν
      rw [norm_zero]
      linarith
    · linarith
  -- the zero section over the closure is compact and lies in the open wide room
  have hS0c : IsCompact (({0} : Set (Fin (X.baseRooms.presentation ν hν).count → ℂ)) ×ˢ
      closure X.boxRoom) :=
    isCompact_singleton.prod hKc
  have hS0W : (({0} : Set (Fin (X.baseRooms.presentation ν hν).count → ℂ)) ×ˢ
      closure X.boxRoom) ⊆
      mixedWideRoom G X.baseData c₀ (X.baseRooms.size ν) (X.baseRooms.radius ν)
        X.baseRooms.detuningBound := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    rw [Set.mem_singleton_iff] at hz
    subst hz
    exact hzero w hw
  obtain ⟨δ, hδ, hcth⟩ :=
    hS0c.exists_cthickening_subset_open (X.baseRooms.wide_open ν) hS0W
  have hcompact : IsCompact (Metric.cthickening δ
      (({0} : Set (Fin (X.baseRooms.presentation ν hν).count → ℂ)) ×ˢ closure X.boxRoom)) :=
    hS0c.cthickening
  have hcont : ContinuousOn (X.baseRooms.presentation ν hν).value
      (Metric.cthickening δ
        (({0} : Set (Fin (X.baseRooms.presentation ν hν).count → ℂ)) ×ˢ closure X.boxRoom)) :=
    (X.baseRooms.wide_analytic ν hν).continuousOn.mono hcth
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hcont
  refine ⟨δ, M, hδ, fun w hw y hy1 hy2 => ?_⟩
  have hy : y ∈ Metric.cthickening δ
      (({0} : Set (Fin (X.baseRooms.presentation ν hν).count → ℂ)) ×ˢ closure X.boxRoom) := by
    refine Metric.mem_cthickening_of_dist_le y
      ((0 : Fin (X.baseRooms.presentation ν hν).count → ℂ), w) δ _
      (Set.mk_mem_prod (Set.mem_singleton _) (subset_closure hw)) ?_
    rw [Prod.dist_eq]
    refine max_le ((dist_pi_le_iff hδ.le).2 fun t => ?_) ?_
    · show dist (y.1 t) ((0 : Fin (X.baseRooms.presentation ν hν).count → ℂ) t) ≤ δ
      rw [Pi.zero_apply, dist_zero_right]
      exact hy1 t
    · show dist y.2 w ≤ δ
      rw [dist_eq_norm]
      exact hy2
  exact ⟨hcth hy, hM y hy⟩

end Hilbert16.MixedLayers
