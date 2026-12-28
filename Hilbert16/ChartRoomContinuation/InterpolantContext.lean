import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.InterpolantStripReturn
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.LeftCompleteReferences
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
/-! # The later chart context of one selected interpolant -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped Topology

/-- The selected ordinary interpolant serves every later finite ordinary order
on its own analytic strip. With the canonical path estimates, the compact chart
range supplies the controlled backgrounds on the eventual angular ranges.
The ordinary tests and the smallest free logarithm retain their values.
Source: `02-flags.tex:288–305,338–364,389–407`,
`03-separation.tex:91–112`, `04-calculus.tex:34–77,141–173,751–786`. -/
theorem chartInterpolant_context_of_estimates
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {D : OrdinaryInterpolationDatum Q} {c₀ : ℝ}
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant)
    (bumpPositive : 0 < c₀) (bumpLe : c₀ ≤ S.scale) (stripWidth : Q.width = 1)
    (P : FreePath F) (rules : FollowsFreeRules P)
    (reference : ∀ u, P.start < u → ∀ l,
      (P.referenceBackground u l : ℂ) = E.background (I.test.value u) l)
    {K : Set (ComplexSpace n)} (compact : IsCompact K) (inside : K ⊆ E.domain)
    (range : Set.MapsTo I.test.value (interpolationStrip 1) K)
    (width : ℝ) (wide : 4 ≤ width)
    (estimates : ∀ (N : ℕ) (S₀ : ℝ), ∃ T, S₀ ≤ T ∧
      Nonempty (PathEstimates P (fun _ _ => chartDetermination E P I.test.value
        I.test.domain I.test.domain_open I.test.holomorphic) N width T)) :
    ∃ X : ChartPathContext E P I.test.value, X.region = I.test.domain ∧ X.width = width := by
  have domain : I.test.domain = interpolationStrip 1 := I.domain.trans (congrArg interpolationStrip stripWidth)
  have stripAnalytic : AnalyticOnNhd ℂ I.test.value (interpolationStrip 1) := domain ▸ I.test.holomorphic
  have scaleWidth : S.scale * Q.width ≤ Real.pi / 8 := by
    have := S.pole_margin
    linarith
  obtain ⟨_, _, ⟨H⟩⟩ := estimates 0 P.start
  have thin : ∀ᶠ u in atTop, ∀ j : Fin m, width / P.rate j u < 1 / 2 := by
    refine eventually_all.2 fun j => ?_
    have lim : Tendsto (fun u => width / P.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact (tendsto_order.1 lim).2 _ (by norm_num)
  obtain ⟨thinStart, hthin⟩ := eventually_atTop.mp thin
  obtain ⟨smallest, index, formula⟩ := followsFreeRules_smallest_global P rules
  have smallest_eq : pathSmallestFree P = smallest :=
    F.freeNode.injective ((freeNode_pathSmallestFree P).trans index.symm)
  refine ⟨{
    region := I.test.domain
    region_open := I.test.domain_open
    analytic := I.test.holomorphic
    width := width
    width_large := wide
    estimates := estimates
    backgrounds := ?_
    ordinary := ?_
    ordinary_near := ?_
    smallest_free := fun z _ => by rw [smallest_eq]; exact formula z }, rfl, rfl⟩
  · intro N S₀
    obtain ⟨_, _, backgrounds⟩ := chartPath_controlledBackgrounds_of_compact_strip E compact inside N
    refine ⟨max S₀ (max P.start thinStart), le_max_left _ _, ?_⟩
    intro j l
    obtain ⟨bg, bgDomain, bgValue, bgReference, _⟩ :=
      backgrounds I.test.value P stripAnalytic range reference l
    refine ⟨bg, ?_, ?_, bgReference⟩
    · intro z hz
      have cut : max S₀ (max P.start thinStart) < z.re := hz.1
      have past : P.start < z.re := lt_of_le_of_lt
        ((le_max_left P.start thinStart).trans (le_max_right S₀ _)) cut
      have ready : thinStart ≤ z.re :=
        ((le_max_right P.start thinStart).trans (le_max_right S₀ _)).trans cut.le
      rw [bgDomain]
      exact ⟨past, hz.2.trans (hthin _ ready j)⟩
    · intro z _
      exact congrFun bgValue z
  · intro N S₀
    obtain ⟨O, hv, hs, hd, _, _, _⟩ :=
      OrdinaryTest.exists_late (I.completeTest bumpPositive bumpLe scaleWidth N) S₀
    exact ⟨O, hv, hs, hd⟩
  · intro W hW hb
    obtain ⟨T, near⟩ := I.uniform_strip_room bumpPositive bumpLe W hW hb
    refine ⟨T, 1, one_pos, fun z hz him => ?_⟩
    have inStrip : z ∈ interpolationStrip Q.width := by
      rw [stripWidth]
      exact him
    exact ⟨domain.symm ▸ him, near z inStrip hz.le⟩

#print axioms chartInterpolant_context_of_estimates

end Hilbert16.InversePackets.DatumEstimates
