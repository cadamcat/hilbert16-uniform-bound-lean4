import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.NumericalRawSourceLoss
import Hilbert16.OneRateLayers.Pending.ChartDefectDomain
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.TransitionWindow
import Hilbert16.Retest.FormalArray
/-!
# Sources of a charge chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

private theorem liftedFunction_analytic_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h)
    (hh : ∀ r, AnalyticOnNhd ℂ (h.value r) (h.domain r)) :
    ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r) := by
  intro r
  cases hgh
  exact hh r

private theorem MixedChargeChart.prefixRaw_holomorphic (X : MixedChargeChart G c₀ word A)
    (sign : Bool) (α : PacketLabel m) :
    ∀ r, AnalyticOnNhd ℂ ((X.prefixRaw sign α).value r) ((X.prefixRaw sign α).domain r) := by
  by_cases hlead : α.1.val ≤ (mixedLeadNode A).val
  · have hprefix : X.prefixRaw sign α = mixedCentral X.passage X.data word := by
      unfold MixedChargeChart.prefixRaw
      rw [if_pos hlead]
    exact liftedFunction_analytic_transport hprefix (by
      intro r
      simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using
        (analyticOnNhd_mixedCentral X.passage X.data word))
  · by_cases hcharge : 0 ≤ mixedLeadCharge A α.2
    · have hprefix : X.prefixRaw sign α = ExactZeroCharts.holomorphicLiftedFunction
          (FlagLift F) (n + k) ((X.rawPres _ hcharge).extractDomain α.1.val)
          ((X.rawPres _ hcharge).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
          ((X.rawPres _ hcharge).isOpen_extractDomain α.1.val)
          ((X.rawPres _ hcharge).analyticOnNhd_extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2) := by
        unfold MixedChargeChart.prefixRaw
        rw [if_neg hlead, dif_pos hcharge]
      exact liftedFunction_analytic_transport hprefix (by
        intro r
        simpa only [ExactZeroCharts.holomorphicLiftedFunction] using
          (X.rawPres _ hcharge).analyticOnNhd_extract α.1.val
            (Nat.lt_succ_iff.mp α.1.isLt) α.2)
    · have hprefix : X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold MixedChargeChart.prefixRaw
        rw [if_neg hlead, dif_neg hcharge]
      exact liftedFunction_analytic_transport hprefix (by
        intro r
        simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ))

private theorem MixedChargeChart.raw_holomorphic (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (sign : Bool) (α : PacketLabel m) :
    ∀ r, AnalyticOnNhd ℂ
      ((((X.jet array).toCore X.nodes_pos).raw sign α).value r)
      ((((X.jet array).toCore X.nodes_pos).raw sign α).domain r) := by
  let J := X.jet array
  change ∀ r, AnalyticOnNhd ℂ
    ((mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).value r)
    ((mixedRaw (mixedCentral X.passage X.data word) J.tree X.prefixRaw sign α).domain r)
  by_cases hroot : α.1 = 0
  · have hraw : mixedRaw (mixedCentral X.passage X.data word)
        J.tree X.prefixRaw sign α = mixedCentral X.passage X.data word := by
      unfold mixedRaw
      rw [if_pos hroot]
    exact liftedFunction_analytic_transport hraw (by
      intro r
      simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using
        (analyticOnNhd_mixedCentral X.passage X.data word))
  · by_cases habsent : labelAbsent J.tree sign α
    · have hraw : mixedRaw (mixedCentral X.passage X.data word)
          J.tree X.prefixRaw sign α = zeroLifted (FlagLift F) (n + k) := by
        unfold mixedRaw
        rw [if_neg hroot, if_pos habsent]
      exact liftedFunction_analytic_transport hraw (by
        intro r
        simpa [zeroLifted, ExactZeroCharts.holomorphicLiftedFunction] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : ComplexSpace (n + k) => (0 : ℂ)) Set.univ))
    · by_cases hleaf : α.1 = Fin.last m
      · have hraw : mixedRaw (mixedCentral X.passage X.data word)
            J.tree X.prefixRaw sign α =
            ordinaryCoefficientLift
              (flagCoefficient ((J.tree.array sign).coeff
                (exponentOfCoordinates m (leafExponent α hleaf)))) (FlagLift F) := by
          unfold mixedRaw
          rw [if_neg hroot, if_neg habsent, dif_pos hleaf]
        exact liftedFunction_analytic_transport hraw (by
          intro r
          let arr := J.tree.array sign
          let coeff := arr.coeff (exponentOfCoordinates m (leafExponent α hleaf))
          let c := flagCoefficient coeff
          simpa [ordinaryCoefficientLift, arr, coeff, c,
            ExactZeroCharts.holomorphicLiftedFunction] using
            (analyticOnNhd_comp_complexOrdinaryPart c.analytic))
      · have hraw : mixedRaw (mixedCentral X.passage X.data word)
            J.tree X.prefixRaw sign α = X.prefixRaw sign α := by
          unfold mixedRaw
          rw [if_neg hroot, if_neg habsent, dif_neg hleaf]
        exact liftedFunction_analytic_transport hraw
          (X.prefixRaw_holomorphic sign α)

/-- On the common window each requested raw function has an analytic
representative. The exact sum of its defects is empty on its source region.
Source: 03-separation.tex:91–147,174–205, 04-calculus.tex:95–127
and 08-mixed.tex:438–517. -/
theorem MixedChargeChart.coveredSources {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R' ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r)) := by
  apply eventuallyInThreshold_of_coverage window
  · intro K H _ cover
    let B : RawSourceBounds T E' H K
        (fun i sign r _ => chartNormalization (E' i) sign r) := {
      sourceCount := 0
      sourcePrecision := 1
      sourcePrecision_positive := zero_lt_one
      sources := fun i sign j α hα word hw direction => by
        have domain : (T.test i).sourceRegion H sign j
            (.raw sign ⟨j.castSucc, α⟩ : PacketAtom ((X.jet array).toCore X.nodes_pos)) ⊆
            (E' i).domain sign ⟨j.castSucc, α⟩ := by
          intro z hz
          rw [(hE i).domain]
          exact (cover i z hz.1.2).1 _ _ hz.2
        refine ⟨0, Fin.elim0, domain, ?_, fun _ => rfl⟩
        intro z hz
        exact (analyticDefect_on_domain ((E' i).raw sign ⟨j.castSucc, α⟩)
          (X.raw_holomorphic array sign ⟨j.castSucc, α⟩) ((E' i).domain_open _ _)
          sign j hz.1.1.1 (domain hz) word direction).trans (Fin.sum_univ_zero _).symm
      source_cutoff := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
      source_count := by intro i sign j α hα word hw direction; exact le_rfl
      source_precision := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
      source_prefactor := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
      source_cost_lower := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
      sourceLossEvent := by
        intro epsilon hepsilon
        refine ⟨0, ⟨[]⟩, ?_, ?_⟩
        · intro e he
          cases he
        · intro L H' hL hH'
          refine ⟨hL, ?_⟩
          intro hbase
          exact {
            cost_large := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
            raw_loss := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
            rule_loss := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
            normalization_loss := by intro i sign j α hα word hw direction q; exact Fin.elim0 q
            scale_loss := by intro i sign j α hα word hw direction q; exact Fin.elim0 q }
    }
    exact ⟨B⟩

/-- The plan uses these same empty sums at its given representatives.
Source: 03-separation.tex:91–147,174–205 and 08-mixed.tex:438–517. -/
theorem MixedChargeChart.eventualSources (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R').working ι)
    (hT : T.Covers (X.plan array R').comparisons)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (window : PacketFamilyCoverage T seed) :
    EventuallyInThreshold T fun K H =>
      Nonempty (RawSourceBounds T E' H K (fun i sign r _ => chartNormalization (E' i) sign r)) := by
  exact X.coveredSources array T seed E' hE window

end Hilbert16.MixedLayers
