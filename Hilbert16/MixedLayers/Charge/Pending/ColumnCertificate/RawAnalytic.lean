import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.Sources
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.Retest.FormalArray
/-! # Holomorphy of the charge-chart raw representatives -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Analyticity of representatives passes across an equality of lifted functions. -/
private theorem liftedFunction_analytic_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h)
    (hh : ∀ r, AnalyticOnNhd ℂ (h.value r) (h.domain r)) :
    ∀ r, AnalyticOnNhd ℂ (g.value r) (g.domain r) := by
  intro r
  cases hgh
  exact hh r

/-- The prefix raw function is a holomorphic lifted function: the central passage up to the
leading node, the charge extraction after it, and zero for a negative charge. -/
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

/-- Every representative of a charge-chart raw label is holomorphic.
As in the holomorphy argument of the source construction: split `mixedRaw` into root,
absent, terminal and prefix cases; for the prefix split at the leading node and by the sign
of the charge. Each resulting function is a holomorphic lifted function (central passage,
charge extraction, ordinary coefficient or zero). A private equality-transport lemma avoids
rewriting representative-dependent types. No estimate or new analytic argument is needed.
Source: `08-mixed.tex:438–517,1138–1225`; `04-calculus.tex:90–100`. -/
theorem MixedChargeChart.raw_analytic_on_representatives (X : MixedChargeChart G c₀ word A)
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

end Hilbert16.MixedLayers
