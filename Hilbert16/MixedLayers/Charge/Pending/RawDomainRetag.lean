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
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.Retest.FormalArray
/-! # Retagging raw label domains -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- The central, absent, terminal and prefix cases use lifted functions whose
representatives have identity tags and domains independent of the tag.
Split the raw-label and prefix cases, then retain the same point at the requested tag.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`; `08-mixed.tex:438–517,1138–1225`. -/
/-- Identity-tag representatives with a common domain cover a point at every tag. -/
private theorem domain_retag_constant {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {U : Set (ComplexSpace d)} {f : ComplexSpace d → ℂ}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hg : g = ExactZeroCharts.holomorphicLiftedFunction Tag d U f hU hf)
    (r : g.Representative) (t : Tag) (x : ComplexSpace d) (hx : x ∈ g.domain r) :
    ∃ s, g.tag s = t ∧ x ∈ g.domain s := by
  cases hg
  exact ⟨t, rfl, hx⟩

/-- Every covered raw point has a representative at any prescribed flag lift. -/
theorem MixedChargeChart.raw_domain_retag (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b) :
    ∀ sign α (r : ((X.jet array).raw sign α).Representative) (t : FlagLift F) x,
      x ∈ ((X.jet array).raw sign α).domain r →
        ∃ s, ((X.jet array).raw sign α).tag s = t ∧ x ∈ ((X.jet array).raw sign α).domain s := by
  classical
  intro sign α r t x hx
  let T := supportPacketTree array X.monoid X.monoid_finite
  let g := mixedRaw (mixedCentral X.passage X.data word) T X.prefixRaw sign α
  have hjet : (X.jet array).raw sign α = g := rfl
  revert r hx
  rw [hjet]
  intro r hx
  -- Root before a terminal label: when `m = 0` the only index is both.
  by_cases hroot : α.1 = 0
  · have hg : g = mixedCentral X.passage X.data word := by
      unfold g mixedRaw
      rw [ite_eq_left hroot]
    have hhol : mixedCentral X.passage X.data word =
        ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          (mixedCentralDomain X.passage X.data)
          (fun y => mixedComplexJet X.passage C word (X.data.point y))
          (isOpen_mixedCentralDomain X.passage X.data)
          (analyticOnNhd_mixedCentral X.passage X.data word) := rfl
    exact domain_retag_constant _ _ (hg.trans hhol) r t x hx
  · by_cases habsent : labelAbsent T sign α
    · have hg : g = zeroLifted (FlagLift F) (n + k) := by
        unfold g mixedRaw
        rw [ite_eq_right hroot, ite_eq_left habsent]
      have hhol : zeroLifted (FlagLift F) (n + k) =
          ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) univ
            (fun _ => (0 : ℂ)) isOpen_univ analyticOnNhd_const := rfl
      exact domain_retag_constant _ _ (hg.trans hhol) r t x hx
    · by_cases hleaf : α.1 = Fin.last m
      · set coeff : OrdinaryCoefficient n b
            ((T.array sign).coeff (exponentOfCoordinates m (leafExponent α hleaf))) :=
          flagCoefficient ((T.array sign).coeff (exponentOfCoordinates m (leafExponent α hleaf)))
        have hg : g = ordinaryCoefficientLift coeff (FlagLift F) := by
          unfold g mixedRaw
          rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_left hleaf]
        have hhol : ordinaryCoefficientLift coeff (FlagLift F) =
            ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
              {y | complexOrdinaryPart y ∈ coeff.domain}
              (fun y => coeff.value (complexOrdinaryPart y))
              (isOpen_complexOrdinaryPreimage coeff.domain_open)
              (analyticOnNhd_comp_complexOrdinaryPart coeff.analytic) := rfl
        exact domain_retag_constant _ _ (hg.trans hhol) r t x hx
      · by_cases hlead : α.1.val ≤ (mixedLeadNode A).val
        · have hg : g = mixedCentral X.passage X.data word := by
            unfold g mixedRaw MixedChargeChart.prefixRaw
            rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf, ite_eq_left hlead]
          have hhol : mixedCentral X.passage X.data word =
              ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                (mixedCentralDomain X.passage X.data)
                (fun y => mixedComplexJet X.passage C word (X.data.point y))
                (isOpen_mixedCentralDomain X.passage X.data)
                (analyticOnNhd_mixedCentral X.passage X.data word) := rfl
          exact domain_retag_constant _ _ (hg.trans hhol) r t x hx
        · by_cases hν : 0 ≤ mixedLeadCharge A α.2
          · have hg : g =
                ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
                  ((X.rawPres _ hν).extractDomain α.1.val)
                  ((X.rawPres _ hν).extract α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2)
                  ((X.rawPres _ hν).isOpen_extractDomain α.1.val)
                  ((X.rawPres _ hν).analyticOnNhd_extract α.1.val
                    (Nat.lt_succ_iff.mp α.1.isLt) α.2) := by
              unfold g mixedRaw MixedChargeChart.prefixRaw
              rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf,
                ite_eq_right hlead, dite_eq_left hν]
            exact domain_retag_constant _ _ hg r t x hx
          · have hg : g = zeroLifted (FlagLift F) (n + k) := by
              unfold g mixedRaw MixedChargeChart.prefixRaw
              rw [ite_eq_right hroot, ite_eq_right habsent, dite_eq_right hleaf,
                ite_eq_right hlead, dite_eq_right hν]
            have hhol : zeroLifted (FlagLift F) (n + k) =
                ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) univ
                  (fun _ => (0 : ℂ)) isOpen_univ analyticOnNhd_const := rfl
            exact domain_retag_constant _ _ (hg.trans hhol) r t x hx

end Hilbert16.MixedLayers
