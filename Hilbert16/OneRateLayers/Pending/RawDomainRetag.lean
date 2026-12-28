import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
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
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Retagging raw label domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The raw function of the layer jet, written out as the label dispatch. -/
private lemma layerJet_raw_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    (layerJet X C hC A word).raw sign α =
      layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign α := rfl

/-- A point of a lifted function stays covered after replacing the function by one with the
same domain at every representative and with every tag attained. -/
private lemma retag_id {d : ℕ} {g g' : LiftedFunction (FlagLift F) d} (e : g = g')
    (r : g.Representative) (t : FlagLift F) {x : ComplexSpace d} (hx : x ∈ g.domain r)
    (hdom : ∀ r s : g'.Representative, g'.domain r = g'.domain s := by intro _ _; rfl)
    (hsurj : ∀ t : FlagLift F, ∃ s : g'.Representative, g'.tag s = t := by intro t; exact ⟨t, rfl⟩) :
    ∃ s, g.tag s = t ∧ x ∈ g.domain s := by
  cases e
  obtain ⟨s, hs⟩ := hsurj t
  exact ⟨s, hs, (hdom r s) ▸ hx⟩

/- The central, absent, terminal and prefix cases use lifted functions whose
representatives have identity tags and domains independent of the tag.
Split the raw-label and prefix cases, then retain the same point at the requested tag.
Source: `03-separation.tex:62–76`; `07-regular.tex:449–509`; `08-mixed.tex:438–517,1138–1225`. -/
/-- Every covered raw point has a representative at any prescribed flag lift. -/
theorem layerJet_raw_domain_retag (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) :
    ∀ sign α (r : ((layerJet X C hC A word).raw sign α).Representative) (t : FlagLift F) x,
      x ∈ ((layerJet X C hC A word).raw sign α).domain r →
        ∃ s, ((layerJet X C hC A word).raw sign α).tag s = t ∧ x ∈ ((layerJet X C hC A word).raw sign α).domain s := by
  classical
  intro sign α r t x hx
  -- When `m = 0`, `Fin.last m = 0`, so the root test has to come first: that branch is the central function.
  by_cases h0 : α.1 = 0
  · have e : layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign α =
        layerCentral Φ (layerChartData A) word := by
      unfold layerRaw
      exact if_pos h0
    exact retag_id ((layerJet_raw_eq X C hC A word sign α).trans e) r t hx
  · by_cases ha : labelAbsent (layerTree X C A word) sign α
    · have e : layerRaw Φ (layerChartData A) word (layerTree X C A word)
          (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A)) sign α =
          zeroLifted (FlagLift F) (n + k) := by
        unfold layerRaw
        exact (if_neg h0).trans (if_pos ha)
      exact retag_id ((layerJet_raw_eq X C hC A word sign α).trans e) r t hx
    · by_cases hl : α.1 = Fin.last m
      · have e : layerRaw Φ (layerChartData A) word (layerTree X C A word)
            (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A)) sign α =
            ordinaryCoefficientLift
              (flagCoefficient (((layerTree X C A word).array sign).coeff
                (exponentOfCoordinates m (leafExponent α hl)))) (FlagLift F) := by
          unfold layerRaw
          exact (if_neg h0).trans ((if_neg ha).trans (dif_pos hl))
        exact retag_id ((layerJet_raw_eq X C hC A word sign α).trans e) r t hx
      · have e0 : layerRaw Φ (layerChartData A) word (layerTree X C A word)
            (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A)) sign α =
            layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A) sign α := by
          unfold layerRaw
          exact (if_neg h0).trans ((if_neg ha).trans (dif_neg hl))
        by_cases hle : α.1.val ≤ (layerLeadNode A).val
        · have e : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A) sign α =
              layerCentral Φ (layerChartData A) word := by
            unfold layerPrefixRaw
            exact dif_pos hle
          exact retag_id ((layerJet_raw_eq X C hC A word sign α).trans (e0.trans e)) r t hx
        · exact retag_id ((layerJet_raw_eq X C hC A word sign α).trans
            (e0.trans (by unfold layerPrefixRaw; exact dif_neg hle))) r t hx

end Hilbert16.OneRateLayers
