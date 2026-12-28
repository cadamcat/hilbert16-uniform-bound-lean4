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
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
import Hilbert16.Retest.FormalArray
/-!
# One value for every representative of a layer raw function
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- Values transport along an equality of lifted functions: the representative
is carried by the equality. -/
private lemma liftedValue_transport {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (e : g = h) (r : g.Representative)
    (x : ComplexSpace d) : g.value r x = h.value (e ▸ r) x := by
  cases e
  rfl

/- Proof sketch. Unfold `layerCore` = `(layerJet X C hC A word).toCore _` (FlagChart.lean, `toCore`: `raw := J.raw`),
`layerJet` = `layerRawJet … (layerChartExtension A) (layerChartData A)`, its `raw = layerRaw Φ Y word (layerTree …)`
(layerPrefixRaw …)` (LayerRawJet.lean) and `layerRawFun` (LayerTransitionDefs.lean); split the same `if`s:
root / absent / terminal / `layerPrefixRaw` (whose first branch is `layerCentral`). `layerCentral` and
`ordinaryCoefficientLift` are `ExactZeroCharts.holomorphicLiftedFunction`, whose value is the same function for
every representative; `zeroLifted` has value `0`; the prefix branch has `value := fun _ => layerPrefixValue …`. -/
/-- Every representative of a raw function of the layer jet has the value `layerRawFun`. -/
theorem layerCore_raw_value (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m)
    (r : ((layerCore X C hC A word).raw sign α).Representative) (x : ComplexSpace (n + k)) :
    ((layerCore X C hC A word).raw sign α).value r x = layerRawFun X C A word sign α x := by
  classical
  show (layerRaw Φ (layerChartData A) word (layerTree X C A word)
      (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A)) sign α).value r x = _
  by_cases h0 : α.1 = 0
  · have hraw : (layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign α) = layerCentral Φ (layerChartData A) word := by
      unfold layerRaw
      rw [if_pos h0]
    refine Eq.trans (liftedValue_transport hraw r x) ?_
    have hfun : layerRawFun X C A word sign α =
        fun x => layerComplexJet Φ C word ((layerChartData A).point x) := by
      unfold layerRawFun
      rw [if_pos h0]
    rw [hfun]
    rfl
  · by_cases ha : labelAbsent (layerTree X C A word) sign α
    · have hraw : (layerRaw Φ (layerChartData A) word (layerTree X C A word)
          (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A)) sign α) = zeroLifted (FlagLift F) (n + k) := by
        unfold layerRaw
        rw [if_neg h0, if_pos ha]
      refine Eq.trans (liftedValue_transport hraw r x) ?_
      have hfun : layerRawFun X C A word sign α = fun _ => (0 : ℂ) := by
        unfold layerRawFun
        rw [if_neg h0, if_pos ha]
      rw [hfun]
      rfl
    · by_cases hl : α.1 = Fin.last m
      · have hraw : (layerRaw Φ (layerChartData A) word (layerTree X C A word)
            (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A)) sign α) =
            ordinaryCoefficientLift
              (flagCoefficient (((layerTree X C A word).array sign).coeff
                (exponentOfCoordinates m (leafExponent α hl)))) (FlagLift F) := by
          unfold layerRaw
          rw [if_neg h0, if_neg ha, dif_pos hl]
        refine Eq.trans (liftedValue_transport hraw r x) ?_
        have hfun : layerRawFun X C A word sign α = fun x =>
            (flagCoefficient (((layerTree X C A word).array sign).coeff
              (exponentOfCoordinates m (leafExponent α hl)))).value (complexOrdinaryPart x) := by
          unfold layerRawFun
          rw [if_neg h0, if_neg ha, dif_pos hl]
        rw [hfun]
        rfl
      · by_cases hle : α.1.val ≤ (layerLeadNode A).val
        · have hp : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A) sign α =
              layerCentral Φ (layerChartData A) word := dif_pos hle
          have hraw : (layerRaw Φ (layerChartData A) word (layerTree X C A word)
              (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
                (layerPrefixSmooth_chartData X C word A)) sign α) =
              layerCentral Φ (layerChartData A) word := by
            unfold layerRaw
            rw [if_neg h0, if_neg ha, dif_neg hl]
            exact hp
          refine Eq.trans (liftedValue_transport hraw r x) ?_
          have hfun : layerRawFun X C A word sign α =
              fun x => layerComplexJet Φ C word ((layerChartData A).point x) := by
            unfold layerRawFun
            rw [if_neg h0, if_neg ha, dif_neg hl, if_pos hle]
          rw [hfun]
          rfl
        · have hp : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
              (layerPrefixSmooth_chartData X C word A) sign α =
              { Representative := FlagLift F
                tag := id
                domain := fun _ => layerPrefixDomain X C word (layerChartData A) α.1.val
                domain_open := fun _ =>
                  isOpen_layerPrefixDomain X C word (layerChartData A) α.1.val
                value := fun _ => layerPrefixValue X C word (layerChartData A) α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2
                smooth := fun _ => ((layerPrefixSmooth_chartData X C word A) α.1.val
                  (Nat.lt_succ_iff.mp α.1.isLt) α.2 (by omega)).of_le le_top
                overlap := fun _ _ _ _ _ => rfl } := dif_neg hle
          have hraw : (layerRaw Φ (layerChartData A) word (layerTree X C A word)
              (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
                (layerPrefixSmooth_chartData X C word A)) sign α) =
              layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
                (layerPrefixSmooth_chartData X C word A) sign α := by
            unfold layerRaw
            rw [if_neg h0, if_neg ha, dif_neg hl]
          refine Eq.trans (liftedValue_transport hraw r x) ?_
          refine Eq.trans (liftedValue_transport hp (hraw ▸ r) x) ?_
          have hfun : layerRawFun X C A word sign α =
              layerPrefixValue X C word (layerChartData A) α.1.val
                (Nat.lt_succ_iff.mp α.1.isLt) α.2 := by
            unfold layerRawFun
            rw [if_neg h0, if_neg ha, dif_neg hl, if_neg hle]
          rw [hfun]

end Hilbert16.OneRateLayers
