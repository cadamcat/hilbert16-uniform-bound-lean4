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
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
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
import Hilbert16.OneRateLayers.Pending.LayerCentralAnalytic
import Hilbert16.OneRateLayers.Pending.LayerCentralOpen
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.Retest.FormalArray
/-!
# Central raw jets of a re-evaluated layer jet
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/- Proof sketch. `hz' : z ∈ seed.domain sign ⟨j.castSucc, α⟩` from `hE.domain` and the domain hypothesis. `hE.raw_jet sign _ word' z hz'` replaces `E'` by `seed`. `(seed.raw sign _).locally_represented z hz'` gives `W, r` with `T.input z ∈ ((layerCore X C hC A word).raw sign _).domain r` and the jet identity at `w = z`. The core's raw function is `layerRaw Φ (layerChartData A) word (layerTree X C A word) (layerPrefixRaw …) sign ⟨j.castSucc, α⟩` (`FlagRawJet.toCore`, `layerRawJet`, definitional). Unfold `layerRaw`: if `j.val = 0` the first branch is `layerCentral`; otherwise `hc` gives `¬ labelAbsent …` and `j.val ≤ lead`; the label is not terminal (`j.castSucc ≠ Fin.last m`, `Fin.castSucc_lt_last`), so the value is `layerPrefixRaw … sign ⟨j.castSucc, α⟩`, whose first branch (`dif_pos`, `Fin.coe_castSucc`) is `layerCentral`. `layerCentral` is `ExactZeroCharts.holomorphicLiftedFunction` with domain `layerCentralDomain Φ (layerChartData A)` and value `fun x => layerComplexJet Φ C word ((layerChartData A).point x)` for every representative. -/
/-- On a room of a requested central label, the re-evaluated raw jets are the independent jets of the central function at the test input, which lies in the central domain. -/
theorem layerCentral_jet_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} {seed E' : PacketEvaluation (layerCore X C hC A word) T}
    (hE : ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : layerLabelCentral X C A word sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ layerCentralDomain Φ (layerChartData A) ∧ ∀ word',
      (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (fun x => layerComplexJet Φ C word ((layerChartData A).point x))
          (T.input z) := by
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ =
      layerCentral Φ (layerChartData A) word
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        change j.val = 0
        exact hroot
      unfold layerRaw
      rw [if_pos hidx]
    · rcases hc with hzero | ⟨hnotabsent, hlead⟩
      · exact (hroot hzero).elim
      · have hidx : j.castSucc ≠ 0 := by
          intro h
          apply hroot
          have hv := congrArg Fin.val h
          simpa using hv
        have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
        have hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val := hlead
        have hprefix : layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
            (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ =
            layerCentral Φ (layerChartData A) word := by
          unfold layerPrefixRaw
          exact dif_pos hle
        unfold layerRaw
        rw [if_neg hidx, if_neg hnotabsent, dif_neg hlast]
        exact hprefix
  have hzseed : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  let seedCentral : LiftedEvaluation (layerCentral Φ (layerChartData A) word)
      (seed.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (seed.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : seedCentral.jet = (seed.raw sign ⟨j.castSucc, α⟩).jet :=
    liftedEvaluationJet_cast hraw (seed.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ :=
    seedCentral.locally_represented z hzseed
  have hlocalAt := hlocal z ⟨hWz, hzseed⟩
  have hxcentral : T.input z ∈ layerCentralDomain Φ (layerChartData A) := by
    simpa [layerCentral, ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
  refine ⟨hxcentral, ?_⟩
  intro word'
  calc
    (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        (seed.raw sign ⟨j.castSucc, α⟩).jet word' z :=
      hE.raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed
    _ = complexIndependentJet word'
          (fun x => layerComplexJet Φ C word ((layerChartData A).point x)) (T.input z) := by
      have hjet := hlocalAt.2 word'
      rw [hjetCast] at hjet
      simpa [layerCentral, ExactZeroCharts.holomorphicLiftedFunction] using hjet

end Hilbert16.OneRateLayers
