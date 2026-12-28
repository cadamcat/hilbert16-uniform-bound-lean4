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
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. As `layerCentral_jet_eq` (OneRateLayers/Pending/CentralJetIdentity.lean). `hz' : z ∈ seed.domain sign
⟨j.castSucc, α⟩` from `hE.domain` and the domain hypothesis; `hE.raw_jet sign _ word' z hz'` replaces `E'` by `seed`;
`(seed.raw sign _).locally_represented z hz'` gives a representative whose domain contains `T.input z` and the jet
identity at `z`. The core's raw function is `mixedRaw (mixedCentral …) tree (mixedPrefixRaw …) sign ⟨j.castSucc, α⟩`
(`FlagRawJet.toCore`, `MixedChargeChart.jet`, definitional). If `j.val = 0` the first branch
is `mixedCentral`; otherwise `hc` gives `¬ labelAbsent` and `j ≤ lead`; the label is not terminal
(`Fin.castSucc_lt_last`), so the value is `X.prefixRaw`, whose first branch is `mixedCentral`. `mixedCentral` is
`ExactZeroCharts.holomorphicLiftedFunction` with domain `mixedCentralDomain X.passage X.data` and value
`fun x => mixedComplexJet X.passage C word (X.data.point x)` for every representative. -/
private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- At a requested central label the test input lies in the central domain and the raw jets are the complex
independent jets of the passage jet at the chart point. -/
theorem MixedChargeChart.central_jet_eq (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : X.LabelCentral array sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ mixedCentralDomain X.passage X.data ∧ ∀ word',
      (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (fun x => mixedComplexJet X.passage C word (X.data.point x)) (T.input z) := by
  have hraw : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ =
      mixedCentral X.passage X.data word := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign ⟨j.castSucc, α⟩ =
        mixedCentral X.passage X.data word
    by_cases hroot : j.val = 0
    · have hidx : j.castSucc = 0 := by
        apply Fin.ext
        change j.val = 0
        exact hroot
      unfold mixedRaw
      rw [if_pos hidx]
    · rcases hc with hzero | ⟨hnotabsent, hlead⟩
      · exact (hroot hzero).elim
      · have hidx : j.castSucc ≠ 0 := by
          intro h
          apply hroot
          have hv := congrArg Fin.val h
          simpa using hv
        have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
        have hnotabsent' :
            ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign
              ⟨j.castSucc, α⟩ := hnotabsent
        have hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (mixedLeadNode A).val := hlead
        have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ = mixedCentral X.passage X.data word := by
          unfold MixedChargeChart.prefixRaw
          rw [if_pos hle]
        unfold mixedRaw
        rw [if_neg hidx, if_neg hnotabsent', dif_neg hlast]
        exact hprefix
  have hzseed : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  let seedCentral : LiftedEvaluation (mixedCentral X.passage X.data word)
      (seed.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (seed.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : seedCentral.jet = (seed.raw sign ⟨j.castSucc, α⟩).jet :=
    liftedEvaluationJet_cast hraw (seed.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ :=
    seedCentral.locally_represented z hzseed
  have hlocalAt := hlocal z ⟨hWz, hzseed⟩
  have hxcentral : T.input z ∈ mixedCentralDomain X.passage X.data := by
    simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
  refine ⟨hxcentral, ?_⟩
  intro word'
  calc
    (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        (seed.raw sign ⟨j.castSucc, α⟩).jet word' z :=
      hE.raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed
    _ = complexIndependentJet word'
          (fun x => mixedComplexJet X.passage C word (X.data.point x)) (T.input z) := by
      have hjet := hlocalAt.2 word'
      rw [hjetCast] at hjet
      simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hjet

end Hilbert16.MixedLayers
