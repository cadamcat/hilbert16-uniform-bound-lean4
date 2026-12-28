import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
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
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-!
# Raw jets of a re-evaluated weighted charge chart at requested labels
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/- Proof sketch. As `MixedChargeChart.central_jet_eq` (Charge/Pending/JetIdentity.lean): `seed.requested_band`,
`hE.raw_jet`, `locally_represented`; the core's raw function is `mixedRaw X.centralLifted tree X.prefixRaw` (definitional);
root or `j ≤ lead` branch: `X.centralLifted` (`ExactZeroCharts.holomorphicLiftedFunction` on `X.centralDomain` with value
`X.centralValue` for every representative). -/
/-- At a requested central label the test input lies in the central domain and the raw jets are the complex independent
jets of the central value.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem MixedWeightedChart.central_jet_eq (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val} (hl : R'.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hc : X.LabelCentral array sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ X.centralDomain ∧ ∀ word',
      (E'.raw sign ⟨j.castSucc, α⟩).jet word' z = complexIndependentJet word' X.centralValue (T.input z) := by
  have hraw : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ = X.centralLifted := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign ⟨j.castSucc, α⟩ = X.centralLifted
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
        have hle : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ X.lead.val := hlead
        have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ = X.centralLifted := by
          unfold MixedWeightedChart.prefixRaw
          rw [if_pos hle]
        unfold mixedRaw
        rw [if_neg hidx, if_neg hnotabsent', dif_neg hlast]
        exact hprefix
  have hzseed : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  let seedCentral : LiftedEvaluation X.centralLifted (seed.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (seed.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : seedCentral.jet = (seed.raw sign ⟨j.castSucc, α⟩).jet :=
    liftedEvaluationJet_cast hraw (seed.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ :=
    seedCentral.locally_represented z hzseed
  have hlocalAt := hlocal z ⟨hWz, hzseed⟩
  have hxcentral : T.input z ∈ X.centralDomain := by
    simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction] using
      hlocalAt.1
  refine ⟨hxcentral, ?_⟩
  intro word'
  calc
    (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        (seed.raw sign ⟨j.castSucc, α⟩).jet word' z :=
      hE.raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed
    _ = complexIndependentJet word' X.centralValue (T.input z) := by
      have hjet := hlocalAt.2 word'
      rw [hjetCast] at hjet
      simpa [MixedWeightedChart.centralLifted, ExactZeroCharts.holomorphicLiftedFunction] using hjet


end Hilbert16.MixedLayers
