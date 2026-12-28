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
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityCentralJetEq
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityPrefixJetEq
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
/-! # Central jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}


/-- Casting the jets of a lifted evaluation along an equality of lifted functions. -/
private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- The central raw identity holds at every point of its evaluation domain.
Copy the case split proving `MixedChargeChart.central_jet_eq`: the raw lifted function is
`mixedCentral` under `hc`. Apply `Ev.raw.locally_represented` directly at `hz`, transport
along that function equality, and read the representative's domain and independent jets.
No requested-label or room membership is used once evaluation-domain membership is given.
Source: `08-mixed.tex:209–305`; `04-calculus.tex:90–100`. -/
theorem MixedChargeChart.central_raw_jet_eq_of_mem_domain (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : X.LabelCentral array sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ mixedCentralDomain X.passage X.data ∧ ∀ w,
      (Ev.raw sign ⟨j.castSucc, α⟩).jet w z =
        complexIndependentJet w
          (fun x => mixedComplexJet X.passage C word (X.data.point x)) (T.input z) := by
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
        have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ =
            mixedCentral X.passage X.data word := by
          unfold MixedChargeChart.prefixRaw
          rw [if_pos hle]
        unfold mixedRaw
        rw [if_neg hidx, if_neg hnotabsent', dif_neg hlast]
        exact hprefix
  let EvCentral : LiftedEvaluation (mixedCentral X.passage X.data word)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvCentral.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    liftedEvaluationJet_cast hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, _hWopen, hWz, _htag, hlocal⟩ := EvCentral.locally_represented z hz
  have hlocalAt := hlocal z ⟨hWz, hz⟩
  have hxcentral : T.input z ∈ mixedCentralDomain X.passage X.data := by
    simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hlocalAt.1
  refine ⟨hxcentral, fun w => ?_⟩
  have hjet := hlocalAt.2 w
  rw [hjetCast] at hjet
  simpa [mixedCentral, ExactZeroCharts.holomorphicLiftedFunction] using hjet

end Hilbert16.MixedLayers
