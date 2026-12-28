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
import Hilbert16.OneRateLayers.LayerDispersal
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
/-! # Central raw jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Transport of the jet of a lifted evaluation along an equality of lifted functions. -/
private theorem centralEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- Repeat layerCentral_jet_eq with Ev directly and the given raw-domain membership.
The proof of equality with layerCentral depends only on layerLabelCentral. Cast the
raw evaluation along that equality, use locally_represented at z, and read its
single-valued domain and value. No requested label or room hypothesis is needed.
Source: `07-regular.tex:449–451,528–557`; `04-calculus.tex:90–109`. -/
theorem layerCentral_jet_eq_of_mem_domain (X : LayerChargeDescription Φ)
    (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : layerLabelCentral X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ layerCentralDomain Φ (layerChartData A) ∧
      ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z =
        complexIndependentJet wd
          (fun x => layerComplexJet Φ C word ((layerChartData A).point x)) (T.input z) := by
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
  let evCentral : LiftedEvaluation (layerCentral Φ (layerChartData A) word)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : evCentral.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    centralEvaluationJet_cast hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := evCentral.locally_represented z hz
  have hlocalAt := hlocal z ⟨hWz, hz⟩
  refine ⟨hlocalAt.1, ?_⟩
  intro wd
  have hjet := hlocalAt.2 wd
  rw [hjetCast] at hjet
  exact hjet

end Hilbert16.OneRateLayers
