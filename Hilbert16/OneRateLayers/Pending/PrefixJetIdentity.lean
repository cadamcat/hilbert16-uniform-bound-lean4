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
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Prefix raw jets of a re-evaluated layer jet
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S} {E : FlagChartExtension D}

private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

private lemma liftedDomain_eq_of_eq {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

private lemma liftedValue_eq_of_eq {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.value r = g₂.value (h ▸ r) := by
  cases h
  rfl

/- Proof sketch. As `layerCentral_jet_eq` (Pending/CentralJetIdentity.lean). `hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩` from `hz`; `(Ev.raw sign _).locally_represented z hz'` gives a representative `r` with `T.input z ∈ ((layerCore …).raw sign _).domain r` and the jet identity at `w = z`. The core's raw function is `layerRaw Φ (layerChartData A) word (layerTree X C A word) (layerPrefixRaw …) sign ⟨j.castSucc, α⟩` (definitional). By `hp`: `j.val ≠ 0` (so `j.castSucc ≠ 0`), not absent, `j.castSucc ≠ Fin.last m`, so it is `layerPrefixRaw … sign ⟨j.castSucc, α⟩`, whose second branch (`dif_neg`: `¬ j.val ≤ lead`) has domain `layerPrefixDomain X C word (layerChartData A) j.val` and value `layerPrefixValue X C word (layerChartData A) j.val _ α` for every representative (proof irrelevance for the bound `j.val ≤ m`). -/
/-- On a room of a requested present label after the leading node, the raw jets of every evaluation are the independent jets of the prefix function at the test input, which lies in the prefix domain. -/
theorem layerPrefix_jet_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (Ev : PacketEvaluation (layerCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : layerLabelPrefix X C A word sign j α) {z : ℂ} (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ layerPrefixDomain X C word (layerChartData A) j.val ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)
          (T.input z) := by
  have hle : ¬((⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (layerLeadNode A).val) :=
    not_le.mpr hp.2.2
  have hraw : (layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
    change layerRaw Φ (layerChartData A) word (layerTree X C A word)
        (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
          (layerPrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ = _
    unfold layerRaw
    have hidx : j.castSucc ≠ 0 := by
      intro h
      apply hp.1
      simpa using congrArg Fin.val h
    have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
    rw [ite_eq_right hidx, ite_eq_right hp.2.1, dite_eq_right hlast]
  have hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩ :=
    hz
  let EvPrefix : LiftedEvaluation (layerPrefixRaw X C hC A word (layerChartExtension A)
      (layerChartData A) (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvPrefix.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    liftedEvaluationJet_cast hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := EvPrefix.locally_represented z hz'
  have hlocalAt := hlocal z ⟨hWz, hz'⟩
  refine ⟨?_, fun word' => ?_⟩
  · have hdom : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).domain r =
        layerPrefixDomain X C word (layerChartData A) j.val := by
      have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
      exact (liftedDomain_eq_of_eq hfun r).trans rfl
    rw [← hdom]
    exact hlocalAt.1
  · have hval : (layerPrefixRaw X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).value r =
        layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
      have hfun := (layerPrefixRaw.eq_1 X C hC A word (layerChartExtension A) (layerChartData A)
        (layerPrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
      exact (liftedValue_eq_of_eq hfun r).trans rfl
    have hjet := hlocalAt.2 word'
    rw [hjetCast, hval] at hjet
    exact hjet

end Hilbert16.OneRateLayers
