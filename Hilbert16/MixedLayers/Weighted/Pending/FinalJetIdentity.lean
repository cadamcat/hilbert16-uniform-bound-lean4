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
import Hilbert16.MixedLayers.Weighted.Pending.CentralJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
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
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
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

/-- Transport of a lifted evaluation's jets along an equality of lifted functions. -/
private theorem liftedEvaluationJet_cast {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- Every independent jet of the identically zero function vanishes. -/
private theorem complexIndependentJet_zero {N : ℕ} (word : List (ComplexDerivativeSlot N))
    (x : ComplexSpace N) : complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    simp only [complexIndependentJet]
    rw [show complexIndependentJet rest (fun _ => (0 : ℂ)) = fun _ => 0 from funext ih]
    simp

/- Proof sketch. As `weighted_jet_eq` with the final branch of `X.prefixRaw` (`binLimit ≤ j`):
`ExactZeroCharts.holomorphicLiftedFunction` on the extraction domain of the label's bin. -/
/-- At a requested label of a band without bins the raw jets are the jets of the extraction of the label's bin.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem MixedWeightedChart.final_jet_eq (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val} (hl : R'.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hp : X.LabelFinal array sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    (∀ hν : 0 ≤ X.charge α,
      T.input z ∈ (X.rawPres _ hν true (X.finalBin α)).extractDomain j.val ∧ ∀ word',
        (E'.raw sign ⟨j.castSucc, α⟩).jet word' z = complexIndependentJet word'
          ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α) (T.input z)) ∧
    (¬ 0 ≤ X.charge α → ∀ word', (E'.raw sign ⟨j.castSucc, α⟩).jet word' z = 0) := by
  obtain ⟨hj0, hnotabsent, hlead, hbinLimit⟩ := hp
  have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    exact hj0 (congrArg Fin.val h)
  have hlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv : j.val = m := congrArg Fin.val h
    omega
  have hlt : X.lead.val < j.val := hlead
  have hv : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = j.val := rfl
  have hge : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ X.lead.val := by
    omega
  have hbin : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val < X.binLimit := by
    omega
  have hnotabsent' : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign
      ⟨j.castSucc, α⟩ := hnotabsent
  have hrawFinal : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ =
      X.prefixRaw sign ⟨j.castSucc, α⟩ := by
    change mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite)
      X.prefixRaw sign ⟨j.castSucc, α⟩ = X.prefixRaw sign ⟨j.castSucc, α⟩
    unfold mixedRaw
    rw [if_neg hroot, if_neg hnotabsent', dif_neg hlast]
  have hzseed : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  refine ⟨fun hν => ?_, fun hneg word' => ?_⟩
  · have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ =
        ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres _ hν true (X.finalBin α)).extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α)
          ((X.rawPres _ hν true (X.finalBin α)).isOpen_extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).analyticOnNhd_extract j.val j.isLt.le α) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_pos hν, if_neg hbin]
      rfl
    have hraw := hrawFinal.trans hprefix
    let seedP : LiftedEvaluation
        (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres _ hν true (X.finalBin α)).extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α)
          ((X.rawPres _ hν true (X.finalBin α)).isOpen_extractDomain j.val)
          ((X.rawPres _ hν true (X.finalBin α)).analyticOnNhd_extract j.val j.isLt.le α))
        (seed.domain sign ⟨j.castSucc, α⟩) T.input :=
      hraw ▸ (seed.raw sign ⟨j.castSucc, α⟩)
    have hjetCast : seedP.jet = (seed.raw sign ⟨j.castSucc, α⟩).jet :=
      liftedEvaluationJet_cast hraw _
    obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := seedP.locally_represented z hzseed
    have hloc := hlocal z ⟨hWz, hzseed⟩
    refine ⟨hloc.1, fun word'' => ?_⟩
    calc
      (E'.raw sign ⟨j.castSucc, α⟩).jet word'' z =
          (seed.raw sign ⟨j.castSucc, α⟩).jet word'' z :=
        hE.raw_jet sign ⟨j.castSucc, α⟩ word'' z hzseed
      _ = complexIndependentJet word''
            ((X.rawPres _ hν true (X.finalBin α)).extract j.val j.isLt.le α) (T.input z) := by
        have hjet := hloc.2 word''
        rw [hjetCast] at hjet
        exact hjet
  · have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedWeightedChart.prefixRaw
      rw [if_neg hge, dif_neg hneg]
    have hraw := hrawFinal.trans hprefix
    let seedZ : LiftedEvaluation (zeroLifted (FlagLift F) (n + k))
        (seed.domain sign ⟨j.castSucc, α⟩) T.input :=
      hraw ▸ (seed.raw sign ⟨j.castSucc, α⟩)
    have hjetCast : seedZ.jet = (seed.raw sign ⟨j.castSucc, α⟩).jet :=
      liftedEvaluationJet_cast hraw _
    obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := seedZ.locally_represented z hzseed
    have hloc := hlocal z ⟨hWz, hzseed⟩
    calc
      (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
          (seed.raw sign ⟨j.castSucc, α⟩).jet word' z :=
        hE.raw_jet sign ⟨j.castSucc, α⟩ word' z hzseed
      _ = complexIndependentJet word' ((zeroLifted (FlagLift F) (n + k)).value r) (T.input z) := by
        have hjet := hloc.2 word'
        rw [hjetCast] at hjet
        exact hjet
      _ = 0 := complexIndependentJet_zero word' (T.input z)


end Hilbert16.MixedLayers
