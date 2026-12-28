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
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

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

/- Proof sketch. As `mixedCentral_jet_eq`. Here `j.val ≠ 0`, `¬ labelAbsent`, `lead < j` (`hp`), the label is not
terminal, so the raw function is `X.prefixRaw sign ⟨j.castSucc, α⟩`, whose first branch fails (`lead < j`). If
`0 ≤ mixedLeadCharge A α` it is `ExactZeroCharts.holomorphicLiftedFunction` with domain
`(X.rawPres _ hν).extractDomain j.val` and value its `extract j.val _ α` (proof-irrelevant in the bound
`j.val ≤ m`); otherwise it is `zeroLifted`, whose jets vanish. -/
/-- At a requested prefix label after the leading node the raw jets are the complex independent jets of the extraction
of the label's charge presentation when the charge is nonnegative, and vanish otherwise. -/
theorem MixedChargeChart.prefix_jet_eq (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {R' : PacketRequest m n k b} {T : PacketTest F n b R'}
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : X.LabelPrefix array sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    (∀ hν : 0 ≤ mixedLeadCharge A α,
      T.input z ∈ (X.rawPres _ hν).extractDomain j.val ∧ ∀ word',
        (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
          complexIndependentJet word' ((X.rawPres _ hν).extract j.val j.isLt.le α) (T.input z)) ∧
    (¬ 0 ≤ mixedLeadCharge A α → ∀ word', (E'.raw sign ⟨j.castSucc, α⟩).jet word' z = 0) := by
  obtain ⟨hj0, hnotabsent, hlead⟩ := hp
  have hroot : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
    intro h
    exact hj0 (congrArg Fin.val h)
  have hlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
    intro h
    have hv : j.val = m := congrArg Fin.val h
    omega
  have hge : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (mixedLeadNode A).val := by
    have hv : (⟨j.castSucc, α⟩ : PacketLabel m).1.val = j.val := rfl
    omega
  have hnotabsent' : ¬ labelAbsent (supportPacketTree array X.monoid X.monoid_finite) sign
      ⟨j.castSucc, α⟩ := hnotabsent
  have hrawPrefix : ((X.jet array).toCore X.nodes_pos).raw sign ⟨j.castSucc, α⟩ =
      X.prefixRaw sign ⟨j.castSucc, α⟩ := by
    change mixedRaw (mixedCentral X.passage X.data word)
      (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw sign ⟨j.castSucc, α⟩ =
      X.prefixRaw sign ⟨j.castSucc, α⟩
    unfold mixedRaw
    rw [if_neg hroot, if_neg hnotabsent', dif_neg hlast]
  have hzseed : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  refine ⟨fun hν => ?_, fun hneg word' => ?_⟩
  · have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ =
        ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres (mixedLeadCharge A α) hν).extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).extract j.val j.isLt.le α)
          ((X.rawPres (mixedLeadCharge A α) hν).isOpen_extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).analyticOnNhd_extract j.val j.isLt.le α) := by
      unfold MixedChargeChart.prefixRaw
      rw [if_neg hge, dif_pos hν]
      rfl
    have hraw := hrawPrefix.trans hprefix
    let seedP : LiftedEvaluation
        (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres (mixedLeadCharge A α) hν).extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).extract j.val j.isLt.le α)
          ((X.rawPres (mixedLeadCharge A α) hν).isOpen_extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).analyticOnNhd_extract j.val j.isLt.le α))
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
            ((X.rawPres (mixedLeadCharge A α) hν).extract j.val j.isLt.le α) (T.input z) := by
        have hjet := hloc.2 word''
        rw [hjetCast] at hjet
        exact hjet
  · have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedChargeChart.prefixRaw
      rw [if_neg hge, dif_neg hneg]
    have hraw := hrawPrefix.trans hprefix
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
