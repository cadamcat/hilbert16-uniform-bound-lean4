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
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.Retest.FormalArray
/-! # Charge extraction jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Transport of a lifted evaluation's jets along an equality of lifted functions. -/
private theorem liftedEvaluationJet_cast_domain {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- Every independent jet of the identically zero function vanishes. -/
private theorem complexIndependentJet_zero_domain {N : ℕ} (word : List (ComplexDerivativeSlot N))
    (x : ComplexSpace N) : complexIndependentJet word (fun _ => (0 : ℂ)) x = 0 := by
  induction word generalizing x with
  | nil => rfl
  | cons slot rest ih =>
    simp only [complexIndependentJet]
    rw [show complexIndependentJet rest (fun _ => (0 : ℂ)) = fun _ => 0 from funext ih]
    simp

/-- The charge-extraction raw identity holds at every point of its evaluation domain.
Copy the function equalities of `MixedChargeChart.prefix_jet_eq`, splitting by the sign of
the charge. Use the actual evaluation's local representative at `hz` directly, instead of
obtaining `hz` from requested-band membership or comparing with a re-evaluation. The positive
case is the holomorphic extraction; the negative case is the zero lifted function.
Source: `08-mixed.tex:438–517,1138–1225`; `04-calculus.tex:90–100`. -/
theorem MixedChargeChart.prefix_raw_jet_eq_of_mem_domain (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : X.LabelPrefix array sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    (∀ hν : 0 ≤ mixedLeadCharge A α,
      T.input z ∈ (X.rawPres _ hν).extractDomain j.val ∧ ∀ w,
        (Ev.raw sign ⟨j.castSucc, α⟩).jet w z =
          complexIndependentJet w ((X.rawPres _ hν).extract j.val j.isLt.le α) (T.input z)) ∧
    (¬ 0 ≤ mixedLeadCharge A α → ∀ w, (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = 0) := by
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
  refine ⟨fun hν => ?_, fun hneg w => ?_⟩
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
    let evP : LiftedEvaluation
        (ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k)
          ((X.rawPres (mixedLeadCharge A α) hν).extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).extract j.val j.isLt.le α)
          ((X.rawPres (mixedLeadCharge A α) hν).isOpen_extractDomain j.val)
          ((X.rawPres (mixedLeadCharge A α) hν).analyticOnNhd_extract j.val j.isLt.le α))
        (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
      hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
    have hjetCast : evP.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
      liftedEvaluationJet_cast_domain hraw _
    obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := evP.locally_represented z hz
    have hloc := hlocal z ⟨hWz, hz⟩
    refine ⟨?_, fun w => ?_⟩
    · simpa [ExactZeroCharts.holomorphicLiftedFunction] using hloc.1
    · calc
        (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = evP.jet w z := by rw [hjetCast]
        _ = complexIndependentJet w ((X.rawPres (mixedLeadCharge A α) hν).extract
              j.val j.isLt.le α) (T.input z) := by
          have hjet := hloc.2 w
          simpa [ExactZeroCharts.holomorphicLiftedFunction] using hjet
  · have hprefix : X.prefixRaw sign ⟨j.castSucc, α⟩ = zeroLifted (FlagLift F) (n + k) := by
      unfold MixedChargeChart.prefixRaw
      rw [if_neg hge, dif_neg hneg]
    have hraw := hrawPrefix.trans hprefix
    let evZ : LiftedEvaluation (zeroLifted (FlagLift F) (n + k))
        (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
      hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
    have hjetCast : evZ.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
      liftedEvaluationJet_cast_domain hraw _
    obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := evZ.locally_represented z hz
    have hloc := hlocal z ⟨hWz, hz⟩
    calc
      (Ev.raw sign ⟨j.castSucc, α⟩).jet w z = evZ.jet w z := by rw [hjetCast]
      _ = complexIndependentJet w ((zeroLifted (FlagLift F) (n + k)).value r) (T.input z) :=
        hloc.2 w
      _ = 0 := complexIndependentJet_zero_domain w (T.input z)

end Hilbert16.MixedLayers
