import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolySourceLossEvent
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
/-!
# Differentiated bounds of the polynomial packet from its base

The same fixed polynomial sources, normalization functions and join reserve
carry a common numerical loss event at every positive loss level.
Source: 04-calculus.tex:245–313,407–452.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Differentiated bounds of the polynomial evaluations from the base bounds
and the raw-side input. -/
def polyDifferentiatedBoundsOfBase (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base) :
    DifferentiatedPacketBounds
      (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
      (fun i => polyEvalOfBase A evalMap p h_src (E_base i)) :=
  let hWQ := polyOverlay_refines_right A evalMap p h_src
  let A_t := A_base.weaken hWQ rfl
  let E := fun i => polyEvalOfBase A evalMap p h_src (E_base i)
  let T_merged := polyMergedThreshold B_base H.rawThreshold
  let C0 : ℝ := max (max B_base.constant H.C_raw) H.C_tr
  have hbase_le : B_base.constant ≤ C0 :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hraw_le : H.C_raw ≤ C0 :=
    (le_max_right _ _).trans (le_max_left _ _)
  have htr_le : H.C_tr ≤ C0 := le_max_right _ _
  have hC0_pos : 0 < C0 := lt_of_lt_of_le B_base.constant_positive hbase_le
  have hC0_nn : 0 ≤ C0 := le_of_lt hC0_pos
  have hent : ∀ (i : ι) (j : Fin m), 0 ≤ (A_t.test i).path.enteringExceptional j :=
    fun i j => (A_t.test i).path.enteringExceptional_nonnegative j
  have hreq_bg : ∀ sign j α l,
      RequestedBackgroundLabel (R.overlay Q) sign j α l →
        RequestedBackgroundLabel Q sign j α l := by
    rintro sign j α l ⟨u, hu, hs, hb, hl⟩
    exact ⟨u, hWQ.2.2.2.1 u hu, hs, hb, hl⟩
  let U := polyUniformBoundsOfBase A evalMap p h_src ι A_base E_base B_base H
  { toUniformPacketBounds := U
    fixedSourceLossData := polyFixedSourceLossDataOfBase A evalMap p h_src ι A_base E_base B_base H
    sourceLossEvent := polyFixedSourceLossEventOfBase A evalMap p h_src ι A_base E_base B_base H
    background_transition :=
      polyBackgroundTransitionOfBase A evalMap p h_src ι A_base E_base B_base
        T_merged hbase_le
        (fun _ _ hr => polyMergedThreshold_ready_base B_base H.rawThreshold hr)
    background_label_transition := fun l sign j α t ht hα hreq =>
      polyBackgroundLabelTransitionOfBase A evalMap p h_src ι A_base E_base
        B_base T_merged hbase_le
        (fun _ _ hr => polyMergedThreshold_ready_base B_base H.rawThreshold hr)
        l sign j α t ht hα hreq
    differentiated_background_join := fun i sign j h l word hw z hz hr =>
      (B_base.differentiated_background_join i sign j h l word (hWQ.2.2.1 hw) z ((A_base.test i).weaken_collar_subset hWQ hz)
        (polyMergedThreshold_ready_base B_base H.rawThreshold hr)).trans
        (mul_le_mul_of_nonneg_right hbase_le (Real.exp_nonneg _)) }



/-- Base safe columns are safe columns of the assembled polynomial bounds. -/
theorem polyDifferentiatedBoundsOfBase_column (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base)
    (i : ι) (u : ℝ) (hcol_base : SafeColumn (E_base i) B_base.threshold B_base.constant u) :
    SafeColumn (polyEvalOfBase A evalMap p h_src (E_base i))
      (polyDifferentiatedBoundsOfBase A evalMap p h_src ι A_base E_base B_base H).threshold
      (polyDifferentiatedBoundsOfBase A evalMap p h_src ι A_base E_base B_base H).constant u :=
  polySafeColumnOfBase A evalMap p h_src ι A_base E_base B_base H i u hcol_base

/-- The assembled polynomial bounds keep the base safe columns, are
loss-controlled wherever the base is, every polynomial cutoff source lies in a
base cutoff source with the same cost, and every polynomial join source lies in
a base join source and keeps its reserved join precision.
Source: 04-calculus.tex:305–310,407–452. -/
theorem polyDifferentiatedBoundsOfBase_output (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i)) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A evalMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (H : PolyRawInput A evalMap p h_src ι A_base E_base B_base) :
    PreparedBoundsOutput B_base
      (polyDifferentiatedBoundsOfBase A evalMap p h_src ι A_base E_base B_base H) where
  safe_columns := polyDifferentiatedBoundsOfBase_column A evalMap p h_src ι A_base E_base B_base H
  loss_transport := by
    refine ⟨H.lossFactor, H.lossOffset, H.lossFactor_nonnegative, H.lossOffset_nonnegative, ?_, ?_⟩
    · intro eta c heta hc i sign j z U hz hB
      have hWQ := polyOverlay_refines_right A evalMap p h_src
      have hmono : ∀ t, t ≤ eta * U + c →
          t ≤ (H.lossFactor * eta) * U + (H.lossFactor * c + H.lossOffset) :=
        fun t ht => by
          have hb := H.raw_loss.base_le eta c heta hc i sign j z U hz hB
          calc
            t ≤ H.lossFactor * (eta * U + c) + H.lossOffset := ht.trans hb
            _ = (H.lossFactor * eta) * U + (H.lossFactor * c + H.lossOffset) := by ring
      have hraw := H.raw_loss.raw_loss eta c heta hc i sign j z U hz hB
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hB
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro sign' α' hl word hw hd
        calc
          _ ≤ H.lossFactor * (eta * U + c) + H.lossOffset := hraw sign' α'
            (PacketTest.mainLossDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset hWQ) hl)
            word hw hd
          _ = (H.lossFactor * eta) * U + (H.lossFactor * c + H.lossOffset) := by ring
      · rintro sign' j' α l ⟨u, hu, hs, hbn, hlab⟩ word hw demand hd
        obtain ⟨v, hv, hs', hb', hl', ho', hvz⟩ := demand
        exact hmono _ (h2 sign' j' α l ⟨u, hWQ.2.2.2.1 u hu, hs, hbn, hlab⟩ word (hWQ.2.2.1 hw)
          ⟨v, hWQ.2.2.2.1 v hv, hs', hb', hl', ho',
            (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hvz⟩ hd)
      · intro l word hw
        exact hmono _ (h3 l word (hWQ.2.2.1 hw))
      · intro r hr hb word hw
        change logPlusNorm ((polyOutNormalization A evalMap p R ι
          (A_base.weaken (polyOverlay_refines_right A evalMap p h_src) rfl)
          (fun i => polyEvalOfBase A evalMap p h_src (E_base i)) i sign r hr).jet word z) ≤ _
        have hzr : z ∈ ((A_base.test i).geometry.room sign r.band).domain := hb ▸ hz
        rw [polyOutNormalization_jet_eq_base A evalMap p h_src A_base E_base
          i sign r hr (B_base.normalization i sign r hr) word hzr]
        exact hmono _ (h4 r hr hb word (hWQ.2.2.1 hw))
      · intro sign' j' l hjl hd
        exact hmono _ (h5 sign' j' l hjl ((A_base.test i).weaken_domain_subset hWQ hd))
    · exact H.raw_join_loss.join_loss
  sources := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ hn
    have hWQ := polyOverlay_refines_right A evalMap p h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5⟩ := H.rawSource_base i sign j s α ha word hw direction q hn
      refine ⟨s_b, h1, h2, h3, h4, fun z hz => ?_, fun z hz => ?_⟩
      · exact (h5 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1)
          (polyMergedThreshold_ready_raw B_base H.rawThreshold hz.1.1.2.2) hz.2).1
      · exact (h5 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1)
          (polyMergedThreshold_ready_raw B_base H.rawThreshold hz.1.1.2.2) hz.2).2
    | background s j' l =>
      refine ⟨⟨i, sign, j, _, polyOutRequested_background A evalMap p ha, word,
        hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, fun z _ => rfl⟩
      · have := hn
        simpa [PacketSourceIndex.term, polyDifferentiatedBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, polyMergedThreshold_ready_base B_base H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        trivial
    | backgroundRaw l s α =>
      refine ⟨⟨i, sign, j, _, polyOutRequested_backgroundRaw A evalMap p h_src ha,
        word, hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, fun z _ => rfl⟩
      · have := hn
        simpa [PacketSourceIndex.term, polyDifferentiatedBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, polyMergedThreshold_ready_base B_base H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        obtain ⟨v, hv, hs, hb, he, ho, hz'⟩ := hz.1.2
        exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz'⟩
    | logarithm _ _ _ => exact (polyOutRequested_not_logarithm A evalMap p ha).elim
    | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim
  joins := by
    rintro ⟨i, sign, j, a, ha, word, hw, direction, q⟩ j₀ hn
    have hWQ := polyOverlay_refines_right A evalMap p h_src
    cases a with
    | raw s α =>
      obtain ⟨s_b, h1, h2, h3, h4, h5, h6⟩ :=
        H.rawSource_join_base i sign j s α ha word hw direction q j₀ hn
      exact ⟨s_b, h1, h2, h3, h4, fun z hz =>
        h6 z ((A_base.test i).weaken_domain_subset hWQ hz.1.1.1.1) (polyMergedThreshold_ready_raw B_base H.rawThreshold hz.1.1.2.2) hz.2, h5⟩
    | background s j' l =>
      refine ⟨⟨i, sign, j, _, polyOutRequested_background A evalMap p ha, word,
        hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, ?_⟩
      · have := hn
        simpa [PacketSourceIndex.term, polyDifferentiatedBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, polyMergedThreshold_ready_base B_base H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        trivial
      · exact mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos (PacketSource.precision_positive _) (PacketSource.costLower_positive _)).le
    | backgroundRaw l s α =>
      refine ⟨⟨i, sign, j, _, polyOutRequested_backgroundRaw A evalMap p h_src ha,
        word, hWQ.2.2.1 hw, direction, q⟩, ?_, rfl, rfl, rfl, fun z hz => ?_, ?_⟩
      · have := hn
        simpa [PacketSourceIndex.term, polyDifferentiatedBoundsOfBase, polyOutOutputSources,
          polyOutDecompositionOfBase, polyOutSourceOfBase, polyOutMechanism_joinIndex] using this
      · refine ⟨⟨⟨(A_base.test i).ownerRegion_weaken_subset hWQ sign j .band hz.1.1.1,
          hz.1.1.2.1, polyMergedThreshold_ready_base B_base H.rawThreshold hz.1.1.2.2⟩, ?_⟩, hz.2⟩
        obtain ⟨v, hv, hs, hb, he, ho, hz'⟩ := hz.1.2
        exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz'⟩
      · exact mul_le_mul_of_nonneg_right H.joinReserve_base
          (mul_pos (PacketSource.precision_positive _) (PacketSource.costLower_positive _)).le
    | logarithm _ _ _ => exact (polyOutRequested_not_logarithm A evalMap p ha).elim
    | cutoff _ => exact (polyOutRequested_not_cutoff A evalMap p ha).elim

end Hilbert16.PacketCalculus
