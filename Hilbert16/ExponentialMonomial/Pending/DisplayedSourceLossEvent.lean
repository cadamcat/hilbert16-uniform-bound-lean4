import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A common numerical loss event for fixed displayed sources -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Losses of one displayed source at a single base numerical cut, scaled by the
fixed factor and shift. Raw atoms use the raw-source certificate and a stronger
threshold; background atoms copy the base source and the raw and join losses.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
private theorem displayedFixedSourceTermLosses (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base)
    {eta c : ℝ} (heta : 0 ≤ eta) (hc : 0 ≤ c) (cut : RateThreshold m)
    (hbase : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (s : PacketSourceIndex (displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep h_src ι
      A_base E_base B_base N_buf H)) :
    DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base s.member s.atom s.term
      (H.lossFactor * eta) (H.lossFactor * c + H.lossShift) B_base.joinWeight H.joinReserve cut := by
  have hloss_le : eta ≤ H.lossFactor * eta :=
    le_mul_of_one_le_left heta H.raw_loss.factor_ge_one
  have hconst_le : c ≤ H.lossFactor * c + H.lossShift :=
    (le_mul_of_one_le_left hc H.raw_loss.factor_ge_one).trans
      (le_add_of_nonneg_right H.raw_loss.shift_nonneg)
  let hready_base : ∀ (i : ι) (u : ℝ),
      (displayedMergedThreshold B_base N_buf H.rawThreshold).Ready (A_base.test i).path u →
        B_base.threshold.Ready (A_base.test i).path u :=
    fun _ _ hr => displayedMergedThreshold_ready_base B_base N_buf H.rawThreshold hr
  let hready_raw : ∀ (i : ι) (u : ℝ),
      (displayedMergedThreshold B_base N_buf H.rawThreshold).Ready (A_base.test i).path u →
        H.rawThreshold.Ready (A_base.test i).path u :=
    fun _ _ hr => displayedMergedThreshold_ready_raw B_base N_buf H.rawThreshold hr
  rcases s with ⟨i, sign, j, a, ha, word, hw, direction, q⟩
  cases a with
  | raw side α =>
    have hL := H.rawSource_losses eta c heta hc cut hbase i sign j side α ha word hw direction q
    simp only [PacketSourceIndex.term, displayedUniformBoundsOfBase, displayedOutputSources,
      strengthenDecomposition]
    exact DisplayedTermLosses.strengthen F C γ scaleCoeff scaleRep h_src A_base E_base
      (hready_raw i) hL
  | background side j' l =>
    have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
    let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
      ⟨i, sign, j, _, displayedRequested_background F C γ scaleCoeff scaleRep ha, word,
        hWQ.2.2.1 hw, direction, q⟩
    have hL := displayedTermLosses_ofBase F C γ scaleCoeff scaleRep h_src A_base E_base B_base
      hbase hloss_le hconst_le H.joinReserve H.joinReserve_base s_b
      (.background side j' l) (fun _ _ => trivial)
      (H.raw_loss.at_source heta hc hbase s_b)
      (fun j₀ hj z hz hcut =>
        H.raw_join_loss.join_loss eta c heta hc s_b.member j₀ z
          (hbase.join_factor_loss s_b j₀ hj z hz hcut))
      (hready_base i)
    simp only [PacketSourceIndex.term, displayedUniformBoundsOfBase, displayedOutputSources,
      displayedDecompositionOfBase]
    exact hL
  | backgroundRaw l side α =>
    have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
    let s_b : PacketSourceIndex B_base.toUniformPacketBounds :=
      ⟨i, sign, j, _, displayedRequested_backgroundRaw F C γ scaleCoeff scaleRep h_src ha, word,
        hWQ.2.2.1 hw, direction, q⟩
    have hL := displayedTermLosses_ofBase F C γ scaleCoeff scaleRep h_src A_base E_base B_base
      hbase hloss_le hconst_le H.joinReserve H.joinReserve_base s_b
      (.backgroundRaw l side α) (by
        intro z hd
        obtain ⟨v, hv, hs, hb, he, ho, hz⟩ := hd
        exact ⟨v, hWQ.2.2.2.1 v hv, hs, hb, he, ho,
          (A_base.test i).ownerRegion_weaken_subset hWQ _ _ _ hz⟩)
      (H.raw_loss.at_source heta hc hbase s_b)
      (fun j₀ hj z hz hcut =>
        H.raw_join_loss.join_loss eta c heta hc s_b.member j₀ z
          (hbase.join_factor_loss s_b j₀ hj z hz hcut))
      (hready_base i)
    simp only [PacketSourceIndex.term, displayedUniformBoundsOfBase, displayedOutputSources,
      displayedDecompositionOfBase]
    exact hL
  | logarithm _ _ _ => exact (displayedRequested_not_logarithm F C γ scaleCoeff scaleRep ha).elim
  | cutoff _ => exact (displayedRequested_not_cutoff F C γ scaleCoeff scaleRep ha).elim

/-- At the same cut, the fixed displayed sources inherit the base numerical
losses, with the factor and shift already stored in the displayed raw input.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452. -/
theorem displayedNumericalSourceLossBoundsOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base)
    {eta c K : ℝ} (heta : 0 ≤ eta) (hc : 0 ≤ c) (cut : RateThreshold m)
    (hNum : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta c cut)
    (hK : H.lossFactor * c + H.lossShift ≤ K) :
    NumericalSourceLossBounds
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      (displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H)
      (displayedFixedSourceLossDataOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H)
      (H.lossFactor * eta) K cut := by
  let cOut := H.lossFactor * c + H.lossShift
  have hconst : cOut ≤ K := hK
  have hbump {bound cost : ℝ} (h : bound ≤ (H.lossFactor * eta) * cost + cOut) : bound ≤ (H.lossFactor * eta) * cost + K :=
    h.trans (add_le_add_right hconst _)
  have hmono_last {bound head : ℝ} (h : bound ≤ head + cOut) : bound ≤ head + K :=
    h.trans (add_le_add_right hconst _)
  have hterms : ∀ s : PacketSourceIndex (displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep
      h_src ι A_base E_base B_base N_buf H),
      DisplayedTermLosses F C γ scaleCoeff scaleRep h_src A_base E_base s.member s.atom s.term
        (H.lossFactor * eta) cOut B_base.joinWeight H.joinReserve cut :=
    fun s => displayedFixedSourceTermLosses F C γ scaleCoeff scaleRep h_src ι A_base E_base
      B_base N_buf H heta hc cut hNum s
  have hWQ := displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src
  have rooms (i : ι) (sign : Bool) (j : Fin m) :
      ((A_base.weaken hWQ rfl).test i).geometry.room sign j =
        (A_base.test i).geometry.room sign j :=
    (A_base.test i).weaken_room_of_backstep hWQ rfl sign j
  refine
    { cost_large := fun s z hz hcut => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have hL := L.cost_large z hzuse hcut hv
        exact hL
      cutoff_raw_loss := fun s hn sign α word hword z hz hcut demand hdom => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have demand := PacketTest.mainLossDemandAt_mono
          ((A_base.test s.member).ownerRegion_weaken_subset hWQ) demand
        have hL := L.raw_loss hn sign α word hword z hzuse hcut hv demand hdom
        exact hbump hL
      cutoff_background_raw_loss := fun s hn sign j α l hlabel word hword z hz hcut demand hdom => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have demand := PacketTest.backgroundDemandAt_mono
          ((A_base.test s.member).ownerRegion_weaken_subset hWQ) demand
        have hL := L.background_raw_loss hn sign j α l hlabel word hword z hzuse hcut hv demand hdom
        exact hbump hL
      cutoff_background_loss := fun s hn l word hword z hz hcut => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have hL := L.background_loss hn l word hword z hzuse hcut hv
        exact hbump hL
      cutoff_rule_loss := fun s cf r hr hd hl cos hc hmech word hword z hz hcut => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have hL := L.rule_loss cf r hr hd hl cos hc hmech word hword z hzuse hcut hv
        exact hbump hL
      cutoff_normalization_loss := fun s hn r hr hband word hword z hz hcut => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        simp only [displayedFixedSourceLossDataOfBase]
        have hL := L.normalization_loss hn r hr hband word hword z hzuse hcut hv
        exact hbump hL
      cutoff_scale_loss := fun s hn sign j l hjl z hz hcut hroom => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        rw [rooms] at hroom
        have hL := L.scale_loss hn sign j l hjl z hzuse hcut hv hroom
        exact hbump hL
      join_normalization_loss := fun s j hj r hr hband word hword z hz hcut hcollar => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        simp only [displayedFixedSourceLossDataOfBase]
        rw [rooms] at hcollar
        have hL := L.join_normalization_loss j hj r hr hband word hword z hzuse hcut hv hcollar
        exact hmono_last hL
      later_join_normalization_loss := fun s j hj r hr hlt word hword z hz hcut hdom => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        simp only [displayedFixedSourceLossDataOfBase]
        rw [rooms] at hdom
        have hL := L.later_join_normalization_loss j hj r hr hlt word hword z hzuse hcut hv hdom
        exact hmono_last hL
      join_factor_loss := fun s j hj z hz hcut => by
        have L := hterms s
        obtain ⟨hzuse, hv⟩ := hz
        have hL := L.join_factor_loss j hj z hzuse hcut hv
        exact JoinFactorsBoundedAt.mono hL (add_le_add_right hconst _) }

/-- Transport one base numerical event to the same fixed displayed sources.
Source: 03-separation.tex:187–204; 04-calculus.tex:407–452.

For epsilon > 0 take eta := epsilon / H.lossFactor, using
H.raw_loss.factor_ge_one. Apply B_base.sourceLossEvent eta ONCE; fix
c := max 0 Kbase before all members, labels and sources. Take the output
constant above H.lossFactor * c + H.lossShift and zero. Join the event cut
with the fixed output baseline, retaining the base and raw baselines and
all numerical readiness. At this SAME cut use H.rawSource_losses eta c on
every raw term, then DisplayedTermLosses.strengthen. For background atoms
use displayedTermLosses_ofBase, H.raw_loss.at_source and
H.raw_join_loss.join_loss; eta <= epsilon and c <= H.lossFactor*c+H.lossShift.
Project all ten loss fields plus cost_large (including joins); use
H.lossFactor * eta = epsilon and monotonicity in the output constant.
Fixed U/data, full source costs and prefactors, current join weight and
reserve, all containing-room scales and later joins precede epsilon.
No common modulus or pointwise choice is used. -/
theorem displayedFixedSourceLossEventOfBase (F : FlagSignature m k)
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base)
    (N_buf : ℕ)
    (H : DisplayedBaseRawInput F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base) :
    FixedSourceLossEvent
      (A_base.weaken (displayedMergeRequest_refines_right F C γ scaleCoeff scaleRep R Q h_src) rfl)
      (fun i => displayedEvaluationOfBase F C γ scaleCoeff scaleRep h_src (E_base i))
      (displayedUniformBoundsOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H)
      (displayedFixedSourceLossDataOfBase F C γ scaleCoeff scaleRep h_src ι A_base E_base B_base N_buf H) := by
  unfold FixedSourceLossEvent EventuallyInFamilyThreshold
  intro epsilon hε
  have hfactor_pos : 0 < H.lossFactor :=
    lt_of_lt_of_le one_pos H.raw_loss.factor_ge_one
  let eta : ℝ := epsilon / H.lossFactor
  have heta_pos : 0 < eta := div_pos hε hfactor_pos
  have heta : 0 ≤ eta := heta_pos.le
  have heps : H.lossFactor * eta = epsilon :=
    mul_div_cancel₀ epsilon (ne_of_gt hfactor_pos)
  obtain ⟨Kbase, Hbase, hFamily, hRetain⟩ := B_base.sourceLossEvent eta heta_pos
  let c : ℝ := max 0 Kbase
  have hc : 0 ≤ c := le_max_left _ _
  have hKbase : Kbase ≤ c := le_max_right _ _
  let cOut : ℝ := H.lossFactor * c + H.lossShift
  let Tm : RateThreshold m := displayedMergedThreshold B_base N_buf H.rawThreshold
  let H0 : RateThreshold m := ⟨Tm.comparisons ++ Hbase.comparisons⟩
  refine ⟨max 0 cOut, H0, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact B_base.threshold_expressions e he
      · rcases List.mem_append.mp he with he | he
        · exact scaleThreshold_expressions A_base N_buf e he
        · exact H.rawThreshold_expressions e he
    · exact hFamily e he
  · intro K Hcut hK hH0
    refine ⟨le_trans (le_max_left 0 cOut) hK, ?_⟩
    intro _
    have hNum : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
        B_base.fixedSourceLossData eta c Hcut := by
      have hHbase : ∀ e ∈ Hbase.comparisons, e ∈ Hcut.comparisons :=
        fun e he => hH0 e (List.mem_append_right _ he)
      have hTail := hRetain c Hcut hKbase hHbase
      have hBaseThr : ∀ e ∈ B_base.threshold.comparisons, e ∈ Hcut.comparisons :=
        fun e he => hH0 e (List.mem_append_left _ (List.mem_append_left _ he))
      exact hTail.2 hBaseThr
    have h := displayedNumericalSourceLossBoundsOfBase F C γ scaleCoeff scaleRep h_src ι
      A_base E_base B_base N_buf H heta hc Hcut hNum ((le_max_right 0 cOut).trans hK)
    rwa [heps] at h

#print axioms displayedNumericalSourceLossBoundsOfBase
#print axioms displayedFixedSourceLossEventOfBase

end Hilbert16.ExponentialMonomial
