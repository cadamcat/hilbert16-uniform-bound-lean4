import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.SourceLoss.Common
import Hilbert16.OneRateLayers.Pending.SourceLoss.RawLoss
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.RawJetBounds
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.SourceLoss.ScaleLoss
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # Eventual logarithmic losses of stable cutoff sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- All requested raw jets have arbitrarily small logarithmic loss relative to the fixed leading cost.
Fix the family room-growth constant first and apply the leading comparison at a positive fraction of δ;
keep an additive constant, and use the overlap fringe estimate for earlier label rooms.
Source: `07-regular.tex:518–529`; `04-calculus.tex:455–489`. -/
theorem stable_raw_loss_eventually (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (stableCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun K H =>
      ∀ (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val),
        (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        stableLabelPrefix X C A word sign j α → j.val ≤ stableInverseIndex A →
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ∀ (sign' : Bool) (α' : PacketLabel m),
            (stableRequestPlan X C hC A word R').working.RequestedMainLabel sign' α' →
            ∀ word'' ∈ (stableRequestPlan X C hC A word R').working.derivatives,
              z ∈ (E' i).lossDomain sign' α' →
                logPlusNorm (((E' i).raw sign' α').jet word'' z) ≤
                  δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
  classical
  let W := (stableRequestPlan X C hC A word R').working
  let L := {p : Bool × PacketLabel m // p ∈ requestedMainLabels W}
  obtain ⟨Kt₀, hKt₀, hterm₀⟩ := stable_terminal_requestedRawJet_bound X C hC A word R'
  let Kt : ℝ := Real.log (max 1 Kt₀)
  have hKt : 0 ≤ Kt := Real.log_nonneg (le_max_left 1 Kt₀)
  have hterminal : ∀ i (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((T.test i).geometry.room sign j).domain →
      ∀ (sign' : Bool) (α' : PacketLabel m), α'.1 = Fin.last m → W.RequestedMainLabel sign' α' →
      ∀ wd ∈ W.derivatives, z ∈ (E' i).lossDomain sign' α' →
        logPlusNorm (((E' i).raw sign' α').jet wd z) ≤ Kt := by
    intro i sign j z hz sign' α' hlast hα' wd hwd hz_loss
    have hd : z ∈ (E' i).domain sign' α' :=
      PacketEvaluation.mem_domain_of_mem_lossDomain (by simp [hlast]) hz_loss
    obtain ⟨U, r, _, hzU, _, hloc⟩ := ((E' i).raw sign' α').locally_represented z hd
    have hjet : ((E' i).raw sign' α').jet wd z =
        complexIndependentJet wd (((stableJet X C hC A word).raw sign' α').value r)
          ((T.test i).input z) :=
      (hloc z ⟨hzU, hd⟩).2 wd
    have hord : complexOrdinaryPart ((T.test i).input z) ∈ W.ordinary.larger := by
      have heq : complexOrdinaryPart ((T.test i).input z) = (T.test i).ordinary.value z := by
        funext l
        simp [complexOrdinaryPart, PacketTest.input]
      rw [heq]
      exact ((T.test i).room_ordinary_range hz).2
    have hnorm : ‖((E' i).raw sign' α').jet wd z‖ ≤ Kt₀ := by
      rw [hjet]
      exact hterm₀ sign' α' hlast hα' wd hwd r ((T.test i).input z) (hloc z ⟨hzU, hd⟩).1 hord
    unfold logPlusNorm
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _))
      (max_le (le_max_left 1 Kt₀) (hnorm.trans (le_max_right 1 Kt₀)))
  have hlocal : ∀ p : L, ∃ Kr : ℝ, 0 ≤ Kr ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (sign : Bool) (j : Fin m) (z : ℂ) (s : ℝ), 0 ≤ s →
        z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
        z ∈ (E' i).lossDomain p.val.1 p.val.2 →
        (∀ (sign' : Bool) (j' l : Fin m), j' ≤ l →
          z ∈ ((T.test i).geometry.room sign' j').domain →
          |(((T.test i).geometry.determination sign' j').scale l z).re| +
            logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤ s) →
        ∀ wd ∈ W.derivatives,
          logPlusNorm (((E' i).raw p.val.1 p.val.2).jet wd z) ≤ Kr * s + Kr := by
    rintro ⟨⟨sign', jj, β'⟩, hlab⟩
    revert β'
    refine Fin.lastCases ?_ (fun j' => ?_) jj
    · intro β' hlab
      refine ⟨Kt, hKt, ⟨[]⟩, by simp, ?_⟩
      intro i sign j z s hs hz _ hz_loss _ wd hwd
      have h1 := hterminal i sign j z hz sign' ⟨Fin.last m, β'⟩ rfl (mem_requestedMainLabels.mp hlab) wd hwd hz_loss
      nlinarith
    · intro β' hlab
      obtain ⟨Kr, hKr, Hr, hHr, hnonterm⟩ :=
        sourceLoss_nonterminal_logJetBound_stable X C hC A word R' T hrooms E' sign' j' β'
      refine ⟨Kr, hKr, Hr, hHr, ?_⟩
      intro i sign j z s hs _ hready hz_loss hscale wd hwd
      change z ∈ (E' i).lossDomain sign' ⟨j'.castSucc, β'⟩ at hz_loss
      rw [(E' i).lossDomain_castSucc sign' j' β'] at hz_loss
      have hd : z ∈ (E' i).domain sign' ⟨j'.castSucc, β'⟩ := hz_loss.2
      have hz' : z ∈ ((T.test i).geometry.room sign' j').domain := hz_loss.1.1
      exact hnonterm i z s hs hz' hready hd
        (fun l hl => hscale sign' j' l hl hz') wd hwd
  choose Kr hKr Hr hHr hbound using hlocal
  let Kall : ℝ := ∑ p : L, Kr p
  have hKall : 0 ≤ Kall := Finset.sum_nonneg fun p _ => hKr p
  have hKle : ∀ p : L, Kr p ≤ Kall := fun p =>
    Finset.single_le_sum (fun q _ => hKr q) (Finset.mem_univ p)
  let H_raw : RateThreshold m := ⟨(Finset.univ : Finset L).toList.flatMap
    (fun p => (Hr p).comparisons)⟩
  have hH_raw : ∀ e ∈ H_raw.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
    exact hHr p e hp
  let δ' : ℝ := δ / (Kall + 1)
  have hKall1 : 0 < Kall + 1 := by linarith
  have hδ' : 0 < δ' := div_pos hδ hKall1
  have hKδ' : Kall * δ' ≤ δ := by
    dsimp [δ']
    rw [mul_div_assoc', div_le_iff₀ hKall1]
    nlinarith
  obtain ⟨K_scale, H_scale, hH_scale, hscale_loss⟩ :=
    stable_scale_loss_containing_eventually X C hC A word R' T seed E' hE hrooms δ' hδ'
  let H₀ : RateThreshold m := ⟨H_raw.comparisons ++ H_scale.comparisons⟩
  have hH₀ := append_threshold_comparisons T H_raw H_scale hH_raw hH_scale
  let K₀ : ℝ := Kall * max 0 K_scale + Kall
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K H hK hH i sign j α hα hprefix hσ z hz hready sign' α' hα' word'' hword'' hz_loss
  have hready_raw : H_raw.Ready (T.test i).path z.re :=
    fun e he => hready e (hH _ (List.mem_append_left _ he))
  have hready_scale : H_scale.Ready (T.test i).path z.re :=
    fun e he => hready e (hH _ (List.mem_append_right _ he))
  let Z_lead : ℝ := ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖
  have hZ_lead_nn : 0 ≤ Z_lead := norm_nonneg _
  let s : ℝ := δ' * Z_lead + max 0 K_scale
  have hs : 0 ≤ s := add_nonneg (mul_nonneg hδ'.le hZ_lead_nn) (le_max_left 0 K_scale)
  have hsc : ∀ (sign'' : Bool) (j'' l : Fin m), j'' ≤ l →
      z ∈ ((T.test i).geometry.room sign'' j'').domain →
      |(((T.test i).geometry.determination sign'' j'').scale l z).re| +
        logPlusNorm (((T.test i).geometry.determination sign'' j'').scale l z) ≤ s := by
    intro sign'' j'' l hjl hz''
    have h1 := hscale_loss K_scale H_scale le_rfl (fun _ h => h)
      i sign j α hα hprefix hσ z hz hready_scale sign'' j'' l hjl hz''
    dsimp [s, Z_lead]
    linarith [le_max_right 0 K_scale]
  let p : L := ⟨(sign', α'), mem_requestedMainLabels.mpr hα'⟩
  have hreadyp : (Hr p).Ready (T.test i).path z.re := by
    intro e he
    exact hready_raw e (List.mem_flatMap.mpr ⟨p, by simp, he⟩)
  have hraw_p := hbound p i sign j z s hs hz hreadyp hz_loss hsc word'' hword''
  have hraw_all : logPlusNorm (((E' i).raw sign' α').jet word'' z) ≤ Kall * s + Kall :=
    hraw_p.trans (add_le_add (mul_le_mul_of_nonneg_right (hKle p) hs) (hKle p))
  have hcalc : Kall * s + Kall ≤
      δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ + K := by
    dsimp [s, K₀, Z_lead] at hK ⊢
    have hmul : (Kall * δ') * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ ≤
        δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ :=
      mul_le_mul_of_nonneg_right hKδ' hZ_lead_nn
    linarith
  exact hraw_all.trans hcalc

#print axioms stable_raw_loss_eventually

end Hilbert16.OneRateLayers
