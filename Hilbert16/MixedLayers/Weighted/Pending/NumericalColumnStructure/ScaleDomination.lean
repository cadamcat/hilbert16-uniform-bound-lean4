import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.NumericalEnteringCostsOfCutoff
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.NormAndBgBounds
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.WholeRoomRawBounds
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.InitialUses
/-!
# Numerical chart-frame cross control on weighted chart overlays

Source: `08-mixed.tex:579–613,1138–1225,1285–1303`; `03-separation.tex:149–204`;
`04-calculus.tex:291–312,407–429`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private lemma scaleDom_budget_nonneg {a : ℝ} {w : ℂ} {V : ℝ}
    (h : |a| + logPlusNorm w ≤ V) : 0 ≤ V :=
  (add_nonneg (abs_nonneg a) (Real.log_nonneg (le_max_left 1 ‖w‖))).trans h

private lemma scaleDom_affine_le {kappa K V : ℝ} (hK : K ≤ kappa) (hV : 0 ≤ V) :
    K * V + K ≤ kappa * V + kappa :=
  add_le_add (mul_le_mul_of_nonneg_right hK hV) hK

private lemma scaleDom_const_le {kappa K V : ℝ} (hk : 0 ≤ kappa) (hK : K ≤ kappa) (hV : 0 ≤ V) :
    K ≤ kappa * V + kappa := by nlinarith

/-- Assemble `NumericalChartFrameCrossControl` on a weighted chart frame overlay from cutoff-only
sources, whole-room nonterminal raw bounds (retaining guarded `enteringExceptional` on non-fringe
`belowSide` points), terminal raw bounds, background bounds and normalization bounds.
Source: `08-mixed.tex:579–613,1138–1225,1285–1303`; `03-separation.tex:149–204`;
`04-calculus.tex:291–312,407–429`. -/
theorem MixedWeightedChart.overlay_crossControl (X : MixedWeightedChart word A)
    (array : PairedArray m n b) (harray : array = X.array)
    {R O : PacketRequest m n k b} (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (hdom : ∀ i sign α z, z ∈ (E' i).domain sign α →
      ∃ (sign' : Bool) (j : Fin m), j.val ≤ α.1.val ∧
        z ∈ ((T.test i).geometry.room sign' j).domain)
    (Kr : ℝ) (H_dom : RateThreshold m) (hKr : 0 ≤ Kr)
    (hraw : ∀ sign (j : Fin m) (α : Space j.val),
      ((X.plan array R).working.frameOverlay O).RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ i z (V : ℝ), 0 ≤ V →
        z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
          sign j).domain →
        z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ →
        H_dom.Ready ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path z.re →
        (∀ l, j ≤ l →
          |((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.determination
              sign j).scale l z).re| +
            logPlusNorm ((((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.determination
              sign j).scale l z) ≤ V) →
        (z ∈ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
            sign j).belowSide →
          z ∉ (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.room
            sign j).fringe →
          ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).path.enteringExceptional
            j ≤ V) →
        ∀ w ∈ ((X.plan array R).working.frameOverlay O).derivatives,
          logPlusNorm (((E' i).raw sign ⟨j.castSucc, α⟩).jet w z) ≤ Kr * V + Kr)
    (Db : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) E')
    (hDH : ∀ e ∈ H_dom.comparisons, e ∈ Db.threshold.comparisons)
    (hcut : ∀ src : PacketSourceIndex Db.toUniformPacketBounds,
      src.term.mechanism.joinIndex = none) :
    NumericalChartFrameCrossControl
      (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl) Db := by
  let P := (X.plan array R).working.frameOverlay O
  let Tf := T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl
  refine ⟨numericalChartFrameEnteringCosts_of_cutoff Tf Db hcut, ?_⟩
  obtain ⟨Kbg, hKbg, hbg⟩ := X.overlay_background_logBound array hO
  obtain ⟨Kn, hKn, hnorm⟩ := X.overlay_normalization_logBound array hO
  obtain ⟨Kt, hKt, hterm⟩ := X.overlay_terminal_logBound array harray hO
  let kappa : ℝ := 1 + Kr + Kbg + Kn + Kt
  have hk1 : 1 ≤ kappa := by dsimp [kappa]; linarith
  have hk0 : 0 ≤ kappa := zero_le_one.trans hk1
  have hKrK : Kr ≤ kappa := by dsimp [kappa]; linarith
  have hKbgK : Kbg ≤ kappa := by dsimp [kappa]; linarith
  have hKnK : Kn ≤ kappa := by dsimp [kappa]; linarith
  have hKtK : Kt ≤ kappa := by dsimp [kappa]; linarith
  refine ⟨kappa, kappa, hk0, hk0, ?_, ?_⟩
  · intro i sign j z V hz hready hscale henter
    have hV : 0 ≤ V := scaleDom_budget_nonneg (hscale sign j j le_rfl hz)
    have hreadyDom : H_dom.Ready (Tf.test i).path z.re := fun e he => hready e (hDH e he)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign' α use w hw hloss
      have hα := use.requestedMainLabel
      by_cases hlt : α.1.val < m
      · rcases α with ⟨k₀, β₀⟩
        let j' : Fin m := ⟨k₀.val, hlt⟩
        let β : Space j'.val := β₀
        have hαeq : (⟨k₀, β₀⟩ : PacketLabel m) = ⟨j'.castSucc, β⟩ :=
          Sigma.ext (Fin.ext rfl) HEq.rfl
        rw [hαeq] at hα hloss ⊢
        rw [PacketEvaluation.lossDomain_castSucc] at hloss
        exact (hraw sign' j' β hα i z V hV hloss.1.1 hloss.2 hreadyDom
          (fun l hl => hscale sign' j' l hl hloss.1.1) (henter sign' j') w hw).trans
          (scaleDom_affine_le hKrK hV)
      · have hlast : α.1 = Fin.last m := Fin.ext (by rw [Fin.val_last]; have := α.1.isLt; omega)
        have hd : z ∈ (E' i).domain sign' α :=
          PacketEvaluation.mem_domain_of_mem_lossDomain hlt hloss
        exact (hterm T E' hdom i sign' α hlast hα w hw z hd).trans
          (scaleDom_const_le hk0 hKtK hV)
    · intro sign' j' α l _ w hw _ _
      exact ((hbg T seed E' hE i sign j z hz).2 l sign' j' α w hw).trans
        (scaleDom_const_le hk0 hKbgK hV)
    · intro l w hw
      exact ((hbg T seed E' hE i sign j z hz).1 l w hw).trans (scaleDom_const_le hk0 hKbgK hV)
    · intro r hr hband w hw
      have hzr : z ∈ ((Tf.test i).geometry.room sign r.band).domain := hband.symm ▸ hz
      exact (hnorm T E' Db.fixedSourceLossData.normalization i sign r hr z V hV hzr
        (fun l hl => hscale sign r.band l hl hzr) w hw).trans (scaleDom_affine_le hKnK hV)
  · intro i j₀ z V hready hscale henter
    have hreadyDom : H_dom.Ready (Tf.test i).path z.re := fun e he => hready e (hDH e he)
    have hVr : ∀ sign (l : Fin m), j₀ < l → z ∈ ((Tf.test i).geometry.room sign l).domain → 0 ≤ V :=
      fun sign l hjl hz => scaleDom_budget_nonneg (hscale sign l l hjl le_rfl hz)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign l α hjl use w hw hz admitted
      have hα := use.requestedMainLabel
      have hV := hVr sign l hjl hz
      exact (hraw sign l α hα i z V hV hz admitted hreadyDom
        (fun l' hl' => hscale sign l l' hjl hl' hz) (henter sign l hjl) w hw).trans
        (scaleDom_affine_le hKrK hV)
    · intro sign l α l' hjl _ w hw hz _ _
      exact ((hbg T seed E' hE i sign l z hz).2 l' sign l α w hw).trans
        (scaleDom_const_le hk0 hKbgK (hVr sign l hjl hz))
    · intro sign l l' hjl w hw hz
      exact ((hbg T seed E' hE i sign l z hz).1 l' w hw).trans
        (scaleDom_const_le hk0 hKbgK (hVr sign l hjl hz))
    · intro sign l l' hjl hll hz
      have hV := hVr sign l hjl hz
      exact (hscale sign l l' hjl hll hz).trans (by nlinarith)

#print axioms MixedWeightedChart.overlay_crossControl

end Hilbert16.MixedLayers
