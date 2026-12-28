import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.ComplexJetCauchy
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.EnteringBelowSide
import Hilbert16.MixedLayers.Weighted.Growth
import Hilbert16.MixedLayers.Weighted.Pending.AbsentGrowth
import Hilbert16.MixedLayers.Weighted.Pending.CentralGrowth
import Hilbert16.MixedLayers.Weighted.Pending.FinalGrowth
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PlanControls
import Hilbert16.MixedLayers.Weighted.Pending.NumericalColumnStructure.PoleSweeps
import Hilbert16.MixedLayers.Weighted.Pending.WindowCollarSeparated
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnGrowth
import Hilbert16.MixedLayers.Weighted.Pending.WindowColumnSeparated
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
import Hilbert16.OneRateLayers.Pending.EventuallyMap
import Hilbert16.OneRateLayers.Pending.InitialUses
import Hilbert16.OneRateLayers.Pending.RoomGrowthOnWindows
/-!
# Pointwise safe columns at detuned columns of a weighted chart overlay
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Transport `RawSafeColumn` from a weakened evaluation back to the overlay evaluation when
labels, derivative words, the backstep and the entering-collar window constant agree. -/
theorem detuned_rawSafeColumn_unweaken {Tag : Type} {core : PacketCore Tag F n b}
    {Q P : PacketRequest m n k b} {T : PacketTest F n b P}
    {E : PacketEvaluation core T} {H : RateThreshold m} {K₀ u : ℝ}
    (h : Q.Refines P) (hlabels : Q.labels = P.labels) (huses : Q.domainUses = P.domainUses)
    (hwords : Q.derivatives = P.derivatives)
    (hcollar : Q.collarWindowConstant = P.collarWindowConstant)
    (hback : Q.backstep = P.backstep)
    (hS : RawSafeColumn (E.weaken h) H K₀ u) : RawSafeColumn E H K₀ u where
  growth := fun sign j α hα word' hw z hz admitted hzu hr =>
    hS.growth sign j α (by simpa only [PacketRequest.RequestedMainLabel, hlabels, huses] using hα) word' (by rw [hwords]; exact hw) z
      (by rw [T.weaken_room_of_backstep h hback]; exact hz) admitted hzu hr
  entering := fun sign j hj α hα hs word' hw z hcz hdz admitted hr hwin =>
    hS.entering sign j hj α (by simpa only [PacketRequest.RequestedMainLabel, hlabels, huses] using hα) hs word' (by rw [hwords]; exact hw)
      z (by rw [T.weaken_room_of_backstep h hback]; exact hcz)
        (by rw [T.weaken_room_of_backstep h hback]; exact hdz) admitted hr (by rw [hcollar]; exact hwin)

private theorem detuned_complexIndependentJet_zero (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun _ : ComplexSpace (n + k) => (0 : ℂ)) = 0 := by
  induction w with
  | nil => rfl
  | cons s rest ih =>
    funext x
    rw [complexIndependentJet, ih]
    simp

private theorem detuned_logPlusNorm_le {z : ℂ} {M : ℝ} (h : ‖z‖ ≤ M) :
    logPlusNorm z ≤ max 1 (Real.log (max 1 M)) := by
  have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : max 1 ‖z‖ ≤ max 1 M := max_le (le_max_left _ _) (h.trans (le_max_right _ _))
  exact (Real.log_le_log hp h1).trans (le_max_right _ _)

private theorem detuned_bgRawJet_norm_le {P : PacketRequest m n k b} {T : PacketTest F n b P}
    (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T}
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    (hroom : P.ordinary.larger ⊆ X.extension.domain) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M)
    {roomSign labelSign : Bool} {roomBand labelBand : Fin m}
    (α : Space labelBand.val) (l : Fin m)
    {w : List (ComplexDerivativeSlot (n + k))} (hw : w ∈ P.derivatives)
    {z : ℂ} (hz : z ∈ (T.geometry.room roomSign roomBand).domain) :
    ‖(E'.backgroundRaw l labelSign ⟨labelBand.castSucc, α⟩).jet w z‖ ≤ M := by
  have hfull := T.room_ordinary_range hz
  have hp : z ∈ chartPreimage T X.extension.domain := ⟨hfull.1, hroom hfull.2⟩
  rw [hE.backgroundRaw_jet l labelSign ⟨labelBand.castSucc, α⟩ w z hp]
  by_cases hα : α = 0
  · subst hα
    have hval : (flagBackgroundRaw X.extension l
        ⟨labelBand.castSucc, (0 : Space labelBand.val)⟩).value none =
        fun x => X.extension.background (complexOrdinaryPart x) l := by
      funext x
      exact FlagRawJet.flagBackgroundRaw_zero l labelBand.castSucc none x
    rw [hval]
    apply hM l w hw (T.input z)
    have hord : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      funext q; simp [complexOrdinaryPart, PacketTest.input]
    rw [hord]; exact hfull.2
  · have hval : (flagBackgroundRaw X.extension l ⟨labelBand.castSucc, α⟩).value none =
        fun _ => (0 : ℂ) := by
      funext x
      change (if α = 0 then X.extension.background (complexOrdinaryPart x) l else 0) = 0
      simp [hα]
    rw [hval, detuned_complexIndependentJet_zero]
    simpa using hM0

/-- Upgrade `RawSafeColumn` on the overlay family to `SafeColumn` by absorbing the bounded
chart background raw jets into the constant. -/
theorem MixedWeightedChart.overlay_safeColumn_of_raw (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {P : PacketRequest m n k b} {ι : Type}
    {Tf : ControlledPacketTests F b P ι}
    {seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (Tf.test i)}
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (Tf.test i) (seed i) (E' i))
    (hroom : P.ordinary.larger ⊆ X.extension.domain)
    {M : ℝ}
    (hM : ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M)
    (Bf : RawPacketBounds Tf E') {K' : ℝ}
    (cover : ∀ i (z : ℂ), (Tf.test i).InWindow Bf.threshold z.re →
      (Tf.test i).CoverAt (E' i).domain (E' i).backgroundRawDomain z)
    (hK' : Bf.constant + max 1 (Real.log (max 1 (max 0 M))) ≤ K')
    {i : ι} {u : ℝ} (hraw : RawSafeColumn (E' i) Bf.threshold Bf.constant u) :
    SafeColumn (E' i) Bf.threshold K' u := by
  let M₀ : ℝ := max 0 M
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hM' : ∀ l, ∀ w ∈ P.derivatives, ∀ x : ComplexSpace (n + k),
      complexOrdinaryPart x ∈ P.ordinary.larger →
        ‖complexIndependentJet w (fun y => X.extension.background (complexOrdinaryPart y) l) x‖ ≤ M₀ :=
    fun l w hw x hx => (hM l w hw x hx).trans (le_max_right 0 M)
  let L : ℝ := max 1 (Real.log (max 1 M₀))
  have hL₀ : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hKL : Bf.constant + L ≤ K' := hK'
  have hBK : Bf.constant ≤ K' := by linarith
  have hLK : L ≤ K' := by linarith [Bf.constant_positive]
  refine {
    growth := fun sign j α w hw z hz hzu hr use => by
      have hZ := Bf.scale_large i sign j z hz hr.2
      exact (hraw.growth sign j α use.requestedMainLabel
        w hw z hz ((cover i z hr).1 _ _ use) hzu hr.2).trans
        (mul_le_mul_of_nonneg_right hBK (zero_le_one.trans hZ))
    entering := fun sign j hj α hent w hw z hcol hdom hr use hwin => by
      have hZ := Bf.scale_large_entering i sign j hj z hcol hdom hr.2
      exact (hraw.entering sign j hj α use.requestedMainLabel
        hent w hw z hcol hdom ((cover i z hr).1 _ _ use) hr.2 hwin).trans
        (mul_le_mul_of_nonneg_right hBK (zero_le_one.trans hZ))
    background_growth := fun sign j α l _ w hw z hz _ hr _ => by
      have hZ := Bf.scale_large i sign j z hz hr.2
      have hb := detuned_logPlusNorm_le (detuned_bgRawJet_norm_le X array (hE i) hroom hM₀ hM'
        (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw
        (BandRoom.belowSide_subset_domain _ hz))
      calc logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z)
          ≤ L := hb
        _ ≤ L * (((Tf.test i).geometry.determination sign j).scale j z).re :=
            le_mul_of_one_le_right hL₀ hZ
        _ ≤ K' * (((Tf.test i).geometry.determination sign j).scale j z).re :=
            mul_le_mul_of_nonneg_right hLK (zero_le_one.trans hZ)
    background_entering := fun sign j hj α l _ _ w hw z hcol hdom hr _ _ => by
      have hZ := Bf.scale_large_entering i sign j hj z hcol hdom hr.2
      have hb := detuned_logPlusNorm_le (detuned_bgRawJet_norm_le X array (hE i) hroom hM₀ hM'
        (roomSign := sign) (labelSign := sign) (roomBand := j) (labelBand := j) α l hw hdom)
      calc logPlusNorm (((E' i).backgroundRaw l sign ⟨j.castSucc, α⟩).jet w z)
          ≤ L := hb
        _ ≤ L * (((Tf.test i).geometry.determination sign j).scale j z).re :=
            le_mul_of_one_le_right hL₀ hZ
        _ ≤ K' * (((Tf.test i).geometry.determination sign j).scale j z).re :=
            mul_le_mul_of_nonneg_right hLK (zero_le_one.trans hZ) }

/-- On the replanned family `Tq`, beyond a `δ`-dependent family threshold and constant, every
ready column after `commonStart` that is `δ`-safe for `S` satisfies `RawSafeColumn`. -/
theorem MixedWeightedChart.eventually_detuned_rawSafeColumn (X : MixedWeightedChart word A)
    (array : PairedArray m n b) {R O : PacketRequest m n k b}
    (hO : (X.plan array R).working.Refines O) {ι : Type}
    (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms X.extension (T.test i))
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos)
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i) (seed i) (E' i))
    (Sw : FamilyPoleSweeps (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl)
      (WeightedSweepIndex X array R))
    (hSdet : ∀ (Cw δ : ℝ) (i : ι) (u : ℝ),
      ((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).geometry.commonStart < u →
      Sw.SafeAt Cw δ i u →
      ∀ sign (j : Fin m) (α : Space j.val),
        (X.plan array R).working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        X.LabelWeighted array sign j α → j ≤ X.binNode → ∀ (hν : 0 ≤ X.charge α)
          (l : Fin (X.poleLattices _ hν j.val).count) (q : ℤ),
          2 * δ ≤ |(X.poleLattices _ hν j.val).multiple l *
              ((X.poleRatio _ hν).value
                ((X.basePres _ hν).pointAt j.val
                  (((T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).test i).input (u : ℂ)))).re -
            ((X.poleLattices _ hν j.val).offset l +
              (X.poleLattices _ hν j.val).period l * q)|)
    (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    let R₀ := weightedColumnRequest R O
    let hQP := X.plan_columnControls_refines array hO
    let htaylor : (X.plan array R₀).working.taylorOrder =
        ((X.plan array R).working.frameOverlay O).taylorOrder := by
      rw [X.plan_columnControls_working]; rfl
    let Tq := (T.weaken (PacketRequest.frameOverlay_refines_right hO) rfl).weaken hQP htaylor
    EventuallyInThreshold Tq fun K₀ H =>
      ∀ i u, (Tq.test i).geometry.commonStart < u → H.Ready (Tq.test i).path u →
        Sw.SafeAt ((X.plan array R).working.frameOverlay O).collarWindowConstant δ i u →
        RawSafeColumn ((E' i).weaken hQP) H K₀ u := by
  intro R₀ hQP htaylor Tq
  let P := (X.plan array R).working.frameOverlay O
  let seedQ := fun i => (seed i).weaken hQP
  let EQ := fun i => (E' i).weaken hQP
  have hEQ : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (Tq.test i) (seedQ i) (EQ i) :=
    fun i => ⟨(hE i).lift, (hE i).domain, (hE i).raw_jet, (hE i).background_jet,
      (hE i).backgroundRaw_domain, (hE i).backgroundRaw_jet, (hE i).cutoff_domain,
      (hE i).cutoff_jet, (hE i).cutoff_overlap⟩
  have hδ1 : δ ≤ 1 := by linarith
  have hroomsQ : ∀ i, ChartTestRooms X.extension (Tq.test i) := by
    intro i
    have hback : (X.plan array R₀).working.backstep = O.backstep := by
      rw [X.plan_columnControls_working]
    have rooms (sign : Bool) (j : Fin m) :
        (Tq.test i).geometry.room sign j = (T.test i).geometry.room sign j :=
      (T.test i).weaken_room_of_backstep
        (hQP.trans (PacketRequest.frameOverlay_refines_right hO)) hback sign j
    unfold ChartTestRooms
    simp only [rooms]
    exact hrooms i
  have hCol := X.weightedColumnSeparated array R₀ Tq seedQ EQ hEQ hroomsQ δ hδ hδ1
  have hCollar := X.weightedCollarSeparated array R₀ Tq seedQ EQ hEQ hroomsQ δ hδ hδ1
  have hGrowth := X.weightedColumnGrowth array R₀ Tq seedQ EQ hEQ hroomsQ δ hδ hδ1
  have hCentral := eventualWindowGrowth_of_roomGrowthOn Tq EQ (X.LabelCentral array)
    (X.centralRoomGrowth array R₀ Tq seedQ EQ hEQ)
  have hFinal := eventualWindowGrowth_of_roomGrowthOn Tq EQ (X.LabelFinal array)
    (X.finalRoomGrowth array R₀ Tq seedQ EQ hEQ)
  have hAbsent := eventualWindowGrowth_of_roomGrowthOn Tq EQ (X.LabelAbsent array)
    (X.absentRoomGrowth array R₀ Tq seedQ EQ hEQ)
  have hAll := eventuallyInThreshold_and Tq
    (eventuallyInThreshold_and Tq (eventuallyInThreshold_and Tq hCol hCollar) hGrowth)
    (eventuallyInThreshold_and Tq hCentral (eventuallyInThreshold_and Tq hFinal hAbsent))
  have requested {s : Bool} {x : PacketLabel m} (asked : (X.plan array R₀).working.RequestedMainLabel s x) :
      (X.plan array R).working.RequestedMainLabel s x := by
    rw [X.plan_columnControls_working] at asked
    exact asked
  have hcollarP : (X.plan array R₀).working.collarWindowConstant = P.collarWindowConstant := by
    rw [X.plan_columnControls_working]; rfl
  refine eventuallyInThreshold_mono hAll ?_
  rintro K₀ H ⟨⟨⟨hcolAt, hcollarAt⟩, hgrowthAt⟩, ⟨⟨_, hcenAt⟩, ⟨_, hfinAt⟩, ⟨_, habsAt⟩⟩⟩
  intro i u hu huReady hSafe
  have hstart : (Tq.test i).path.start < u := lt_of_le_of_lt (Tq.test i).geometry.path_start hu
  have hcen := hcenAt i u hstart huReady
  have hfin := hfinAt i u hstart huReady
  have habs := habsAt i u hstart huReady
  have hdet := hSdet P.collarWindowConstant δ i u hu hSafe
  refine {
    growth := fun sign j α hl word' hw z hz admitted hzu hreadyz => ?_
    entering := fun sign j hj α hl hactive word' hw z hzprev hz admitted hreadyz hwin => ?_ }
  · rcases X.label_cover array sign j α with hc | hwgt | hf | ha
    · exact hcen.growth sign j α hl hc word' hw z hz admitted hzu hreadyz
    · have hlR := requested hl
      have hsep : j ≤ X.binNode → ∀ hν : 0 ≤ X.charge α,
          (X.poleLattices _ hν j.val).Separated
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val ((Tq.test i).input z))) δ :=
        fun hjb hν => hcolAt i sign j α hl hwgt hjb hν u (hdet sign j α hlR hwgt hjb hν)
          z (BandRoom.belowSide_subset_domain _ hz) admitted hzu hreadyz
      exact hgrowthAt i sign j α hl hwgt word' hw z hz admitted hreadyz hsep
    · exact hfin.growth sign j α hl hf word' hw z hz admitted hzu hreadyz
    · exact habs.growth sign j α hl ha word' hw z hz admitted hzu hreadyz
  · rcases X.label_cover array sign j α with hc | hwgt | hf | ha
    · exact hcen.entering sign j hj α hl hc hactive word' hw z hzprev hz admitted hreadyz hwin
    · have hlR := requested hl
      have hwin' : |(Tq.test i).path.referenceLog ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ z.re -
          (Tq.test i).path.referenceLog ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ u| ≤
            (X.plan array R₀).working.collarWindowConstant *
              Real.log (2 + (Tq.test i).path.enteringExceptional j) := hwin
      have hsep : j ≤ X.binNode → ∀ hν : 0 ≤ X.charge α,
          (X.poleLattices _ hν j.val).Separated
            ((X.poleRatio _ hν).value ((X.basePres _ hν).pointAt j.val ((Tq.test i).input z))) δ :=
        fun hjb hν => hcollarAt i sign j α hl hwgt hjb hν u hu huReady
          (hdet sign j α hlR hwgt hjb hν) hactive z hz admitted hreadyz hwin'
      exact hgrowthAt i sign j α hl hwgt word' hw z
        (enteringCollar_mem_belowSide (Tq.test i).geometry sign j hj hzprev hz) admitted hreadyz hsep
    · exact hfin.entering sign j hj α hl hf hactive word' hw z hzprev hz admitted hreadyz hwin
    · exact habs.entering sign j hj α hl ha hactive word' hw z hzprev hz admitted hreadyz hwin

end Hilbert16.MixedLayers
