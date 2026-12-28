import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.NumericalColumn.CommonColumns
import Hilbert16.Blueprint.NumericalColumn.CrossLossEvent
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Numerical column certificates on a common request restriction

The ambient family fixes the Taylor order on both overlays. The original
sources, costs, precision and numerical loss coefficients are retained.
Source: 03-separation.tex:149–204; 04-calculus.tex:110–127,291–312,407–429. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.RequestBoundsRestriction

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

variable {C : RealFlagCoordinates F n b} {E : OneRateLayers.FlagChartExtension C}
  {R O : PacketRequest m n k b} {T : PacketTest F n b O}

theorem background_weaken {hE : FlagChartRegular E}
    {core : PacketCore (OneRateLayers.FlagLift F) F n b} {Ev : PacketEvaluation core T}
    (h : R.Refines O) (hbg : ChartFrameBackgroundEvaluation E hE Ev) :
    ChartFrameBackgroundEvaluation E hE (Ev.weaken h) :=
  ⟨fun sign j _ hz => hbg.1 sign j (T.weaken_domain_subset h hz), hbg.2⟩

theorem chartRooms_weaken (h : R.Refines O) (ht : OneRateLayers.ChartTestRooms E T) :
    OneRateLayers.ChartTestRooms E (T.weaken h) := by
  have hs : ∀ sign j u, ((T.weaken h).geometry.room sign j).start < u →
      (T.geometry.room sign j).start < u := by
    intro sign j u hu
    rw [T.geometry.common_start sign j]
    exact lt_of_le_of_lt (T.commonStart_le_weakenCut h) hu
  exact ⟨fun sign j z hz l => ht.1 sign j z (T.weaken_domain_subset h hz) l,
    fun sign j u hu => ht.2.1 sign j u (hs sign j u hu), ht.2.2.1,
    fun sign j hj u hu => ht.2.2.2 sign j hj u (hs sign j u hu)⟩

/-- Coverage descends to the original presentation when the finite raw
demands and the backward interval agree. In particular the owner of a
child use is still the earlier band.
Source: 03-separation.tex:91–147,1380–1392 and 04-calculus.tex:46–77,95–109. -/
theorem chartRawCovered_unweaken {P : PacketAtlas (OneRateLayers.FlagLift F) F n b}
    {H : RateThreshold m} (T : PacketTest F n b O) (h : R.Refines O)
    (hb : R.backstep = O.backstep) (hl : R.labels = O.labels)
    (hu : R.domainUses = O.domainUses) (hc : ChartRawCovered P (T.weaken h) H) :
    ChartRawCovered P T H := by
  intro sign α z time demand
  have hd : T.MainDemandAt R sign α z := by
    unfold PacketTest.MainDemandAt at demand ⊢
    rw [hl, hu]
    exact demand
  refine hc sign α z ⟨?_, time.2⟩ (PacketTest.mainDemandAt_mono ?_ hd)
  · change T.workingAnchor - R.backstep ≤ z.re
    rw [hb]
    exact time.1
  · intro side j r
    cases r <;> simp only [PacketTest.ownerRegion, T.weaken_room_of_backstep h hb] <;>
      exact Set.Subset.rfl

private theorem restrict_enteringCosts {Tag : Type} {core : PacketCore Tag F n b}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder)
    {Ev : ∀ i, PacketEvaluation core ((A.weaken hQO htQ).test i)}
    (D : DifferentiatedPacketBounds (A.weaken hQO htQ) Ev)
    (henter : NumericalChartFrameEnteringCosts (A.weaken hQO htQ) D) :
    NumericalChartFrameEnteringCosts (A.weaken hSO htS)
      (restrictBounds A hSO hSQ hcw hsil hback htS D) := by
  intro epsilon heps
  obtain ⟨K₀, H₀, hH₀, htail⟩ := henter epsilon heps
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  obtain ⟨hK0, hbounds⟩ := htail K H hK hH
  refine ⟨hK0, fun hbase => ?_⟩
  obtain ⟨hcut, hjoin⟩ := hbounds hbase
  constructor
  · intro s hnone z hz hready sign j hbs hfr
    rw [family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback s.member] at hbs hfr
    exact hcut (restrictIndex A hSO hSQ hcw hsil hback htS D s)
      hnone z (restrictIndex_active A hSO hSQ hcw hsil hback htS D s hz)
      hready sign j hbs hfr
  · intro s j₀ hsome z hz hready sign j hlt hbs hfr
    rw [family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback s.member] at hbs hfr
    exact hjoin (restrictIndex A hSO hSQ hcw hsil hback htS D s)
      j₀ hsome z (restrictIndex_active A hSO hSQ hcw hsil hback htS D s hz)
      hready sign j hlt hbs hfr

private theorem restrict_scaleDomination {Tag : Type} {core : PacketCore Tag F n b}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder)
    {Ev : ∀ i, PacketEvaluation core ((A.weaken hQO htQ).test i)}
    (D : DifferentiatedPacketBounds (A.weaken hQO htQ) Ev)
    (hscale : NumericalChartFrameScaleDomination (A.weaken hQO htQ) D) :
    NumericalChartFrameScaleDomination (A.weaken hSO htS)
      (restrictBounds A hSO hSQ hcw hsil hback htS D) := by
  obtain ⟨kappa, c0, hkappa, hc0, hcut, hjoin⟩ := hscale
  refine ⟨kappa, c0, hkappa, hc0, ?_, ?_⟩
  · intro i sign j z V hz hready hsc hent
    have hroom := family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i
    rw [hroom] at hz hsc hent
    obtain ⟨hraw, hbgraw, hbg, hnorm⟩ := hcut i sign j z V hz hready hsc hent
    refine ⟨fun sign' α hlbl word hword hzloss =>
        hraw sign' α (mainLossDemandAt_refines hSQ
          ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le) hlbl)
          word (refines_derivatives hSQ hword)
          ((congrArg (fun D => z ∈ D) (lossDomain_weaken_of_backstep
            (Ev i) hSQ hback sign' α)).mp hzloss),
      fun sign' j' α l hreq word hword hzdom =>
        hbgraw sign' j' α l (requestedBackgroundLabel_refines hSQ hreq)
          word (refines_derivatives hSQ hword)
          (backgroundDemandAt_refines hSQ ((A.test i).ownerRegion_weaken_mono hSO hQO hback.le)
            hzdom),
      fun l word hword =>
        hbg l word (refines_derivatives hSQ hword),
      fun r hr hband word hword =>
        hnorm r (refines_normalizations hSQ hr) hband
          word (refines_derivatives hSQ hword)⟩
  · intro i j₀ z V hready hsc hent
    have hroom := family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i
    rw [hroom] at hsc hent
    exact joinFactorsBoundedAt_refines A hSO hSQ htS hback (hjoin i j₀ z V hready hsc hent)

private theorem family_start_eq_of_backstep {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) (hQO : Q.Refines O) (hSO : S.Refines O)
    (hSQ : S.Refines Q) (htQ : Q.taylorOrder = O.taylorOrder)
    (htS : S.taylorOrder = O.taylorOrder) (hback : S.backstep = Q.backstep) (i : ι) :
    ((A.weaken hSO htS).test i).geometry.commonStart =
      ((A.weaken hQO htQ).test i).geometry.commonStart :=
  ((A.test i).weaken hQO).weaken_commonStart_of_backstep hSQ hback

private def restrict_sweeps {O Q S : PacketRequest m n k b} {ι σ : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O)
    (hSQ : S.Refines Q) (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    (Sw : FamilyPoleSweeps (A.weaken hQO htQ) σ) :
    FamilyPoleSweeps (A.weaken hSO htS) σ where
  value := Sw.value
  owner := Sw.owner
  offset := Sw.offset
  period := Sw.period
  period_positive := Sw.period_positive
  constant := Sw.constant
  constant_nonnegative := Sw.constant_nonnegative
  far := by
    intro X V
    obtain ⟨H, Hc, Ht, Hfar⟩ := Sw.far X V
    refine ⟨H, Hc, Ht, ?_⟩
    intro i a L ha
    rw [family_start_eq_of_backstep A hQO hSO hSQ htQ htS hback i] at ha
    exact Hfar i a L ha
  shift := Sw.shift
  complex_shift := by
    intro i c sign z hz
    rw [family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i] at hz
    exact Sw.complex_shift i c sign z hz

theorem restrict_certificate {Tag : Type} {core : PacketCore Tag F n b}
    {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder)
    {Ev : ∀ i, PacketEvaluation core ((A.weaken hQO htQ).test i)}
    {GoodQ : ∀ i, PacketEvaluation core ((A.weaken hQO htQ).test i) → Prop}
    {GoodS : ∀ i, PacketEvaluation core ((A.weaken hSO htS).test i) → Prop}
    (hcert : NumericalChartFrameColumnCertificate (A.weaken hQO htQ) Ev GoodQ)
    (hGood : ∀ i E', GoodQ i E' → GoodS i (E'.weaken hSQ)) :
    NumericalChartFrameColumnCertificate (A.weaken hSO htS) (fun i => (Ev i).weaken hSQ) GoodS := by
  rcases hcert with ⟨Ev', hlift, hgood, D, ⟨henter, hscale⟩, hcut, hsafe⟩ | ⟨σ, hfin, Sw, hSw⟩
  · refine Or.inl ⟨fun i => (Ev' i).weaken hSQ, hlift, fun i => hGood i (Ev' i) (hgood i),
      restrictBounds A hSO hSQ hcw hsil hback htS D,
      ⟨restrict_enteringCosts A hSO hSQ hcw hsil hback htS D henter,
        restrict_scaleDomination A hSO hSQ hcw hsil hback htS D hscale⟩,
      fun src => hcut (restrictIndex A hSO hSQ hcw hsil hback htS D src),
      fun i u hu hr => safeColumn_refines hSQ hcw hback (hsafe i u hu hr)⟩
  · refine Or.inr ⟨σ, hfin, restrict_sweeps A hSO hSQ hback htS Sw, fun δ hδ0 hδ1 => ?_⟩
    obtain ⟨Ev', hlift, hgood, D, ⟨henter, hscale⟩, hcut, hsafe⟩ := hSw δ hδ0 hδ1
    refine ⟨fun i => (Ev' i).weaken hSQ, hlift, fun i => hGood i (Ev' i) (hgood i),
      restrictBounds A hSO hSQ hcw hsil hback htS D,
      ⟨restrict_enteringCosts A hSO hSQ hcw hsil hback htS D henter,
        restrict_scaleDomination A hSO hSQ hcw hsil hback htS D hscale⟩,
      fun src => hcut (restrictIndex A hSO hSQ hcw hsil hback htS D src),
      ?_⟩
    intro i u hu hr hsafeAt
    have hs := family_start_eq_of_backstep A hQO hSO hSQ htQ htS hback i
    rw [hs] at hu
    refine safeColumn_refines hSQ hcw hback (hsafe i u hu hr ?_)
    unfold FamilyPoleSweeps.SafeAt at hsafeAt
    rw [hs, hcw, family_room_eq_of_backstep A hQO hSO hSQ htQ htS hback i] at hsafeAt
    exact hsafeAt

end Hilbert16.Blueprint.RequestBoundsRestriction
