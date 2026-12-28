import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.FramePolynomial.Pending.OverlayMonoLeft
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-!
# Restricting frame members with exact source data

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial.FrameRestriction

open Hilbert16.Blueprint
open RequestBoundsRestriction

/-- A safe column of a larger request is safe for a smaller one with the same window constant
and backstep. -/
theorem safeColumn_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {S Q : PacketRequest m n k b} (h : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hback : S.backstep = Q.backstep) {T : PacketTest F n b Q}
    {E : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ} (c : SafeColumn E H K u) :
    SafeColumn (E.weaken h) H K u :=
  RequestBoundsRestriction.safeColumn_refines h hcw hback c

/-- Restriction of the uniform bounds of a family to a smaller request `S` of `Q`, on the same
family: constants, thresholds, jets, sources and transitions are those of `Q`, with the members
that the smaller request requests. Safe columns use the same interval length and window constant. -/
def restrictUniform {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    UniformPacketBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ) :=
  RequestBoundsRestriction.restrictUniform A hSO hSQ hcw hsil hback htS B

/-- The source index of the restricted bounds, read back as an index of the original bounds. -/
def restrictIndex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (s : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    PacketSourceIndex B.toUniformPacketBounds :=
  RequestBoundsRestriction.restrictIndex A hSO hSQ hcw hsil hback htS B s

/-- Restriction of differentiated bounds of a family to a smaller request `S` of `Q`, on the same
family, with the evaluations weakened: every member's bounds are restricted field by field, with the
same constants, threshold, fixed numerical source data, join reserve and cross-clause data. -/
def restrictBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) :
    DifferentiatedPacketBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ) :=
  RequestBoundsRestriction.restrictBounds A hSO hSQ hcw hsil hback htS B

/-- The factor losses of a restricted family at one point, for the restricted labels, words and
normalizations, which are among those of `Q`. -/
theorem lossFactorsAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) (eta : ℝ) (c : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ)
    (h : LossFactorsAt B eta c i sign j z U) :
    LossFactorsAt (restrictBounds A hSO hSQ hcw hsil hback htS B) eta c i sign j z U :=
  FrameEstimateRestriction.lossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c i sign j z U h

/-- The join losses of a restricted family at one point, as in `lossFactorsAt_refines`. -/
theorem joinLossFactorsAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E) (eta : ℝ) (c w : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : JoinLossFactorsAt B eta c w i sign j z) :
    JoinLossFactorsAt (restrictBounds A hSO hSQ hcw hsil hback htS B) eta c w i sign j z :=
  FrameEstimateRestriction.joinLossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c w i sign j z h

/-- Request-level growth transfers from a family to its restriction, at the same constant. -/
theorem packetLabelGrowth_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hback : S.backstep = Q.backstep)
    {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
    {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)} {L : PacketRequest m n k b}
    {K : ℝ} (h : PacketLabelGrowth (A.weaken hQO htQ) E L K) :
    PacketLabelGrowth (A.weaken hSO htS) (fun i => (E i).weaken hSQ) L K :=
  FrameEstimateRestriction.packetLabelGrowth_refines A hSO hSQ hback htS h

/-- The cross clause of the restricted packets: the factor losses of the restricted packet at the
restricted sources of the restricted source packet, transferred from the original bounds. -/
theorem crossLossAt_refines {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O} (hSO : S.Refines O) (hSQ : S.Refines Q)
    (hcw : S.collarWindowConstant = Q.collarWindowConstant)
    (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep) {htQ : Q.taylorOrder = O.taylorOrder}
    (htS : S.taylorOrder = O.taylorOrder) {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
    {E' : ∀ i, PacketEvaluation C' ((A.weaken hQO htQ).test i)}
    (Bf : DifferentiatedPacketBounds (A.weaken hQO htQ) E)
    (Bs : DifferentiatedPacketBounds (A.weaken hQO htQ) E')
    (s : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS Bs))
    (H : RateThreshold m) (eta : ℝ) (c w : ℝ)
    (h : CrossLossAt Bf (restrictIndex A hSO hSQ hcw hsil hback htS Bs s) H eta c w) :
    CrossLossAt (restrictBounds A hSO hSQ hcw hsil hback htS Bf) s H eta c w :=
  FrameEstimateRestriction.crossLossAt_refines A hSO hSQ hcw hsil hback htS Bf Bs s H eta c w h


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {O Q S : PacketRequest m n k b} {ι : Type}
  (A : ControlledPacketTests F b O ι) {hQO : Q.Refines O}
  (hSO : S.Refines O) (hSQ : S.Refines Q)
  (hcw : S.collarWindowConstant = Q.collarWindowConstant)
  (hsil : S.safeIntervalLength = Q.safeIntervalLength)
    (hback : S.backstep = Q.backstep)
  {htQ : Q.taylorOrder = O.taylorOrder} (htS : S.taylorOrder = O.taylorOrder)
  {E : ∀ i, PacketEvaluation C ((A.weaken hQO htQ).test i)}
  (B : DifferentiatedPacketBounds (A.weaken hQO htQ) E)

/-- Restriction leaves the numerical bounds and join parameters unchanged. -/
theorem restrictBounds_data :
    (restrictBounds A hSO hSQ hcw hsil hback htS B).threshold = B.threshold ∧
    (restrictBounds A hSO hSQ hcw hsil hback htS B).constant = B.constant ∧
    (restrictBounds A hSO hSQ hcw hsil hback htS B).joinWeight = B.joinWeight ∧
    (restrictBounds A hSO hSQ hcw hsil hback htS B).joinReserve = B.joinReserve :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A restricted source is the original source with the same numerical data; its paid points
are paid points of the original source. -/
theorem restrictIndex_data
    (src : PacketSourceIndex (restrictUniform A hSO hSQ hcw hsil hback htS B)) :
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).member = src.member ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).sign = src.sign ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).band = src.band ∧
    src.active ⊆
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).active ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.value = src.term.value ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.cost = src.term.cost ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.costLower = src.term.costLower ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.precision = src.term.precision ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.prefactor = src.term.prefactor ∧
    (restrictIndex A hSO hSQ hcw hsil hback htS B src).term.mechanism.joinIndex =
      src.term.mechanism.joinIndex :=
  ⟨rfl, rfl, rfl, RequestBoundsRestriction.restrictIndex_active A hSO hSQ hcw hsil hback htS B src,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Restriction copies the normalization jets of every retained demand. -/
theorem restrictBounds_normalization (i : ι) (sign : Bool)
    (r : NormalizationRequest m) (hr : r ∈ S.normalizations) :
    ((restrictBounds A hSO hSQ hcw hsil hback htS B).normalization i sign r hr).jet =
      (B.normalization i sign r (refines_normalizations hSQ hr)).jet := rfl

end Hilbert16.FramePolynomial.FrameRestriction
