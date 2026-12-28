import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JoinReserve
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Restriction
/-!
# Retained frame members at a common join reserve

Source: 03-separation.tex:149–204; 04-calculus.tex:407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial.FrameRestriction

open Hilbert16.Blueprint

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
  (reserve : ℝ) (hle : B.joinReserve ≤ reserve) (hres1 : reserve < 1)

/-- Restrict a member and enlarge its reserve, preserving its actual source family. -/
def retainedBounds :
    DifferentiatedPacketBounds (A.weaken hSO htS) (fun i => (E i).weaken hSQ) :=
  boundsRaiseJoinReserve (restrictBounds A hSO hSQ hcw hsil hback htS B) reserve hle hres1

/-- The retained member keeps its original threshold, growth constant, numerical source data and own weight. -/
theorem retainedBounds_data :
    (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).threshold = B.threshold ∧
    (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).constant = B.constant ∧
    (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).joinWeight = B.joinWeight ∧
    (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).joinReserve = reserve :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every retained source is an actual original source. -/
def retainedIndex
    (src : PacketSourceIndex
      (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).toUniformPacketBounds) :
    PacketSourceIndex B.toUniformPacketBounds :=
  restrictIndex A hSO hSQ hcw hsil hback htS B src

/-- Its member, sign, band and all numerical source data are unchanged; its paid points are
paid points of the original source. -/
theorem retainedIndex_data
    (src : PacketSourceIndex
      (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).toUniformPacketBounds) :
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).member = src.member ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).sign = src.sign ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).band = src.band ∧
    src.active ⊆
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).active ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.value = src.term.value ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.cost = src.term.cost ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.costLower = src.term.costLower ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.precision = src.term.precision ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.prefactor = src.term.prefactor ∧
    (retainedIndex A hSO hSQ hcw hsil hback htS B reserve hle hres1 src).term.mechanism.joinIndex =
      src.term.mechanism.joinIndex :=
  restrictIndex_data A hSO hSQ hcw hsil hback htS B src

/-- The original payment at retained precision pays the same weight after restriction. -/
theorem retainedBounds_common_room (lam w : ℝ) (hres : 0 ≤ reserve) (hlam1 : lam ≤ 1)
    (hroom : ∀ (src : PacketSourceIndex B.toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
        reserve * ((lam * src.term.precision) * src.term.costLower)) :
    ∀ (src : PacketSourceIndex
      (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (A.test src.member).geometry.constant * (A.test src.member).geometry.epsilon j ≤
        reserve * (src.term.precision * src.term.costLower) := by
  exact boundsRaiseJoinReserve_common_room
    (restrictBounds A hSO hSQ hcw hsil hback htS B) reserve lam w hle hres1 hres hlam1
      (fun src j hj => hroom (restrictIndex A hSO hSQ hcw hsil hback htS B src) j hj)

/-- Enlarging the reserve does not change pointwise cutoff factors. -/
theorem retainedBounds_lossFactors (eta : ℝ) (c : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (U : ℝ)
    (h : LossFactorsAt B eta c i sign j z U) :
    LossFactorsAt (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1)
      eta c i sign j z U :=
  lossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c i sign j z U h

/-- Enlarging the reserve does not change pointwise join factors or their weight. -/
theorem retainedBounds_joinFactors (eta : ℝ) (c w : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
    (h : JoinLossFactorsAt B eta c w i sign j z) :
    JoinLossFactorsAt (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1)
      eta c w i sign j z :=
  joinLossFactorsAt_refines A hSO hSQ hcw hsil hback htS B eta c w i sign j z h

/-- Every original safe column remains safe at the unchanged threshold and constant. -/
theorem retainedBounds_safeColumn (i : ι) (v : ℝ)
    (h : SafeColumn (E i) B.threshold B.constant v) :
    SafeColumn ((E i).weaken hSQ)
      (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).threshold
      (retainedBounds A hSO hSQ hcw hsil hback htS B reserve hle hres1).constant v :=
  safeColumn_refines hSQ hcw hback h

end Hilbert16.FramePolynomial.FrameRestriction
