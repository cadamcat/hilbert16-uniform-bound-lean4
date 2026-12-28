import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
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
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticBackgrounds
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticFrameFields
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputColumns
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOutputSources
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRawDecomposition
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSources
/-! # The fixed source-loss data of the output

The output's normalizations are the frame's, weakened; its join weight is the common join weight of
the frame and the members. Its join reserve lies halfway between the largest reserve of the frame
and the members and one, and the output's raw sources keep the same part of the members'
precisions: since the largest reserve is at most the square of the output's, every join of an
output source is paid by the output's reserve.
Source: `03-separation.tex:187–204`, `04-calculus.tex:101–127,147–158,407–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## The join reserve of the output -/

section Reserve

variable {O : PacketRequest m n k b} {ι : Type} {fam : ControlledPacketTests F b O ι}
  {E : ∀ i, PacketEvaluation C (fam.test i)} {Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)}
  (J : AnalyticJointEstimates fam E Em)

/-- The largest join reserve of the frame and the members. -/
def maxReserve : ℝ :=
  Finset.univ.fold max J.context.fixedSourceLossData.joinReserve
    fun e => (J.member e).fixedSourceLossData.joinReserve

theorem maxReserve_lt_one : maxReserve J < 1 :=
  (Finset.fold_max_lt _).mpr ⟨J.context.fixedSourceLossData.joinReserve_lt_one,
    fun e _ => (J.member e).fixedSourceLossData.joinReserve_lt_one⟩

theorem context_reserve_le : J.context.fixedSourceLossData.joinReserve ≤ maxReserve J :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

theorem member_reserve_le (e : Fin s) :
    (J.member e).fixedSourceLossData.joinReserve ≤ maxReserve J :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨e, Finset.mem_univ e, le_rfl⟩)

theorem maxReserve_pos : 0 < maxReserve J :=
  J.context.fixedSourceLossData.joinReserve_positive.trans_le (context_reserve_le J)

/-- The join reserve of the output, also the part of the members' precisions kept by the output's
raw sources. -/
def outputReserve : ℝ := (1 + maxReserve J) / 2

theorem outputReserve_pos : 0 < outputReserve J := by
  unfold outputReserve
  linarith [maxReserve_pos J]

theorem outputReserve_lt_one : outputReserve J < 1 := by
  unfold outputReserve
  linarith [maxReserve_lt_one J]

theorem maxReserve_le_outputReserve : maxReserve J ≤ outputReserve J := by
  unfold outputReserve
  linarith [maxReserve_lt_one J]

theorem maxReserve_le_sq : maxReserve J ≤ outputReserve J * outputReserve J := by
  unfold outputReserve
  nlinarith [sq_nonneg (1 - maxReserve J)]

end Reserve

/-! ## The loss data -/

section Data

variable (H : RegularOperation A B) (rm : Room A H.domain) {R O : PacketRequest m n k b}
  (h : R.Refines O) (hB : R.backstep = O.backstep) (htay : R.taylorOrder = O.taylorOrder)
  {ι : Type} (fam : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation C (fam.test i))
  (Em : ∀ i e, PacketEvaluation (A.core e) (fam.test i)) (window : ι → RateThreshold m)
  (ready : ∀ i, ∀ᶠ u in atTop, (window i).Ready ((fam.weaken h htay).test i).path u)
  (covers : ∀ i sign α z, ((fam.weaken h htay).test i).InWindow (window i) z.re →
    ((fam.weaken h htay).test i).MainDemandAt R sign α z →
    z ∈ outputDomain H ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) sign α)
  (J : AnalyticJointEstimates fam E Em) (cB : ℝ)

local notation "Out" => outputEvaluation H rm h htay fam E Em window ready covers

include hB in
/-- **The join room of an output source.** At a join of an output source, the join weight times
the geometric constant and the join epsilon is paid by the output's reserve of the source's
precision times its lower cost. -/
theorem outputSourceOf_join_room {i : ι} {sign : Bool} {j : Fin m} {Hth : RateThreshold m}
    {a : PacketAtom (core H rm)} {src : PacketSource (Out i) sign j Hth}
    (hs : OutputSourceOf H rm h htay fam E Em window ready covers J J.context cB
      (outputReserve J) i sign j a src)
    {node : Fin m} (hj : src.mechanism.joinIndex = some node) :
    J.joinWeight * ((fam.weaken h htay).test i).geometry.constant *
        ((fam.weaken h htay).test i).geometry.epsilon node ≤
      outputReserve J * (src.precision * src.costLower) := by
  rw [family_geometry_weaken h hB htay i]
  rcases hs with ⟨c, -, -, e, atom, hreq, w', hw', d', r, hmech, -, hcl, hp, -, -⟩ |
    ⟨atom, hreq, w', hw', d', r, hmech, -, hcl, hp, -, -⟩
  · rw [hmech, memberMechanism_joinIndex] at hj
    have hroom := J.member_join_room e ⟨i, sign, j, atom, hreq, w', hw', d', r⟩ node hj
    have hP : 0 ≤ (((J.member e).sources i sign j atom hreq w' hw' d').source r).precision *
        (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower :=
      mul_nonneg (((J.member e).sources i sign j atom hreq w' hw' d').source r).precision_positive.le
        (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower_positive.le
    have h1 : (J.member e).fixedSourceLossData.joinReserve *
          ((((J.member e).sources i sign j atom hreq w' hw' d').source r).precision *
            (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower) ≤
        outputReserve J * outputReserve J *
          ((((J.member e).sources i sign j atom hreq w' hw' d').source r).precision *
            (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower) :=
      mul_le_mul_of_nonneg_right ((member_reserve_le J e).trans (maxReserve_le_sq J)) hP
    rw [hp, hcl]
    have h2 : outputReserve J * outputReserve J *
          ((((J.member e).sources i sign j atom hreq w' hw' d').source r).precision *
            (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower) =
        outputReserve J * (outputReserve J *
          (((J.member e).sources i sign j atom hreq w' hw' d').source r).precision *
            (((J.member e).sources i sign j atom hreq w' hw' d').source r).costLower) := by ring
    exact hroom.trans (h1.trans h2.le)
  · rw [hmech, frameMechanism_joinIndex] at hj
    have hroom := J.context_join_room ⟨i, sign, j, atom, hreq, w', hw', d', r⟩ node hj
    have hP : 0 ≤ ((J.context.sources i sign j atom hreq w' hw' d').source r).precision *
        ((J.context.sources i sign j atom hreq w' hw' d').source r).costLower :=
      mul_nonneg ((J.context.sources i sign j atom hreq w' hw' d').source r).precision_positive.le
        ((J.context.sources i sign j atom hreq w' hw' d').source r).costLower_positive.le
    rw [hp, hcl]
    exact hroom.trans (mul_le_mul_of_nonneg_right
      ((context_reserve_le J).trans (maxReserve_le_outputReserve J)) hP)

/-- **The fixed source-loss data of the output**, for bounds of the output whose sources come from
the members' and the frame's sources. -/
def outputLossData (U : UniformPacketBounds (fam.weaken h htay) Out)
    (hU : ∀ s : PacketSourceIndex U, OutputSourceOf H rm h htay fam E Em window ready covers J
      J.context cB (outputReserve J) s.member s.sign s.band s.atom s.term) :
    FixedSourceLossData (fam.weaken h htay) Out U where
  normalization i sign r hr :=
    (frameNormalization H rm ((fam.weaken h htay).test i) ((E i).weaken h)
      (fun e => (Em i e).weaken h) (window i) (ready i) (covers i)
      (formulaWeaken h hB (J.context.fixedSourceLossData.normalization i sign r
        (h.2.2.2.2.2.2.2.1 hr)))).restrict
      (fun _ hz => (fam.test i).weaken_domain_subset h hz)
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  joinReserve := outputReserve J
  joinReserve_positive := outputReserve_pos J
  joinReserve_lt_one := outputReserve_lt_one J
  join_precision_room s node hj :=
    outputSourceOf_join_room H rm h hB htay fam E Em window ready covers J cB (hU s) hj

theorem outputLossData_normalization_jet (U : UniformPacketBounds (fam.weaken h htay) Out)
    (hU : ∀ s : PacketSourceIndex U, OutputSourceOf H rm h htay fam E Em window ready covers J
      J.context cB (outputReserve J) s.member s.sign s.band s.atom s.term)
    (i : ι) (sign : Bool) (r : NormalizationRequest m) (hr : r ∈ R.normalizations) :
    ((outputLossData H rm h hB htay fam E Em window ready covers J cB U hU).normalization i sign r
      hr).jet = (J.context.fixedSourceLossData.normalization i sign r (h.2.2.2.2.2.2.2.1 hr)).jet :=
  rfl

end Data

#print axioms maxReserve_le_sq
#print axioms outputSourceOf_join_room
#print axioms outputLossData
#print axioms outputLossData_normalization_jet

end Hilbert16.CleanRoom.PositiveAnalytic
