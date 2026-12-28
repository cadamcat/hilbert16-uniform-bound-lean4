import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ChainFactors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalJointRawSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourcePrecision
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Uniform polynomial source decompositions from numerical joint estimates -/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Joint

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

/- Open the numerical raw-list witness H,c before selecting all product lists.
Reuse the original positive finite minimum and finite maximum of input constants.
Choose exactly those lists once, build the existing raw decomposition, and retain
its term/origin links. Copy the original count, retained precision, prefactor
and unchanged costLower estimates; all core casts use the existing equalities. -/
/-- The numerical joint bounds supply uniform raw decompositions at a positive
retained fraction. Source: 04-calculus.tex:407–452. -/
theorem frameNumericalJointRawSourceContract_with_tail (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      (FrameRatePairLosses B → PaidByNumericalTail T B.commonThreshold H) ∧
      Nonempty (FrameRawSourceContract A p
        (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
        Bins Output H lam c) := by
  classical
  obtain ⟨H, c, hc, hexpr, hcommon, paid, hlists⟩ :=
    frameNumericalJointRawSourceLists_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      lam hlam hlam1
  obtain ⟨p₀, hp, _, hpB⟩ := frameCommonSourcePrecision B
  let values : Finset ℝ := insert 1 (Finset.univ.image fun e : Fin s => (Bins e).constant)
  let Cmax : ℝ := values.sup' (Finset.insert_nonempty _ _) id
  have hC1 : 1 ≤ Cmax := Finset.le_sup' (s := values) id (Finset.mem_insert_self _ _)
  have hC : ∀ e, (Bins e).constant ≤ Cmax := fun e => Finset.le_sup' (s := values) id
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)))
  have hpIn : ∀ e, p₀ ≤ (Bins e).sourcePrecision := by
    intro e
    change p₀ ≤ (boundsCastCore (hinp e) (B.bounds (inp e))).sourcePrecision
    rw [(boundsCastCore_source_data (hinp e) (B.bounds (inp e))).1]
    exact hpB (inp e)
  have orig (i : ι) := (T.test i).ownerRegion_weaken_subset
    (PacketRequest.frameOverlay_refines_right hRO)
  let products := fun i sign j α hα word hw direction =>
    (hlists i sign j α hα word hw direction).choose
  have hproducts := fun i sign j α hα word hw direction =>
    (hlists i sign j α hα word hw direction).choose_spec
  refine ⟨H, c, hc, hexpr, hcommon, paid, ⟨{
    sourceCount := polyChainCount (polyRequestMaxFiberCard A p (polyGrowthLabels R))
      (2 ^ (R.derivatives.sup List.length)) p * (Finset.univ.sup fun e : Fin s => (Bins e).sourceCount)
    sourcePrecision := lam * p₀
    sourcePrecision_positive := mul_pos hlam hp
    prefactorBound := Cmax * Real.exp c
    prefactorBound_positive := mul_pos (lt_of_lt_of_le zero_lt_one hC1) (Real.exp_pos _)
    sources := fun i sign j α hα word hw direction =>
      frameRawDecompositionOfProducts A p α hα word direction
        (products i sign j α hα word hw direction)
        (fun z hz => (hproducts i sign j α hα word hw direction).2.1 z
          ⟨⟨orig i sign j .band hz.1.1, hz.1.2⟩, PacketTest.mainDemandAt_mono (orig i) hz.2⟩)
        (hproducts i sign j α hα word hw direction).2.2
    product := fun i sign j α hα word hw direction q =>
      (products i sign j α hα word hw direction).get q
    product_term := fun _ _ _ _ _ _ _ _ _ => rfl
    source_count := fun i sign j α hα word hw direction =>
      (hproducts i sign j α hα word hw direction).1
    source_precision := ?_
    source_prefactor := ?_
    source_cost_lower := ?_ }⟩⟩
  · intro i sign j α hα word hw direction q
    let t := (products i sign j α hα word hw direction).get q
    change lam * p₀ ≤ t.term.precision
    rw [t.precision_eq]
    exact mul_le_mul_of_nonneg_left ((hpIn t.inputIdx).trans
      ((Bins t.inputIdx).source_precision _ _ _ _ _ _ _ _ _)) hlam.le
  · intro i sign j α hα word hw direction q
    let t := (products i sign j α hα word hw direction).get q
    change t.term.prefactor ≤ Cmax * Real.exp c
    rw [t.prefactor_eq]
    exact mul_le_mul_of_nonneg_right
      (((Bins t.inputIdx).source_prefactor _ _ _ _ _ _ _ _ _).trans (hC t.inputIdx))
      (Real.exp_nonneg _)
  · intro i sign j α hα word hw direction q
    let t := (products i sign j α hα word hw direction).get q
    change lam * p₀ ≤ t.term.costLower
    rw [t.costLower_eq]
    exact (mul_le_of_le_one_left hp.le hlam1.le).trans ((hpIn t.inputIdx).trans
      ((Bins t.inputIdx).source_cost_lower _ _ _ _ _ _ _ _ _))

/-- Read the same selected polynomial source estimates.
Source: 04-calculus.tex:407–452. -/
theorem frameNumericalJointRawSourceContract (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      Nonempty (FrameRawSourceContract A p
        (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
        Bins Output H lam c) := by
  obtain ⟨H, c, nonnegative, names, ready, _, raw⟩ :=
    frameNumericalJointRawSourceContract_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      lam hlam hlam1
  exact ⟨H, c, nonnegative, names, ready, raw⟩

#print axioms frameNumericalJointRawSourceContract_with_tail

end Joint
end Hilbert16.FramePolynomial
