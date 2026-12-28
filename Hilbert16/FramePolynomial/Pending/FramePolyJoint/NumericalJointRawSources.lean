import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalChainCoefficientAbsorption
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Polynomial raw sources from joint frame estimates

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth
open scoped BigOperators

open private framePrefixOnOverlay from Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section RawLists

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

/-- The selected factors on their joint domain have the same jets on
the overlay and on the original test. Source: 04-calculus.tex:245–313. -/
private theorem polyRawScopedEval_weaken (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (q : PacketPolynomial s) (π : Space j.val)
    (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π,
      (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α) β) :
    polyRawScopedEval A sign j.castSucc ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO))
      (polyOperandRegion A p (fun e => Inputs e i) sign ⟨j.castSucc,α⟩)
      ((Ctx i).lift sign j)
      (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
      (frameRawOperands A p X O hXO T Inputs i sign j α)
      (frameRawOperands_lift A p X O hXO T Ctx Inputs Bands i sign j α)
      q π hπ =
    polyRawScopedEval A sign j.castSucc (T.test i)
      (polyOperandRegion A p (fun e => Inputs e i) sign ⟨j.castSucc,α⟩) ((Ctx i).lift sign j)
      (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
      (frameRawOperands A p X O hXO T Inputs i sign j α)
      (frameRawOperands_lift A p X O hXO T Ctx Inputs Bands i sign j α)
      q π hπ := by
  induction q generalizing π with
  | constant c => rfl
  | input e => rfl
  | add f g ihf ihg =>
    simp only [polyRawScopedEval, ihf, ihg]
    rfl
  | mul f g ihf ihg =>
    simp only [polyRawScopedEval, ihf, ihg]
    rfl

private theorem polyChainFactors_weaken (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (q : PacketPolynomial s) (π : Space j.val)
    (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π,
      (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α) β)
    (w : List (ComplexDerivativeSlot (n + k))) :
    polyChainFactors A sign j ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO))
      ((Ctx i).lift sign j) (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
      (frameRawOperands A p X O hXO T Inputs i sign j α)
      (frameRawOperands_lift A p X O hXO T Ctx Inputs Bands i sign j α)
      q π hπ w =
    polyChainFactors A sign j (T.test i)
      ((Ctx i).lift sign j) (fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α)
      (frameRawOperands A p X O hXO T Inputs i sign j α)
      (frameRawOperands_lift A p X O hXO T Ctx Inputs Bands i sign j α)
      q π hπ w := by
  induction q generalizing π w with
  | constant c => rfl
  | input e => rfl
  | add f g ihf ihg =>
    simp only [polyChainFactors, ihf, ihg]
  | mul f g ihf ihg =>
    dsimp only [polyChainFactors]
    refine congrArg (List.flatMap · Finset.univ.toList) (funext fun fib => ?_)
    refine congrArg (List.flatMap · (wordSplits w)) (funext fun uv => ?_)
    have lf := fun β (hβ : β ∈ polyRawSourcePrefixes A sign f j.castSucc fib.val.1) =>
      hπ β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)
    have rg := fun β (hβ : β ∈ polyRawSourcePrefixes A sign g j.castSucc fib.val.2) =>
      hπ β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)
    have eval := polyRawScopedEval_weaken A p X O hXO T Z seed B c₀ hc₀ inp hinp hseed i sign j α
    apply congrArg₂ List.append
    · congr 1
      · exact congrArg (fun x => fun y => x.1.jet uv.1 y) (eval f fib.val.1 lf)
      · exact ihg fib.val.2 rg uv.2
    · congr 1
      · exact ihf fib.val.1 lf uv.1
      · exact congrArg (fun x => fun y => x.1.jet uv.2 y) (eval g fib.val.2 rg)

/-- One numerical comparison cut and constant give the actual polynomial raw
source lists from the joint bounds. On the source region, every factor
is evaluated at the same occurrence and the full coefficient is charged.
Source: 03-separation.tex:115–147,174–205 and 04-calculus.tex:245–313,407–452. -/
theorem frameNumericalJointRawSourceLists_with_tail (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      (FrameRatePairLosses B → PaidByNumericalTail T B.commonThreshold H) ∧
      ∀ i sign (j : Fin m) (α : Space j.val) (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
        (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
        (direction : DefectDirection (n + k)),
      ∃ terms : List (FrameProductSourceTerm A p
          (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Bins Output i sign j H lam c),
        terms.length ≤ polyChainCount (polyRequestMaxFiberCard A p (polyGrowthLabels R))
          (2 ^ (R.derivatives.sup List.length)) p *
            (Finset.univ.sup fun e : Fin s => (Bins e).sourceCount) ∧
        (∀ z ∈ (T.test i).mainRegion R H sign j α,
          z ∈ (Output i).domain sign ⟨j.castSucc,α⟩ ∧
          liftedDefect ((Output i).raw sign ⟨j.castSucc, α⟩) word direction z =
            (terms.map fun t => t.term.value z).sum) ∧
        (j.val = 0 → terms.length = 0) := by
  let Nf : ℝ := (polyRequestMaxFiberCard A p (polyGrowthLabels R) : ℝ)
  let K : ℕ := R.derivatives.sup List.length
  have hNf : 0 ≤ Nf := Nat.cast_nonneg _
  obtain ⟨H, c, hc, hexpr, hcommon, paid, hbound⟩ :=
    frameNumericalChainCoefficientAbsorption_with_tail B A p Nf K hNf lam hlam1
  have hready : ∀ e i v, H.Ready (T.test i).path v →
      (Bins e).threshold.Ready (T.test i).path v := by
    intro e i v hr
    change (boundsCastCore (hinp e) (B.bounds (inp e))).threshold.Ready (T.test i).path v
    rw [boundsCastCore_threshold]
    exact B.bounds_ready (inp e) i v (hcommon i v hr)
  refine ⟨H, c, hc, hexpr, hcommon, paid, ?_⟩
  intro i sign j α hα word hw direction
  apply frameRawSourceList A p R X O hsrc hXO hRO T Ctx Inputs Bands Bins H hready
    lam hlam hlam1.le c i sign j α hα word hw direction
  intro t ht q z hz hr hv
  let V := frameRawOperands A p X O hXO T Inputs i sign j α
  let S := frameRawChainSources A p R X O hsrc hXO T Ctx Inputs Bands Bins
    i sign j α hα word hw direction t ht
  by_cases onBand : z ∈ (T.test i).mainRegion R H sign j α
  · rw [Set.indicator_of_mem onBand]
    have lift := frameRawOperands_lift A p X O hXO T Ctx Inputs Bands i sign j α
    let P : Space j.val → Prop := fun β => β ∈ polyRawSourcePrefixes A sign p j.castSucc α
    let region := polyOperandRegion A p (fun e => Inputs e i) sign ⟨j.castSucc,α⟩
    have same := polyChainFactors_weaken A p X O hXO T Z seed B c₀ hc₀ inp hinp hseed
      i sign j α p α (fun _ h => h) word
    have member : t ∈ polyChainFactors A sign j
        ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO))
        ((Ctx i).lift sign j) P V lift p α (fun _ h => h) word :=
      (congrArg (fun terms => t ∈ terms) same).mpr ht
    have joint := frameJointOutputCoverage A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      i z ⟨onBand.1.2.1,hcommon i z.re hr⟩
    have inD : z ∈ region := frameRawOutput_operands A p R X O hsrc hXO hRO T Ctx Inputs Bands
      i sign j α (joint.1 sign _ (mainDemandAt_same_backstep (T.test i)
        (PacketRequest.frameOverlay_refines_right hRO) rfl onBand.2))
    have used (β : Space j.val) (hb : P β) := framePrefixOnOverlay X O hXO T
      (frameRawPrefixRegion A p R X O hsrc hXO T
        Inputs Bins H hready i sign j α t.inputIdx β hb onBand)
    let origin : PacketSourceIndex (Bins t.inputIdx).toUniformPacketBounds :=
      ⟨i,sign,j,.raw sign ⟨j.castSucc,t.label⟩,
        Or.inl ⟨t.label,rfl,frameRawSourceRequested A p R X hsrc sign j α hα t.label t.memP⟩,
        t.subword,frameRawChain_subword A p R X O hsrc hXO T Ctx Inputs Bands
          i sign j α hα word hw t ht,direction,q⟩
    let raw := sourceIndexUncastCore (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) origin
    have equal := sourceIndexUncastCore_data (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) origin
    have active : z ∈ raw.active := equal.1.symm ▸ (show z ∈ origin.active from ⟨used _ t.memP,hv⟩)
    have jets : ∀ e β hβ v z, (V e β hβ).jet v z =
        ((B.evaluation (inp e) i).raw sign ⟨j.castSucc, β⟩).jet v z :=
      fun e β _ v z => evaluationCastCore_raw_jet (hinp e) (B.evaluation (inp e) i)
        sign ⟨j.castSucc, β⟩ v z
    have smaller : R.Refines X := ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
    have price := hbound (inp t.inputIdx) raw inp ((Ctx i).lift sign j) P region V lift jets word
      (fun v hv => smaller.2.2.1 (R.derivatives_sublist word hw v hv)) α (fun _ h => h)
      (Nat.cast_le.mpr (polyMaxFiberCard_le_request A p (mem_polyGrowthLabels hα))) word
      (List.Sublist.refl _) (Finset.le_sup hw) t member z active hr inD
      (fun β hβ => (used β hβ).2)
    rw [equal.2.2.1,equal.2.2.2.2.1] at price
    exact price
  · rw [Set.indicator_of_notMem onBand]
    have room := (T.test i).mem_weaken_domain_of_backstep
      (PacketRequest.frameOverlay_refines_right hXO) rfl hz
    have charge := (S.source q).cost_positive z room (hready t.inputIdx i z.re hr) hv
    have pos := (S.source q).precision_positive
    exact (by simp [logPlusNorm] : logPlusNorm (0 : ℂ) = 0).le.trans
      (add_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hlam1.le) pos.le) charge.le) hc)

/-- Read the same selected polynomial source estimates.
Source: 04-calculus.tex:407–452. -/
theorem frameNumericalJointRawSourceLists (lam : ℝ) (hlam : 0 < lam) (hlam1 : lam < 1) :
    ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      ∀ i sign (j : Fin m) (α : Space j.val) (hα : R.RequestedMainLabel sign ⟨j.castSucc, α⟩)
        (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
        (direction : DefectDirection (n + k)),
      ∃ terms : List (FrameProductSourceTerm A p
          (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Bins Output i sign j H lam c),
        terms.length ≤ polyChainCount (polyRequestMaxFiberCard A p (polyGrowthLabels R))
          (2 ^ (R.derivatives.sup List.length)) p *
            (Finset.univ.sup fun e : Fin s => (Bins e).sourceCount) ∧
        (∀ z ∈ (T.test i).mainRegion R H sign j α,
          z ∈ (Output i).domain sign ⟨j.castSucc,α⟩ ∧
          liftedDefect ((Output i).raw sign ⟨j.castSucc, α⟩) word direction z =
            (terms.map fun t => t.term.value z).sum) ∧
        (j.val = 0 → terms.length = 0) := by
  obtain ⟨H, c, nonnegative, names, ready, _, lists⟩ :=
    frameNumericalJointRawSourceLists_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      lam hlam hlam1
  exact ⟨H, c, nonnegative, names, ready, lists⟩

#print axioms frameNumericalJointRawSourceLists_with_tail

end RawLists

end Hilbert16.FramePolynomial
