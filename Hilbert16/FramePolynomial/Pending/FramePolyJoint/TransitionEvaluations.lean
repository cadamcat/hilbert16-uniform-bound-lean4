import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FringeEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Subexpression evaluations on the original frame inputs

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Evaluations

variable (A : PacketTuple C s) (X O : PacketRequest m n k b) (hXO : X.Refines O)
  {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Evaluate any subexpression using the actual inputs of the original source request. -/
def frameSubBandEvaluation (i : ι) (sign : Bool) (j : Fin m) (q : PacketPolynomial s)
    (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈ X.labels) :
    LiftedEvaluation ((polyRawFamily A q).raw sign ⟨j.castSucc, α⟩)
      (frameRawBandDomain A X O hXO T source i sign j) (T.test i).input :=
  (polyRawScopedEval A sign j.castSucc (T.test i) (frameRawBandDomain A X O hXO T source i sign j)
    ((context i).lift sign j)
    (fun β : Space j.val => (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ X.labels)
    (frameRawBandInputs A X O hXO T source i sign j)
    (frameRawBandInputs_lift A X O hXO T context source bands i sign j) q α hα).1

/-- Every subexpression uses the same band lift as the context. -/
theorem frameSubBandEvaluation_lift (i : ι) (sign : Bool) (j : Fin m) (q : PacketPolynomial s)
    (α : Space j.val) (hα) :
    (frameSubBandEvaluation A X O hXO T context source bands i sign j q α hα).lift =
      (context i).lift sign j :=
  (polyRawScopedEval A sign j.castSucc (T.test i) (frameRawBandDomain A X O hXO T source i sign j)
    ((context i).lift sign j)
    (fun β : Space j.val => (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ X.labels)
    (frameRawBandInputs A X O hXO T source i sign j)
    (frameRawBandInputs_lift A X O hXO T context source bands i sign j) q α hα).2

theorem frameSubBandEvaluation_constant_jet (i : ι) (sign : Bool) (j : Fin m) (c : ℂ)
    (α : Space j.val) (hα) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubBandEvaluation A X O hXO T context source bands i sign j (.constant c) α hα).jet
      word z = if word = [] then (if α = 0 then c else 0) else 0 := rfl

theorem frameSubBandEvaluation_input_jet (i : ι) (sign : Bool) (j : Fin m) (e : Fin s)
    (α : Space j.val) (hα) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubBandEvaluation A X O hXO T context source bands i sign j (.input e) α hα).jet
      word z = ((source e i).raw sign ⟨j.castSucc, α⟩).jet word z := rfl

theorem frameSubBandEvaluation_add_jet (i : ι) (sign : Bool) (j : Fin m)
    (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.add f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (frameSubBandEvaluation A X O hXO T context source bands i sign j (.add f g) α hα).jet word z =
      (frameSubBandEvaluation A X O hXO T context source bands i sign j f α
        (fun β hβ => hα β (Finset.mem_union_left _ hβ))).jet word z +
      (frameSubBandEvaluation A X O hXO T context source bands i sign j g α
        (fun β hβ => hα β (Finset.mem_union_right _ hβ))).jet word z := rfl

/-- Multiplication has the full collision-fiber and independent Leibniz expansion. -/
theorem frameSubBandEvaluation_mul_jet (i : ι) (sign : Bool) (j : Fin m)
    (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.mul f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈ X.labels)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (frameRawBandDomain A X O hXO T source i sign j)) :
    (frameSubBandEvaluation A X O hXO T context source bands i sign j (.mul f g) α hα).jet word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α,
        ((wordSplits word).map fun qp =>
          (frameSubBandEvaluation A X O hXO T context source bands i sign j f fib.val.1
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (frameSubBandEvaluation A X O hXO T context source bands i sign j g fib.val.2
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum := by
  let D := (frameRawBandDomain A X O hXO T source i sign j)
  let L := (context i).lift sign j
  let P := fun β : Space j.val => (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ X.labels
  let E := frameRawBandInputs A X O hXO T source i sign j
  let hL := frameRawBandInputs_lift A X O hXO T context source bands i sign j
  let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc (T.test i) D L P E hL f fib.val.1
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
  let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc (T.test i) D L P E hL g fib.val.2
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
  exact rawProductEvaluation_jet_eq sign j.castSucc α D (T.test i).input L
    (fun fib => (left fib).1) (fun fib => (right fib).1)
    (fun fib => (left fib).2) (fun fib => (right fib).2) word z hz

include bands

/-- Actual input and context logarithms have identical jets on their common band. -/
theorem frameInput_logarithm_jet (e : Fin s) (i : ι) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    ((source e i).logarithm sign j l).jet word z = ((context i).logarithm sign j l).jet word z := by
  have hfun := congrFun (congrFun (congrFun (A.logarithm e) sign) j) l
  have hlift : ((source e i).logarithm sign j l).lift = ((context i).logarithm sign j l).lift := by
    rw [(source e i).logarithm_lift, (context i).logarithm_lift]
    exact congrFun (congrFun (bands e i) sign) j
  exact liftedEvaluation_jet_agree_fun hfun ((source e i).logarithm sign j l)
    ((context i).logarithm sign j l) hlift rfl z
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl hz)
      ((T.test i).mem_weaken_domain_of_backstep (PacketRequest.frameOverlay_refines_right hXO) rfl hz) word

/-- The differentiated transition weights are shared by the actual inputs and context. -/
theorem frameInput_transitionWeightJet (e : Fin s) (i : ι) (sign : Bool) (j : Fin m)
    (a : ℝ) (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ ((T.test i).geometry.room sign j).domain) :
    transitionWeightJet (source e i) sign j a word z =
      transitionWeightJet (context i) sign j a word z :=
  transitionWeightJet_congr_logarithm (source e i) (context i) sign j a word z
    (fun v => frameInput_logarithm_jet A X O hXO T context source bands e i sign j j v hz)

end Evaluations

/-- An actual recursive source parent is among the original input labels. -/
theorem frameSourceParentPrefixes (A : PacketTuple C s) (p : PacketPolynomial s)
    (R X : PacketRequest m n k b)
    (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (q : PacketPolynomial s)
    (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget) :
    ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc α,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈ X.labels :=
  fun β hβ => hsrc.1 (SourceAlgebra.source_parent_prefixes A p R t ht q α M hq β hβ)

/-- Every reached input transition is requested on the original family. -/
theorem frameSourceInputTransition (A : PacketTuple C s) (p : PacketPolynomial s)
    (R X : PacketRequest m n k b)
    (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
    (t : TransitionRequest m) (ht : t ∈ R.transitions) (e : Fin s)
    (α : Space t.band.val) (M : ℝ)
    (hq : (.input e, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget) :
    (⟨t.sign, t.band, α, M⟩ : TransitionRequest m) ∈ X.transitions :=
  hsrc.2.2.2.2.2.2.1 _ (SourceAlgebra.source_input_transition_mem A p R t ht e α M hq)

end Hilbert16.FramePolynomial
