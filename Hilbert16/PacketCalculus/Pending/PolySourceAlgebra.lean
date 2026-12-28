import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ExpLinear
import Hilbert16.ExponentialMonomial.FringeRooms
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.ScaleModulus
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.MonomialFormula
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.Pending.PolyInputSideNeed
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyItems
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceChildScopedEval
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Polynomial transition algebra for arbitrary source requests

Scoped evaluations and sub-expression remainders depend only on the prepared
request. Their identities apply before choosing a control plan.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Scoped evaluation of `(polyRawFamily A q).raw sign ⟨j.castSucc, α⟩` on
`(T_base.geometry.room sign j).domain` for any sub-polynomial `q : PacketPolynomial s`
whose source prefixes lie in `(polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels`. -/
def polySubBandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m)
    (q : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels) :
    LiftedEvaluation ((polyRawFamily A q).raw sign ⟨j.castSucc, α⟩)
      (polyOperandBand A evalMap p W Q_base hMO E_base sign j) T_base.input :=
  let S := W
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let D_room := (polyOperandBand A evalMap p W Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyOperandBand_subset A evalMap p W Q_base hMO E_base sign j e β (by simpa only [P, PacketRequest.overlay] using hβ))
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  (polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL q α hα).1

theorem polyBandScopedEval_source_prefixes (A : PacketTuple C s)
    (p : PacketPolynomial s) (W : PacketRequest m n k b)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ W.labels) :
    ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels := by
  intro β hβ
  have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈
      polySourceLabels A p W := by
    apply Finset.mem_biUnion.mpr
    exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
  exact Finset.mem_union_right _
    (polySourceLabels_mono A p (polyTransitionClosure_refines A p W).1 hsource)

/-- Scoped evaluation of `(polyRawFamily A p).raw sign ⟨j.castSucc, α⟩` on
`(T_base.geometry.room sign j).domain` constructed directly from the prepared
input evaluations `(evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base`. -/
def polyBandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ W.labels) :
    LiftedEvaluation ((polyRawFamily A p).raw sign ⟨j.castSucc, α⟩)
      (polyOperandBand A evalMap p W Q_base hMO E_base sign j) T_base.input :=
  polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j p α
    (polyBandScopedEval_source_prefixes A p W sign j α hmem)

/-- On `(polyOperandBand A evalMap p W Q_base hMO E_base sign j)`, every requested band raw jet of
`M.evaluateOverlay hMO E_base` equals the jet of `polyBandScopedEval`. -/
theorem polyOrdinaryEvaluation_raw_jet_eq_bandScopedEval (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : (sign, ⟨j.castSucc, α⟩) ∈ W.labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (polyOperandBand A evalMap p W Q_base hMO E_base sign j))
    (hout : z ∈ (polyEvalOfBase A evalMap p hMO E_base).domain sign ⟨j.castSucc, α⟩) :
    (((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
      hMO E_base).raw sign ⟨j.castSucc, α⟩).jet word z =
      (polyBandScopedEval A evalMap p W Q_base hMO E_base sign j α hmem).jet word z := by
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := W
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := M.evaluateOverlay hMO E_base
  let D_room := (polyOperandBand A evalMap p W Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyOperandBand_subset A evalMap p W Q_base hMO E_base sign j e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  have hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α, P β := by
    intro β hβ
    have hsource : (sign, (⟨j.castSucc, β⟩ : PacketLabel m)) ∈ polySourceLabels A p S := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(sign, ⟨j.castSucc, α⟩), hmem, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Finset.mem_union_right _
      (polySourceLabels_mono A p (polyTransitionClosure_refines A p S).1 hsource)
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩ :=
    hout
  exact liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
    hElift rfl z hz_poly hz word

/-- At `q = .constant c`, `polySubBandScopedEval` evaluates definitionally to
`if word = [] then (if α = 0 then c else 0) else 0`. -/
theorem polySubBandScopedEval_constant_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (c : ℂ) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.constant c) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j (.constant c) α hα).jet word z =
      (if word = [] then (if α = 0 then c else 0) else 0) := rfl

/-- At `q = .input e`, `polySubBandScopedEval` evaluates definitionally to the
prepared input evaluation `(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubBandScopedEval_input_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (e : Fin s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.input e) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j (.input e) α hα).jet word z =
      (((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
        E_base).raw sign ⟨j.castSucc, α⟩).jet word z := rfl

/-- At `q = .add f g`, `polySubBandScopedEval` evaluates definitionally to the
sum of the `polySubBandScopedEval` jets of `f` and `g`. -/
theorem polySubBandScopedEval_add_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.add f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j (.add f g) α hα).jet word z =
      (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j f α
        (fun β hβ => hα β (Finset.mem_union_left _ hβ))).jet word z +
      (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j g α
        (fun β hβ => hα β (Finset.mem_union_right _ hβ))).jet word z := rfl

/-- At `q = .mul f g`, `polySubBandScopedEval` expands on `(T_base.geometry.room sign j).domain`
into the finite convolution sum over `RawProductIndex` and `wordSplits`. -/
theorem polySubBandScopedEval_mul_jet_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (f g : PacketPolynomial s) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign (.mul f g) j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (polyOperandBand A evalMap p W Q_base hMO E_base sign j)) :
    (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j (.mul f g) α hα).jet word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j f fib.val.1
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j g fib.val.2
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum := by
  let S := W
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let D_room := (polyOperandBand A evalMap p W Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyOperandBand_subset A evalMap p W Q_base hMO E_base sign j e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL f fib.val.1
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
  let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc α =>
    polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL g fib.val.2
      (fun β hβ => hα β (Finset.mem_biUnion.mpr
        ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
  exact rawProductEvaluation_jet_eq sign j.castSucc α D_room T_base.input L
    (fun fib => (left fib).1) (fun fib => (right fib).1)
    (fun fib => (left fib).2) (fun fib => (right fib).2) word z hz

private theorem list_map_add_sum {α : Type*} (l : List α) (f g : α → ℂ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Sub-polynomial non-terminal transition remainder jet for any sub-polynomial `q`
and any child term finset `terms`, fixing the ambient polynomial `p` and
refinement `hMO`. -/
def polySubNonterminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band q t.prefixValues
    hparent).jet word z -
    ∑ c ∈ terms.attach,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
          (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
            (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum

private theorem list_map_zero_sum {α : Type*} (l : List α) :
    (l.map fun _ : α => (0 : ℂ)).sum = 0 := by
  induction l with
  | nil => simp
  | cons _ tl ih => simp only [List.map_cons, List.sum_cons, ih, zero_add]

/-- At `q = .add f g`, `polySubNonterminalTransitionRemainderJet` over any child
finset `terms` splits into the sum of the `f` and `g` remainders over `terms`. -/
theorem polySubNonterminalTransitionRemainderJet_add_same_terms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.add f g) terms hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        f terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_left _ hβ))
        word z +
      polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        g terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c hc β (Finset.mem_union_right _ hβ))
        word z := by
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_add_jet_eq]
  have hsum :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
              (.add f g) (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
              f (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_left _ hβ))).jet qp.2 z).sum) +
      (∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
              g (Fin.snoc t.prefixValues c.1)
              (fun β hβ => hchild c.1 c.2 β (Finset.mem_union_right _ hβ))).jet qp.2 z).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    rw [polySubFringeScopedEval_add_jet_eq, mul_add]
  rw [hsum]
  ring

/-- Restricting the child finset `terms` in `polySubNonterminalTransitionRemainderJet`
to a subset `terms_sub ⊆ terms` does not change the remainder jet on
`(T_base.geometry.room t.sign ⟨t.band.val + 1, h⟩).domain` whenever every
`c ∈ terms \ terms_sub` is absent from `(polyRawFamily A q).tree.children t.sign t.band t.prefixValues`. -/
theorem polySubNonterminalTransitionRemainderJet_subset_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ polyOperandFringe A evalMap p W Q_base hMO E_base t.sign t.band) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      q terms hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        q terms_sub hparent (fun c hc => hchild c (hsub hc)) word z := by
  classical
  unfold polySubNonterminalTransitionRemainderJet
  congr 1
  let F_term : ℝ → ℂ := fun c =>
    if hc : c ∈ terms then
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z).sum
    else 0
  have h1 :
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2)).jet qp.2 z).sum =
      ∑ c ∈ terms, F_term c := by
    rw [← Finset.sum_attach terms F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left c.2]
  have h2 :
      ∑ c ∈ terms_sub.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
              (Fin.snoc t.prefixValues c.1) (hchild c.1 (hsub c.2))).jet qp.2 z).sum =
      ∑ c ∈ terms_sub, F_term c := by
    rw [← Finset.sum_attach terms_sub F_term]
    apply Finset.sum_congr rfl
    intro c _
    dsimp only [F_term]
    rw [dite_eq_left (hsub c.2)]
  rw [h1, h2]
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  dsimp only [F_term]
  rw [dite_eq_left hc]
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
            (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hj0 : (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
        (Fin.snoc t.prefixValues c) (hchild c hc)).jet qp.2 z = 0 :=
      liftedEvaluation_jet_zero_of_absent_raw A q t.sign t.band t.prefixValues c
        (habsent c hc hnot)
        (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h q
          (Fin.snoc t.prefixValues c) (hchild c hc))
        qp.2 hz'
    rw [hj0, mul_zero]
  rw [hzero, list_map_zero_sum]

/-- At `q = .add f g` and `terms = (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree ...).terms`,
`polySubNonterminalTransitionRemainderJet` decomposes into the sum of the `f` and `g`
remainders over their respective `sourcePrefixTruncation` finsets. -/
theorem polySubNonterminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz' : z ∈ polyOperandFringe A evalMap p W Q_base hMO E_base t.sign t.band) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_left) hc)
          β (Finset.mem_union_left _ hβ))
        word z +
      polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ))
        (fun c hc β hβ => hchild c
          (sourcePrefixTruncation_terms_subset (Set.subset_union_right) hc)
          β (Finset.mem_union_right _ hβ))
        word z := by
  rw [polySubNonterminalTransitionRemainderJet_add_same_terms]
  congr 1
  · exact polySubNonterminalTransitionRemainderJet_subset_eq A evalMap p W Q_base hMO E_base t h f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'
  · exact polySubNonterminalTransitionRemainderJet_subset_eq A evalMap p W Q_base hMO E_base t h g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ _ word hz'

/-- At `q = .input e`, `polySubNonterminalTransitionRemainderJet` for any ambient
polynomial `p` reduces to `transitionRemainderJet` of the prepared input evaluation
`(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubNonterminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (e : Fin s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.input e)
      (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  unfold polySubNonterminalTransitionRemainderJet transitionRemainderJet
  rw [polySubBandScopedEval_input_jet_eq A evalMap p W Q_base hMO E_base
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms.attach, _ = _
  rw [← Finset.sum_attach (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [polySubFringeScopedEval_input_jet_eq A evalMap p W Q_base hMO E_base
    t h e (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2) qp.2 z]
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
    E_base t.sign t.band c.1 qp.1 hz]
  rfl

/-- At `q = .constant c`, `polySubNonterminalTransitionRemainderJet` for any ambient
polynomial `p` vanishes identically. -/
theorem polySubNonterminalTransitionRemainderJet_constant_eq_zero (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues a),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent hchild word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_constant_jet_eq]
  have hsum :
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band a.1 qp.1 z *
            (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
              (.constant c) (Fin.snoc t.prefixValues a.1) (hchild a.1 a.2)).jet qp.2 z).sum =
      ∑ a ∈ (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
          t.prefixValues t.budget).terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band a qp.1 z *
            (if qp.2 = [] then (if (Fin.snoc t.prefixValues a : Space (t.band.val + 1)) = 0 then c else 0) else 0)).sum := by
    rw [← Finset.sum_attach (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms]
    rfl
  rw [hsum, hterms, Finset.sum_singleton,
    wordSplits_transitionWeightJet_zero E_base t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

/-- Sub-polynomial terminal transition remainder jet for any sub-polynomial `q`
and any child term finset `terms`, fixing the ambient polynomial `p` and
refinement `hMO`. -/
def polySubTerminalTransitionRemainderJet (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band q t.prefixValues
    hparent).jet word z -
    ∑ c ∈ terms,
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            (T_base.input z)).sum

/-- Restricting the child finset `terms` in `polySubTerminalTransitionRemainderJet`
to a subset `terms_sub ⊆ terms` does not change the remainder jet whenever every
`c ∈ terms \ terms_sub` is absent from `(polyRawFamily A q).tree.children t.sign t.band t.prefixValues`. -/
theorem polySubTerminalTransitionRemainderJet_subset_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (q : PacketPolynomial s) (terms terms_sub : Finset ℝ)
    (hsub : terms_sub ⊆ terms)
    (habsent : ∀ c ∈ terms, c ∉ terms_sub →
      c ∉ (polyRawFamily A q).tree.children t.sign t.band t.prefixValues)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      q terms hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        q terms_sub hparent word z := by
  unfold polySubTerminalTransitionRemainderJet
  congr 1
  symm
  apply Finset.sum_subset hsub
  intro c hc hnot
  have hzero :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band c qp.1 z *
          complexIndependentJet qp.2
            (fun y => (polyTerminalCoefficient A q t.sign
              (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
              (ordinaryProjection y))
            (T_base.input z)) =
      (wordSplits word).map (fun _ => (0 : ℂ)) := by
    apply List.map_congr_left
    intro qp _
    have hval0 : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A q t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
        (ordinaryProjection y)) = (0 : ComplexSpace (n + k) → ℂ) := by
      funext y
      exact congrFun (polyTerminalCoefficient_zero_of_absent_child A q t.sign t.band hlast
        t.prefixValues c (habsent c hc hnot)) (ordinaryProjection y)
    rw [hval0, congrFun (complexIndependentJet_zero qp.2) (T_base.input z), Pi.zero_apply, mul_zero]
  rw [hzero, list_map_zero_sum]

/-- At `q = .constant c`, `polySubTerminalTransitionRemainderJet` for any ambient
polynomial `p` vanishes identically. -/
theorem polySubTerminalTransitionRemainderJet_constant_eq_zero (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (c : ℂ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.constant c)
      (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z = 0 := by
  have hterms : (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).terms = {0} := by
    ext a
    rw [(sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
      t.prefixValues t.budget).exact_terms]
    have hcut : 0 < (sourcePrefixTruncation (polyRawFamily A (.constant c)).tree t.sign t.band
        t.prefixValues t.budget).cutoff :=
      sourcePrefixTruncation_positive _ _ _ _ _
    have hch : a ∈ (polyRawFamily A (.constant c)).tree.children t.sign t.band t.prefixValues ↔ a = 0 :=
      Iff.rfl
    rw [hch, Finset.mem_singleton]
    exact ⟨fun ha => ha.1, fun ha => ⟨ha, ha ▸ hcut⟩⟩
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_constant_jet_eq, hterms, Finset.sum_singleton]
  have hval : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A (.constant c) t.sign
      (castLeaf (PacketLabel.child t.band t.prefixValues 0) hlast)).value
      (ordinaryProjection y)) =
      fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0 := by
    funext y
    rw [polyTerminalCoefficient_constant_value]
    simp only [castLeaf_eq_zero_iff (PacketLabel.child t.band t.prefixValues 0) hlast]
    rfl
  rw [hval]
  have hjet : ∀ u : List (ComplexDerivativeSlot (n + k)),
      complexIndependentJet u
        (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
        (T_base.input z) =
      if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0 := by
    intro u
    by_cases hu : u = []
    · subst hu
      rfl
    · rw [ite_eq_right hu]
      exact complexIndependentJet_const u _ (T_base.input z) hu
  have hcongr :
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band 0 qp.1 z *
          complexIndependentJet qp.2
            (fun _ => if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0)
            (T_base.input z)) =
      ((wordSplits word).map fun qp =>
        transitionWeightJet E_base t.sign t.band 0 qp.1 z *
          (if qp.2 = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)) := by
    apply List.map_congr_left
    intro qp _
    rw [hjet qp.2]
  rw [hcongr,
    wordSplits_transitionWeightJet_zero E_base t.sign t.band word z
      (fun u => if u = [] then (if (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 then c else 0) else 0)]
  have hsnoc : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) = 0 ↔ t.prefixValues = 0 := by
    constructor
    · intro h0
      funext i
      have hi : (Fin.snoc t.prefixValues (0 : ℝ) : Space (t.band.val + 1)) i.castSucc = (0 : ℝ) :=
        congrFun h0 i.castSucc
      simpa using hi
    · intro h0
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        have hj : t.prefixValues j = (0 : ℝ) := congrFun h0 j
        simpa using hj
  simp only [hsnoc, sub_self]

/-- At `q = .add f g`, `polySubTerminalTransitionRemainderJet` over any child
finset `terms` splits into the sum of the `f` and `g` remainders over `terms`
whenever `T_base.ordinary.value z` lies in the terminal coefficient domains of
`f` and `g` for every `c ∈ terms`. -/
theorem polySubTerminalTransitionRemainderJet_add_same_terms (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.add f g) terms hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        f terms (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        g terms (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_add_jet_eq]
  have hsum :
      ∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A (.add f g) t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum =
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A f t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum) +
      (∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            complexIndependentJet qp.2
              (fun y => (polyTerminalCoefficient A g t.sign
                (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).value
                (ordinaryProjection y))
              (T_base.input z)).sum) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    rw [← list_map_add_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro qp _
    have hdom_c := hdom c hc
    rw [← ordinaryProjection_test_input T_base z] at hdom_c
    let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
    refine Eq.trans ?_ (mul_add _ _ _)
    exact congrArg (transitionWeightJet E_base t.sign t.band c qp.1 z * ·)
      (ordinaryCoefficientAdd_jet_eq
        (polyTerminalCoefficient A f t.sign ν)
        (polyTerminalCoefficient A g t.sign ν)
        qp.2 hdom_c.1 hdom_c.2)
  rw [hsum]
  ring

/-- At `q = .add f g` and `terms = (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree ...).terms`,
`polySubTerminalTransitionRemainderJet` decomposes into the sum of the `f` and `g`
remainders over their respective `sourcePrefixTruncation` finsets. -/
theorem polySubTerminalTransitionRemainderJet_add_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ}
    (hdom : ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band
        t.prefixValues t.budget).terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.add f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.add f g)
      (sourcePrefixTruncation (polyRawFamily A (.add f g)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z =
      polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        f
        (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_left _ hβ)) word z +
      polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        g
        (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
        (fun β hβ => hparent β (Finset.mem_union_right _ hβ)) word z := by
  rw [polySubTerminalTransitionRemainderJet_add_same_terms A evalMap p W Q_base hMO E_base
    t hlast f g _ hparent word hdom]
  congr 1
  · exact polySubTerminalTransitionRemainderJet_subset_eq A evalMap p W Q_base hMO E_base t hlast f
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_left)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z
  · exact polySubTerminalTransitionRemainderJet_subset_eq A evalMap p W Q_base hMO E_base t hlast g
      _ _ (sourcePrefixTruncation_terms_subset Set.subset_union_right)
      (fun _ hc hnot => not_mem_children_of_not_mem_sourcePrefixTruncation hc hnot)
      _ word z

private theorem packetLabel_eq_leaf' (α : PacketLabel m) (h : α.1.val = m) :
    α = PacketLabel.leaf m (castLeaf α h) := by
  rcases α with ⟨d, c⟩
  have hd : d = Fin.last m := Fin.ext h
  subst hd
  rfl

private theorem liftedEvaluation_jet_of_label_eq {C' : PacketCore Tag F n b}
    {R' : PacketRequest m n k b} {T' : PacketTest F n b R'}
    (E : PacketEvaluation C' T') (sign : Bool) {α β : PacketLabel m} (h : α = β)
    {z : ℂ} (hz : z ∈ E.domain sign β)
    (r : RepresentativeAt (C'.raw sign β) (E.raw sign β).lift (T'.input z))
    (word : List (ComplexDerivativeSlot (n + k))) :
    (E.raw sign α).jet word z =
      complexIndependentJet word ((C'.raw sign β).value r.representative) (T'.input z) := by
  subst h
  exact evaluation_jet_at_representative (E.raw sign α) hz r word

/-- At `q = .input e`, `polySubTerminalTransitionRemainderJet` for any ambient
polynomial `p` reduces to `transitionRemainderJet` of the prepared input evaluation
`(evalMap e).evaluateOverlay ... E_base`. -/
theorem polySubTerminalTransitionRemainderJet_input_eq (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (e : Fin s)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain)
    (hchildD : ∀ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms,
      z ∈ ((evalMap e).evaluateOverlay
        (((commonSourcePreparation { A with evaluationMap := evalMap }
          (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
        E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c))
    (hdom : ∀ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms,
      T_base.ordinary.value z ∈
        ((A.core e).coefficient t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.input e)
      (sourcePrefixTruncation (polyRawFamily A (.input e)).tree t.sign t.band t.prefixValues t.budget).terms
      hparent word z =
      transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms word z := by
  let E_e := (evalMap e).evaluateOverlay
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
    E_base
  unfold polySubTerminalTransitionRemainderJet transitionRemainderJet
  rw [polySubBandScopedEval_input_jet_eq A evalMap p W Q_base hMO E_base
    t.sign t.band e t.prefixValues hparent word z]
  change _ - ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms, _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [← transitionWeightJet_evaluateWeaken_eq (evalMap e) (A.logarithm e)
    (((commonSourcePreparation { A with evaluationMap := evalMap }
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
    E_base t.sign t.band c qp.1 hz]
  congr 1
  have hmem : c ∈ (A.core e).tree.children t.sign t.band t.prefixValues :=
    (((sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).exact_terms c).mp hc).1
  let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
  have hval_eq : (fun y : ComplexSpace (n + k) => (polyTerminalCoefficient A (.input e) t.sign ν).value (ordinaryProjection y)) =
      (fun y : ComplexSpace (n + k) => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) := by
    funext y
    exact congrFun (polyTerminalCoefficient_input_value_of_mem_children A e t.sign t.band hlast
      t.prefixValues c hmem) (ordinaryProjection y)
  have hleaf : PacketLabel.child t.band t.prefixValues c = PacketLabel.leaf m ν :=
    packetLabel_eq_leaf' (PacketLabel.child t.band t.prefixValues c) hlast
  have hchild_leaf : z ∈ E_e.domain t.sign (PacketLabel.leaf m ν) :=
    hleaf ▸ hchildD c hc
  obtain ⟨r⟩ := (E_e.raw t.sign (PacketLabel.leaf m ν)).sample_representative hchild_leaf
  have hjet_r : (E_e.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z =
      complexIndependentJet qp.2
        (((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative)
        (T_base.input z) :=
    liftedEvaluation_jet_of_label_eq E_e t.sign hleaf hchild_leaf r qp.2
  have hord : ordinaryProjection (T_base.input z) ∈ ((A.core e).coefficient t.sign ν).domain := by
    rw [ordinaryProjection_test_input T_base z]
    exact hdom c hc
  have hev : (fun y => ((A.core e).coefficient t.sign ν).value (ordinaryProjection y)) =ᶠ[nhds (T_base.input z)]
      ((A.core e).raw t.sign (PacketLabel.leaf m ν)).value r.representative := by
    filter_upwards [(((A.core e).raw t.sign (PacketLabel.leaf m ν)).domain_open r.representative).mem_nhds r.contains,
      (((ordinaryLifted Unit k ((A.core e).coefficient t.sign ν)).domain_open ()).mem_nhds hord)] with y hyr hyc
    exact ((A.core e).terminal_identity t.sign ν r.representative y hyr hyc).symm
  exact (congrArg (fun f => complexIndependentJet qp.2 f (T_base.input z)) hval_eq).trans
    (((Hilbert16.Blueprint.complexIndependentJet_eventuallyEq hev qp.2).self_of_nhds).trans hjet_r.symm)

/-- At `q = .mul f g`, `polySubNonterminalTransitionRemainderJet` expands both the
parent raw jet and each child raw jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polySubNonterminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p W Q_base hMO E_base t.sign t.band)
    (hz' : z ∈ polyOperandFringe A evalMap p W Q_base hMO E_base t.sign t.band) :
    polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.mul f g) terms hparent hchild word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ terms.attach,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c.1),
              ((wordSplits qp.2).map fun uv =>
                (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
                  f fib_c.val.1
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_left _ hβ⟩))).jet uv.1 z *
                (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
                  g fib_c.val.2
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_right _ hβ⟩))).jet uv.2 z).sum).sum := by
  unfold polySubNonterminalTransitionRemainderJet
  rw [polySubBandScopedEval_mul_jet_eq A evalMap p W Q_base hMO E_base
    t.sign t.band f g t.prefixValues hparent word hz]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [polySubFringeScopedEval_mul_jet_eq A evalMap p W Q_base hMO E_base
    t h f g (Fin.snoc t.prefixValues c.1) (hchild c.1 c.2) qp.2 hz']

/-- At `q = .mul f g`, `polySubTerminalTransitionRemainderJet` expands both the
parent raw jet and each leaf coefficient jet into sums over `RawProductIndex` and `wordSplits`. -/
theorem polySubTerminalTransitionRemainderJet_mul_expand (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p W Q_base hMO E_base t.sign t.band)
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.mul f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.mul f g) terms hparent word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum -
      ∑ c ∈ terms,
        ((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (Fin.last m) (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast),
              ((wordSplits qp.2).map fun uv =>
                complexIndependentJet uv.1
                  (fun y => (polyTerminalCoefficient A f t.sign fib_c.val.1).value
                    (ordinaryProjection y))
                  (T_base.input z) *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A g t.sign fib_c.val.2).value
                    (ordinaryProjection y))
                  (T_base.input z)).sum).sum := by
  unfold polySubTerminalTransitionRemainderJet
  rw [polySubBandScopedEval_mul_jet_eq A evalMap p W Q_base hMO E_base
    t.sign t.band f g t.prefixValues hparent word hz]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  congr 1
  have hord : ordinaryProjection (T_base.input z) ∈
      (polyTerminalCoefficient A (.mul f g) t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
    rw [ordinaryProjection_test_input T_base z]
    exact hdom c hc
  exact polyTerminalCoefficient_mul_jet_eq A f g t.sign
    (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast) qp.2 hord

/-- Triangle-inequality bound for `polySubNonterminalTransitionRemainderJet` at `.mul f g`
from `polySubNonterminalTransitionRemainderJet_mul_expand`. -/
theorem polySubNonterminalTransitionRemainderJet_mul_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (h : t.band.val + 1 < m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (hchild : ∀ c ∈ terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p W Q_base hMO E_base t.sign t.band)
    (hz' : z ∈ polyOperandFringe A evalMap p W Q_base hMO E_base t.sign t.band) :
    ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      (.mul f g) terms hparent hchild word z‖ ≤
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ‖((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum‖ +
      ∑ c ∈ terms.attach,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c.1 qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (⟨t.band.val + 1, h⟩ : Fin m).castSucc (Fin.snoc t.prefixValues c.1),
              ((wordSplits qp.2).map fun uv =>
                (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
                  f fib_c.val.1
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_left _ hβ⟩))).jet uv.1 z *
                (polySubFringeScopedEval A evalMap p W Q_base hMO E_base t h
                  g fib_c.val.2
                  (fun β hβ => hchild c.1 c.2 β (Finset.mem_biUnion.mpr
                    ⟨fib_c.val, fib_c.property, Finset.mem_union_right _ hβ⟩))).jet uv.2 z).sum).sum‖ := by
  rw [polySubNonterminalTransitionRemainderJet_mul_expand A evalMap p W Q_base hMO E_base
    t h f g terms hparent hchild word hz hz']
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- Triangle-inequality bound for `polySubTerminalTransitionRemainderJet` at `.mul f g`
from `polySubTerminalTransitionRemainderJet_mul_expand`. -/
theorem polySubTerminalTransitionRemainderJet_mul_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (hlast : t.band.val + 1 = m)
    (f g : PacketPolynomial s) (terms : Finset ℝ)
    (hparent : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g) t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandBand A evalMap p W Q_base hMO E_base t.sign t.band)
    (hdom : ∀ c ∈ terms,
      T_base.ordinary.value z ∈
        (polyTerminalCoefficient A (.mul f g) t.sign
          (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain) :
    ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      (.mul f g) terms hparent word z‖ ≤
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign t.band.castSucc t.prefixValues,
        ‖((wordSplits word).map fun qp =>
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band f fib.val.1
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubBandScopedEval A evalMap p W Q_base hMO E_base t.sign t.band g fib.val.2
            (fun β hβ => hparent β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum‖ +
      ∑ c ∈ terms,
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet E_base t.sign t.band c qp.1 z *
            ∑ fib_c : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
              (Fin.last m) (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast),
              ((wordSplits qp.2).map fun uv =>
                complexIndependentJet uv.1
                  (fun y => (polyTerminalCoefficient A f t.sign fib_c.val.1).value
                    (ordinaryProjection y))
                  (T_base.input z) *
                complexIndependentJet uv.2
                  (fun y => (polyTerminalCoefficient A g t.sign fib_c.val.2).value
                    (ordinaryProjection y))
                  (T_base.input z)).sum).sum‖ := by
  rw [polySubTerminalTransitionRemainderJet_mul_expand A evalMap p W Q_base hMO E_base
    t hlast f g terms hparent word hz hdom]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))

/-- The source list includes its expression at the requested prefix and budget. -/
theorem polyTransitionSources_self (A : PacketTuple C s) (p : PacketPolynomial s)
    (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    (p, α, M) ∈ polyTransitionSources A sign p j α M := by
  cases p <;> simp [polyTransitionSources]

/-- Every sub-expression parent source is included in the prepared labels. -/
theorem source_parent_prefixes (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget) :
    ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc α,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels := by
  classical
  intro β hβ
  have parent : (t.sign, (⟨t.band.castSucc, t.prefixValues⟩ : PacketLabel m)) ∈
      (polyTransitionClosure A p W).labels :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, parent,
    Finset.mem_image.mpr ⟨β, polyTransitionSource_parent_mem A t.sign p t.band
      t.prefixValues t.budget hq hβ, rfl⟩⟩)

/-- Each retained child source of a sub-expression is an actual use on
the selected transition's fringe. -/
theorem source_child_prefixes (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget) :
    ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms,
      ∀ (β : Space (t.band.val + 1)), β ∈ polyRawSourcePrefixes A t.sign q
        (⟨t.band.val + 1, by omega⟩ : Fin (m + 1)) (Fin.snoc α c) →
      (⟨t.sign, ⟨(⟨t.band.val + 1, by omega⟩ : Fin (m + 1)), β⟩, none, t.band, .fringe⟩ :
        PacketDomainUse m) ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).domainUses :=
  fun c hc β hβ => source_child_fringe_use A p W t ht q α M hq c hc β hβ

/-- Each input transition reached through the expression is requested from
all prepared input evaluations. -/
theorem source_input_transition_mem (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (e : Fin s) (α : Space t.band.val) (M : ℝ)
    (hq : (.input e, α, M) ∈ polyTransitionSources A t.sign p t.band
      t.prefixValues t.budget) :
    (⟨t.sign, t.band, α, M⟩ : TransitionRequest m) ∈
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).transitions := by
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨t, ht, List.mem_flatMap.mpr ?_⟩
  exact ⟨(.input e, α, M), hq, List.mem_singleton_self _⟩

/-- Source labels and domain coverage identify the polynomial raw jet. -/
theorem polyEvalOfBase_raw_jet_eq_scoped (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hα : ∀ β ∈ polyRawSourcePrefixes A sign p j.castSucc α,
      (sign, ⟨j.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (polyOperandBand A evalMap p W Q_base hMO E_base sign j))
    (hzD : z ∈ (polyEvalOfBase A evalMap p hMO E_base).domain sign ⟨j.castSucc, α⟩) :
    (((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).evaluateOverlay
      hMO E_base).raw sign ⟨j.castSucc, α⟩).jet word z =
      (polySubBandScopedEval A evalMap p W Q_base hMO E_base sign j p α hα).jet word z := by
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let S := W
  let R_src := polyOrdinarySourceRequest A p (polyTransitionClosure A p S)
  let P_prep := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_poly := M.evaluateOverlay hMO E_base
  let D_room := (polyOperandBand A evalMap p W Q_base hMO E_base sign j)
  let L := E_base.lift sign j
  let P : Space j.val → Prop := fun β => (sign, ⟨j.castSucc, β⟩) ∈ R_src.labels
  let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
      LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room T_base.input :=
    fun e β hβ =>
      let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
      liftedEvaluation_restrict (E_e.raw sign ⟨j.castSucc, β⟩)
        (polyOperandBand_subset A evalMap p W Q_base hMO E_base sign j e β hβ)
  have hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
    intro e β hβ
    let E_e := (evalMap e).evaluateOverlay ((P_prep.source e).trans hMO) E_base
    change (E_e.raw sign ⟨j.castSucc, β⟩).lift = E_base.lift sign j
    rw [E_e.raw_lift sign j β]
    exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P_prep.source e).trans hMO) E_base) sign) j
  let E_scoped := polyRawScopedEval A sign j.castSucc T_base D_room L P E_in hL p α hα
  have hfun : (polyOrdinaryTerminalCore A p).raw sign ⟨j.castSucc, α⟩ =
      (polyRawFamily A p).raw sign ⟨j.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p sign ⟨j.castSucc, α⟩ (Nat.ne_of_lt j.isLt)
  have hElift : (E_poly.raw sign ⟨j.castSucc, α⟩).lift = E_scoped.1.lift := by
    rw [E_scoped.2, E_poly.raw_lift sign j α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E_base) sign) j
  have hz_poly : z ∈ E_poly.domain sign ⟨j.castSucc, α⟩ :=
    hzD
  exact liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α⟩) E_scoped.1
    hElift rfl z hz_poly hz word

/-- The selected output's child jet agrees with the evaluation on the
common incoming fringe of its native operands. -/
private theorem polyEvalOfBase_child_jet_eq_scoped (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
    (hMO : (polyPrepReq A evalMap p W).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (h : t.band.val + 1 < m) (α : Space (t.band.val + 1))
    (source : ∀ β ∈ polyRawSourcePrefixes A t.sign p (⟨t.band.val + 1, h⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t h β)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ polyOperandFringe A evalMap p W Q hMO E t.sign t.band)
    (domain : z ∈ (polyEvalOfBase A evalMap p hMO E).domain
      t.sign ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, α⟩) :
    ((polyEvalOfBase A evalMap p hMO E).raw
      t.sign ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, α⟩).jet word z =
    (polySubFringeScopedEval A evalMap p W Q hMO E t h p α source).jet word z := by
  let next : Fin m := ⟨t.band.val + 1, h⟩
  let M := polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p
  let Eout := polyEvalOfBase A evalMap p hMO E
  let Efringe := polySubFringeScopedEval A evalMap p W Q hMO E t h p α source
  have raw : (polyOrdinaryTerminalCore A p).raw t.sign ⟨next.castSucc, α⟩ =
      (polyRawFamily A p).raw t.sign ⟨next.castSucc, α⟩ :=
    polyOrdinaryTerminalRaw_nonterminal A p t.sign ⟨next.castSucc, α⟩ (Nat.ne_of_lt next.isLt)
  have lift : (Eout.raw t.sign ⟨next.castSucc, α⟩).lift = Efringe.lift := by
    rw [polySubFringeScopedEval_lift, Eout.raw_lift t.sign next α]
    exact congrFun (congrFun (M.evaluateOverlay_lift hMO E) t.sign) next
  exact liftedEvaluation_jet_agree_fun raw (Eout.raw t.sign ⟨next.castSucc, α⟩) Efringe
    lift rfl z domain hz word

/-- The polynomial transition at a nonterminal band is the source remainder.
Source: 04-calculus.tex:291–313. -/
theorem polyNonterminalTransitionRemainderJet_eq_source (A : PacketTuple C s)
    (evalMap : ∀ e, LooseEvaluationMap C (A.core e))
    (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
    (hMO : (polyPrepReq A evalMap p W).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ W.transitions) (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    transitionRemainderJet (polyEvalOfBase A evalMap p hMO E) t
      (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
        t.prefixValues t.budget).terms word z =
      polySubNonterminalTransitionRemainderJet A evalMap p W Q hMO E t h p
        (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
          t.prefixValues t.budget).terms
        (source_parent_prefixes A p W t ht p t.prefixValues t.budget
          (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget))
        (source_child_prefixes A p W t ht p t.prefixValues t.budget
          (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget)) word z := by
  unfold transitionRemainderJet polySubNonterminalTransitionRemainderJet
  rw [polyEvalOfBase_raw_jet_eq_scoped A evalMap p W Q hMO E
    t.sign t.band t.prefixValues
    (source_parent_prefixes A p W t ht p t.prefixValues t.budget
      (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget)) word
    (polyOperandBand_mem A evalMap p W Q hMO E t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) reads)
    (polyEvalOfBase_parent_domain A evalMap p hMO E ht (BandRoom.fringe_subset_belowSide _ hz) reads)]
  rw [← Finset.sum_attach (sourcePrefixTruncation (polyRawFamily A p).tree
    t.sign t.band t.prefixValues t.budget).terms]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply list_sum_congr
  intro qp _
  rw [show PacketLabel.child t.band t.prefixValues c.1 =
    ⟨(⟨t.band.val + 1, h⟩ : Fin m).castSucc, Fin.snoc t.prefixValues c.1⟩ from rfl]
  rw [polyEvalOfBase_child_jet_eq_scoped A evalMap p W Q hMO E
    t h (Fin.snoc t.prefixValues c.1) _ qp.2
    (polyOperandFringe_mem A evalMap p W Q hMO E t.sign t.band hz reads)
    (polyEvalOfBase_child_domain A evalMap p hMO E ht c.2 hz reads)]
  rfl

/-- The polynomial transition at the last band is the source remainder.
Source: 04-calculus.tex:291–313. -/
theorem polyTerminalTransitionRemainderJet_eq_source (A : PacketTuple C s)
    (evalMap : ∀ e, LooseEvaluationMap C (A.core e))
    (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
    (hMO : (polyPrepReq A evalMap p W).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (ht : t ∈ W.transitions) (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    transitionRemainderJet (polyEvalOfBase A evalMap p hMO E) t
      (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
        t.prefixValues t.budget).terms word z =
      polySubTerminalTransitionRemainderJet A evalMap p W Q hMO E t hlast p
        (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
          t.prefixValues t.budget).terms
        (source_parent_prefixes A p W t ht p t.prefixValues t.budget
          (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget)) word z := by
  unfold transitionRemainderJet polySubTerminalTransitionRemainderJet
  rw [polyEvalOfBase_raw_jet_eq_scoped A evalMap p W Q hMO E
    t.sign t.band t.prefixValues
    (source_parent_prefixes A p W t ht p t.prefixValues t.budget
      (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget)) word
    (polyOperandBand_mem A evalMap p W Q hMO E t.sign t.band (BandRoom.fringe_subset_belowSide _ hz) reads)
    (polyEvalOfBase_parent_domain A evalMap p hMO E ht (BandRoom.fringe_subset_belowSide _ hz) reads)]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  apply list_sum_congr
  intro qp _
  rw [polyOrdinaryTerminal_leaf_jet_eq A p (polyEvalOfBase A evalMap p hMO E)
    t.sign (PacketLabel.child t.band t.prefixValues c) hlast qp.2
    (polyEvalOfBase_child_domain A evalMap p hMO E ht hc hz reads)]
  rfl
/-- An additive summand inherits its parent's requested source prefixes. -/
theorem sourceAdditive_parent_prefixes {A : PacketTuple C s} {p q : PacketPolynomial s}
    {W : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ W.transitions)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ∀ β ∈ polyRawSourcePrefixes A t.sign q t.band.castSucc t.prefixValues,
      (t.sign, ⟨t.band.castSucc, β⟩) ∈
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).labels :=
  fun β hβ => source_parent_prefixes A p W t ht p t.prefixValues t.budget
    (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget) β
    (hsub.prefixes_subset t.band.castSucc t.prefixValues hβ)

/-- An additive summand inherits the retained child source prefixes. -/
theorem sourceAdditive_child_prefixes {A : PacketTuple C s} {p q : PacketPolynomial s}
    {W : PacketRequest m n k b} {t : TransitionRequest m} (ht : t ∈ W.transitions)
    (h : t.band.val + 1 < m)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ∀ c ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band
      t.prefixValues t.budget).terms,
      ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, h⟩ : Fin m).castSucc
        (Fin.snoc t.prefixValues c),
      PolyFringeOperandRequested A p W t h β :=
  fun c hc β hβ => source_child_prefixes A p W t ht p t.prefixValues t.budget
    (polyTransitionSources_self A p t.sign t.band t.prefixValues t.budget) c
    (sourcePrefixTruncation_terms_subset hsub.children_subset hc) β
    (hsub.prefixes_subset (⟨t.band.val + 1, h⟩ : Fin m).castSucc
      (Fin.snoc t.prefixValues c) hβ)

/-- A retained last-band child lies in the ordinary coefficient domain. -/
theorem source_terminal_child_ordinary_in_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
    (hMO : (polyPrepReq A evalMap p W).Refines Q)
    {T : PacketTest F n b Q}
    (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (hlast : t.band.val + 1 = m) {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).domain) :
    T.ordinary.value z ∈ (polyTerminalCoefficient A p t.sign
      (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
  let S := polyTransitionClosure A p W
  let R_src := polyOrdinarySourceRequest A p S
  let P := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  have hSQ : R_src.Refines Q := P.refines.trans hMO
  rcases hSQ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarger, _⟩
  have hord : T.ordinary.value z ∈ (polyOrdinarySourceRoom A p S).larger :=
    hlarger (T.room_ordinary_range hz).2
  have huses := polyOrdinarySourceRoom_larger_subset_terminal A p S hord
  let u : PacketDomainUse m :=
    { sign := t.sign, label := PacketLabel.child t.band t.prefixValues c,
      backgroundNode := none, owner := t.band, region := .fringe }
  have hu : u ∈ S.domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t, ht, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩⟩)
  have huse := polyTerminalUsesDomain_subset_of_mem A p hu huses
  unfold polyTerminalUseDomain at huse
  dsimp only [u] at huse
  have hlast' : (PacketLabel.child t.band t.prefixValues c).1.val = m := hlast
  rw [dite_eq_left hlast'] at huse
  exact huse

/-- Prepared input evaluations cover each retained polynomial child source. -/
theorem source_child_source_in_domain (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
    (hMO : (polyPrepReq A evalMap p W).Refines Q)
    {T : PacketTest F n b Q} (E : PacketEvaluation C T)
    (e : Fin s) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    {c : ℝ} (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band
      t.prefixValues t.budget).terms)
    {β : Space (PacketLabel.child t.band t.prefixValues c).1.val}
    (hβ : β ∈ polyRawSourcePrefixes A t.sign p
      (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2)
    {z : ℂ} (hz : z ∈ (T.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q hMO E z) :
    z ∈ ((evalMap e).evaluateOverlay
      (((commonSourcePreparation { A with evaluationMap := evalMap }
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
      E).domain t.sign ⟨(PacketLabel.child t.band t.prefixValues c).1, β⟩ := by
  let S := polyTransitionClosure A p W
  let R_src := polyOrdinarySourceRequest A p S
  let P := commonSourcePreparation { A with evaluationMap := evalMap } R_src
  let E_e := (evalMap e).evaluateOverlay ((P.source e).trans hMO) E
  let v : PacketDomainUse m :=
    { sign := t.sign, label := PacketLabel.child t.band t.prefixValues c,
      backgroundNode := none, owner := t.band, region := .fringe }
  have hv : v ∈ S.domainUses :=
    List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨t, ht, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩⟩)
  let u : PacketDomainUse m := { v with label := ⟨v.label.1, β⟩ }
  have hsource : u ∈ polySourceDomainUses A p S.domainUses := by
    apply List.mem_flatMap.mpr
    exact ⟨v, hv, List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, rfl⟩⟩
  have hreq : u ∈ R_src.domainUses :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hsource))
  exact reads e _ _ (Or.inr ⟨u, hreq, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩)


theorem sourceAdditive_input_terminal_child_in_domain {A : PacketTuple C s}
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    {p : PacketPolynomial s}
    {W Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    {t : TransitionRequest m} (ht : t ∈ W.transitions)
    {e : Fin s}
    (hsub : PolySubAdditiveOf A p (.input e) t.sign t.band t.prefixValues)
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q_base hMO E_base z) :
    z ∈ ((evalMap e).evaluateOverlay
      (((commonSourcePreparation { A with evaluationMap := evalMap }
        (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
      E_base).domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
  have hc_p : c ∈ (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band t.prefixValues t.budget).terms :=
    sourcePrefixTruncation_terms_subset hsub.children_subset hc
  have hβ : (PacketLabel.child t.band t.prefixValues c).2 ∈ polyRawSourcePrefixes A t.sign p
      (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2 :=
    hsub.prefixes_subset (PacketLabel.child t.band t.prefixValues c).1
      (PacketLabel.child t.band t.prefixValues c).2
      (Finset.mem_singleton_self _)
  exact source_child_source_in_domain A evalMap p W Q_base hMO E_base
    e t ht hc_p hβ hz reads

theorem sourceAdditive_input_terminal_ordinary_in_domain {A : PacketTuple C s}
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    {p : PacketPolynomial s}
    {W Q_base : PacketRequest m n k b}
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    {t : TransitionRequest m} (ht : t ∈ W.transitions)
    (hlast : t.band.val + 1 = m) {e : Fin s}
    (hsub : PolySubAdditiveOf A p (.input e) t.sign t.band t.prefixValues)
    {c : ℝ}
    (hc : c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms)
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).domain) :
    T_base.ordinary.value z ∈
      ((A.core e).coefficient t.sign
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)).domain := by
  have hc_p : c ∈ (sourcePrefixTruncation (polyRawFamily A p).tree t.sign t.band t.prefixValues t.budget).terms :=
    sourcePrefixTruncation_terms_subset hsub.children_subset hc
  let ν := castLeaf (PacketLabel.child t.band t.prefixValues c) hlast
  have hdom_p := source_terminal_child_ordinary_in_domain A evalMap p W Q_base hMO
    t ht hlast hc_p hz
  exact hsub.domain_subset ν hdom_p

/-- Recursive norm bound for `polySubNonterminalTransitionRemainderJet` over
additive decompositions (`constant`, `input`, `add`, `mul`). -/
theorem polySubNonterminalTransitionRemainderJet_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (h : t.band.val + 1 < m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q_base hMO E_base z)
    {B : ℝ}
    (h_in : ∀ e : Fin s, p.UsesInput e →
      ‖transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms
        word z‖ ≤ B)
    (h_mul : ∀ f g : PacketPolynomial s,
      (hsub : PolySubAdditiveOf A p (.mul f g) t.sign t.band t.prefixValues) →
      ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
        (.mul f g)
        (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree t.sign t.band t.prefixValues t.budget).terms
        (sourceAdditive_parent_prefixes ht hsub) (sourceAdditive_child_prefixes ht h hsub) word z‖ ≤ B)
    (q : PacketPolynomial s)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
      q
      (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band t.prefixValues t.budget).terms
      (sourceAdditive_parent_prefixes ht hsub) (sourceAdditive_child_prefixes ht h hsub) word z‖ ≤
      (polyAddTermCount q : ℝ) * B := by
  induction q with
  | constant c =>
    rw [polySubNonterminalTransitionRemainderJet_constant_eq_zero, norm_zero]
    simp [polyAddTermCount]
  | input e =>
    rw [polySubNonterminalTransitionRemainderJet_input_eq A evalMap p W Q_base hMO E_base
      t h e (sourceAdditive_parent_prefixes ht hsub) (sourceAdditive_child_prefixes ht h hsub) word hz.1]
    simpa [polyAddTermCount] using h_in e (hsub.uses_subset e rfl)
  | add f g ih_f ih_g =>
    rw [polySubNonterminalTransitionRemainderJet_add_eq A evalMap p W Q_base hMO E_base
      t h f g (sourceAdditive_parent_prefixes ht hsub) (sourceAdditive_child_prefixes ht h hsub) word
      (polyOperandFringe_mem A evalMap p W Q_base hMO E_base t.sign t.band hz reads)]
    have hf := ih_f hsub.add_left
    have hg := ih_g hsub.add_right
    calc
      ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
          f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
          (sourceAdditive_parent_prefixes ht hsub.add_left) (sourceAdditive_child_prefixes ht h hsub.add_left) word z +
        polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
          g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
          (sourceAdditive_parent_prefixes ht hsub.add_right) (sourceAdditive_child_prefixes ht h hsub.add_right) word z‖
        ≤ ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
            f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
            (sourceAdditive_parent_prefixes ht hsub.add_left) (sourceAdditive_child_prefixes ht h hsub.add_left) word z‖ +
          ‖polySubNonterminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t h
            g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
            (sourceAdditive_parent_prefixes ht hsub.add_right) (sourceAdditive_child_prefixes ht h hsub.add_right) word z‖ :=
          norm_add_le _ _
      _ ≤ (polyAddTermCount f : ℝ) * B + (polyAddTermCount g : ℝ) * B := add_le_add hf hg
      _ = (polyAddTermCount (.add f g) : ℝ) * B := by
          simp only [polyAddTermCount, Nat.cast_add, add_mul]
  | mul f g =>
    simpa [polyAddTermCount] using h_mul f g hsub

/-- Recursive norm bound for `polySubTerminalTransitionRemainderJet` over
additive decompositions (`constant`, `input`, `add`, `mul`). -/
theorem polySubTerminalTransitionRemainderJet_norm_le (A : PacketTuple C s)
    (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s)
    (W Q_base : PacketRequest m n k b)
    (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare
      W).Refines Q_base)
    {T_base : PacketTest F n b Q_base}
    (E_base : PacketEvaluation C T_base)
    (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (hlast : t.band.val + 1 = m)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T_base.geometry.room t.sign t.band).fringe)
    (reads : PolyOperandReadsAt A evalMap p W Q_base hMO E_base z)
    {B : ℝ}
    (h_in : ∀ e : Fin s, p.UsesInput e →
      ‖transitionRemainderJet
        ((evalMap e).evaluateOverlay
          (((commonSourcePreparation { A with evaluationMap := evalMap }
            (polyOrdinarySourceRequest A p (polyTransitionClosure A p W))).source e).trans hMO)
          E_base)
        t (sourcePrefixTruncation (A.core e).tree t.sign t.band t.prefixValues t.budget).terms
        word z‖ ≤ B)
    (h_mul : ∀ f g : PacketPolynomial s,
      (hsub : PolySubAdditiveOf A p (.mul f g) t.sign t.band t.prefixValues) →
      ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
        (.mul f g)
        (sourcePrefixTruncation (polyRawFamily A (.mul f g)).tree t.sign t.band t.prefixValues t.budget).terms
        (sourceAdditive_parent_prefixes ht hsub) word z‖ ≤ B)
    (q : PacketPolynomial s)
    (hsub : PolySubAdditiveOf A p q t.sign t.band t.prefixValues) :
    ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
      q
      (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band t.prefixValues t.budget).terms
      (sourceAdditive_parent_prefixes ht hsub) word z‖ ≤
      (polyAddTermCount q : ℝ) * B := by
  induction q with
  | constant c =>
    rw [polySubTerminalTransitionRemainderJet_constant_eq_zero, norm_zero]
    simp [polyAddTermCount]
  | input e =>
    rw [polySubTerminalTransitionRemainderJet_input_eq A evalMap p W Q_base hMO E_base
      t hlast e (sourceAdditive_parent_prefixes ht hsub) word hz.1
      (fun c hc => sourceAdditive_input_terminal_child_in_domain evalMap hMO E_base ht hsub hc hz reads)
      (fun c hc => sourceAdditive_input_terminal_ordinary_in_domain evalMap hMO ht hlast hsub hc hz.1)]
    simpa [polyAddTermCount] using h_in e (hsub.uses_subset e rfl)
  | add f g ih_f ih_g =>
    rw [polySubTerminalTransitionRemainderJet_add_eq A evalMap p W Q_base hMO E_base
      t hlast f g (sourceAdditive_parent_prefixes ht hsub) word
      (fun c hc => hsub.domain_subset
        (castLeaf (PacketLabel.child t.band t.prefixValues c) hlast)
        (source_terminal_child_ordinary_in_domain A evalMap p W Q_base hMO
          t ht hlast (sourcePrefixTruncation_terms_subset hsub.children_subset hc) hz.1))]
    have hf := ih_f hsub.add_left
    have hg := ih_g hsub.add_right
    calc
      ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
          f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
          (sourceAdditive_parent_prefixes ht hsub.add_left) word z +
        polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
          g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
          (sourceAdditive_parent_prefixes ht hsub.add_right) word z‖
        ≤ ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
            f (sourcePrefixTruncation (polyRawFamily A f).tree t.sign t.band t.prefixValues t.budget).terms
            (sourceAdditive_parent_prefixes ht hsub.add_left) word z‖ +
          ‖polySubTerminalTransitionRemainderJet A evalMap p W Q_base hMO E_base t hlast
            g (sourcePrefixTruncation (polyRawFamily A g).tree t.sign t.band t.prefixValues t.budget).terms
            (sourceAdditive_parent_prefixes ht hsub.add_right) word z‖ :=
          norm_add_le _ _
      _ ≤ (polyAddTermCount f : ℝ) * B + (polyAddTermCount g : ℝ) * B := add_le_add hf hg
      _ = (polyAddTermCount (.add f g) : ℝ) * B := by
          simp only [polyAddTermCount, Nat.cast_add, add_mul]
  | mul f g =>
    simpa [polyAddTermCount] using h_mul f g hsub

/-- A transition's retained children fit inside the source truncation
when they satisfy its common upper cutoff. -/
theorem truncation_terms_subset_source
    {tree : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P : PrefixTruncation tree sign j α M)
    (hP : ∀ a ∈ P.terms, a < max 0 M + 1) :
    P.terms ⊆ (sourcePrefixTruncation tree sign j α M).terms := by
  intro a ha
  apply ((sourcePrefixTruncation tree sign j α M).exact_terms a).mpr
  exact ⟨((P.exact_terms a).mp ha).1, hP a ha⟩

/-- Every child added to an input truncation has exponent strictly beyond
its requested budget. The finite set therefore has a positive margin. -/
theorem source_extra_budget_lt
    {tree : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M a : ℝ}
    (P : PrefixTruncation tree sign j α M)
    (ha : a ∈ (sourcePrefixTruncation tree sign j α M).terms)
    (hnot : a ∉ P.terms) : M < a := by
  have hchild := ((sourcePrefixTruncation tree sign j α M).exact_terms a).mp ha
  have hcut : P.cutoff ≤ a := le_of_not_gt fun h =>
    hnot ((P.exact_terms a).mpr ⟨hchild.1, h⟩)
  exact P.deeper.trans_le hcut

/-- Adding child exponents multiplies their transition weights, with the full
Leibniz rule for the requested independent jet.
Source: 04-calculus.tex:291–313. -/
theorem transitionWeightJet_add
    {C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C' T)
    (sign : Bool) (j : Fin m) (a c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    transitionWeightJet E sign j (a + c) word z =
      ((wordSplits word).map fun uv =>
        transitionWeightJet E sign j a uv.1 z *
          transitionWeightJet E sign j c uv.2 z).sum := by
  obtain ⟨U, room, _, hzU, htag, hlocal⟩ :=
    bandMonomial_local_coverage E sign j (0 : Space m) z hz
  have hroom : T.input z ∈ room.domain := hlocal z ⟨hzU, hz⟩
  let weight : ℝ → ComplexSpace (n + k) → ℂ :=
    fun d y => Complex.exp (-(d : ℂ) * room.scaleValue j y)
  have hsmooth : ∀ d, ContDiffOn ℝ (⊤ : ℕ∞) (weight d) room.domain :=
    fun d => (contDiffOn_const.mul (room.scale_smooth j)).cexp
  have hdiff : ∀ d u y, y ∈ room.domain →
      DifferentiableAt ℝ (complexIndependentJet u (weight d)) y :=
    fun d => smooth_jets_differentiable _ _ room.domain_open (hsmooth d)
  have hjet : ∀ d u, complexIndependentJet u (weight d) (T.input z) =
      transitionWeightJet E sign j d u z :=
    fun d u => transitionWeightJet_eq_complexIndependentJet E sign j d u hz room hroom htag
  calc
    transitionWeightJet E sign j (a + c) word z =
        complexIndependentJet word (weight (a + c)) (T.input z) := (hjet _ _).symm
    _ = complexIndependentJet word (fun y => weight a y * weight c y) (T.input z) := by
      congr 1
      funext y
      simp only [weight, Complex.ofReal_add, neg_add, add_mul, Complex.exp_add]
    _ = ((wordSplits word).map fun uv =>
        complexIndependentJet uv.1 (weight a) (T.input z) *
          complexIndependentJet uv.2 (weight c) (T.input z)).sum :=
      complexIndependentJet_mul_all_explicit word (weight a) (weight c)
        room.domain room.domain_open (hdiff a) (hdiff c) (T.input z) hroom
    _ = _ := by
      apply list_sum_congr
      intro uv _
      rw [hjet a uv.1, hjet c uv.2]

/-- Formula evaluation depends only on the germs of its atom valuations,
including when the formula contains independent derivatives. -/
theorem packetFormula_eval_eventuallyEq (f : PacketFormula C)
    {v v' : PacketAtom C → ComplexSpace (n + k) → ℂ} {x : ComplexSpace (n + k)}
    (hv : ∀ a ∈ f.atoms, Filter.EventuallyEq (nhds x) (v a) (v' a)) :
    Filter.EventuallyEq (nhds x) (f.eval v) (f.eval v') := by
  induction f with
  | constant c => exact Filter.EventuallyEq.rfl
  | coordinate j => exact Filter.EventuallyEq.rfl
  | atom a => exact hv a (List.mem_singleton_self _)
  | add f g ihf ihg =>
    exact (ihf (fun a ha => hv a (List.mem_append_left _ ha))).add
      (ihg (fun a ha => hv a (List.mem_append_right _ ha)))
  | mul f g ihf ihg =>
    exact (ihf (fun a ha => hv a (List.mem_append_left _ ha))).mul
      (ihg (fun a ha => hv a (List.mem_append_right _ ha)))
  | inv f ih => exact (ih hv).inv
  | exp f ih => exact (ih hv).fun_comp Complex.exp
  | differentiate slot f ih =>
    exact Hilbert16.Blueprint.complexIndependentJet_eventuallyEq (ih hv) [slot]

/-- Two local realizations of the same packet formula have identical
independent jets wherever both are defined. -/
theorem formulaEvaluation_jet_unique {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {f : PacketFormula C} {D D' : Set ℂ}
    (V : FormulaEvaluation E f D) (V' : FormulaEvaluation E f D')
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ D) (hz' : z ∈ D') : V.jet word z = V'.jet word z := by
  obtain ⟨W, v, hW, hx, hv, _, hj⟩ := V.local_formula z hz
  obtain ⟨W', v', hW', hx', hv', _, hj'⟩ := V'.local_formula z hz'
  have hatoms : ∀ a ∈ f.atoms,
      Filter.EventuallyEq (nhds (T.input z)) (v a) (v' a) := by
    intro a ha
    obtain ⟨r, hr, hdom, heq⟩ := hv a ha
    obtain ⟨r', hr', hdom', heq'⟩ := hv' a ha
    have hoverlap := a.function.overlap r r' (hr.trans hr'.symm)
    filter_upwards [(hW.inter hW').mem_nhds ⟨hx, hx'⟩] with y hy
    exact (heq hy.1).trans ((hoverlap ⟨hdom hy.1, hdom' hy.2⟩).trans
      (heq' hy.2).symm)
  rw [hj word, hj' word]
  exact (Hilbert16.Blueprint.complexIndependentJet_eventuallyEq
    (packetFormula_eval_eventuallyEq f hatoms) word).self_of_nhds

/-- Every local realization of a transition formula has the explicit
weighted-child remainder jets. Source: 04-calculus.tex:291–309. -/
theorem transitionFormula_jet_eq_on {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (t : TransitionRequest m) (terms : Finset ℝ)
    {D : Set ℂ} (hD : D ⊆ (T.geometry.room t.sign t.band).fringe)
    (V : FormulaEvaluation E
      (PacketFormula.transition t.sign t.band t.prefixValues terms.toList)
      D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ D) :
    V.jet word z = transitionRemainderJet E t terms word z := by
  have hparent : D ⊆
      E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ := by
    apply V.atom_domains (.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : ∀ c ∈ terms, D ⊆
      E.domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
    intro c hc
    apply V.atom_domains (.raw t.sign (PacketLabel.child t.band t.prefixValues c))
    change _ ∈ [_] ++ ([] ++ (PacketFormula.sum _).atoms)
    apply List.mem_append_right
    apply List.mem_append_right
    apply (formula_sum_atoms _ _).mpr
    exact ⟨_, List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩,
      by simp [PacketFormula.atoms]⟩
  exact formulaEvaluation_jet_unique V
    (transitionFormulaEvaluationOn E t terms hD hparent hchild) word hz hz

/-- The formula identity on a full fringe when all its representatives
are given there. Source: 04-calculus.tex:101–109,291–309. -/
theorem transitionFormula_jet_eq {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T}
    (t : TransitionRequest m) (terms : Finset ℝ)
    (V : FormulaEvaluation E
      (PacketFormula.transition t.sign t.band t.prefixValues terms.toList)
      (T.geometry.room t.sign t.band).fringe)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room t.sign t.band).fringe) :
    V.jet word z = transitionRemainderJet E t terms word z :=
  transitionFormula_jet_eq_on t terms Set.Subset.rfl V word hz

/-- A uniform transition estimate bounds the explicit remainder, independently
of the local representatives chosen for its formula evaluation. -/
theorem uniformTransition_remainder_estimate {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hr : (A.test i).InWindow H z.re) :
    ‖transitionRemainderJet (E i) t U.truncation.terms word z‖ ≤
      K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  have he := U.estimate i word hw z ⟨hz, hr⟩
  rwa [transitionFormula_jet_eq_on t U.truncation.terms (fun _ hz => hz.1)
    (U.evaluation i) word ⟨hz, hr⟩] at he

/-- Replacing a truncation by a larger one subtracts exactly the added child
terms, with their full independent Leibniz expansions. -/
theorem transitionRemainderJet_enlarge {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) {terms terms' : Finset ℝ} (hterms : terms ⊆ terms')
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet E t terms' word z =
      transitionRemainderJet E t terms word z -
        ∑ c ∈ terms' \ terms,
          ((wordSplits word).map fun qp =>
            transitionWeightJet E t.sign t.band c qp.1 z *
              (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum := by
  classical
  have hs := Finset.sum_sdiff hterms (f := fun c =>
    ((wordSplits word).map fun qp =>
      transitionWeightJet E t.sign t.band c qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum)
  unfold transitionRemainderJet
  rw [← hs]
  ring

/-- The source-truncation remainder is bounded by the supplied remainder
and the finitely many additional weighted child jets. -/
theorem uniformTransition_source_remainder_norm_le
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hr : (A.test i).InWindow H z.re) :
    ‖transitionRemainderJet (E i) t
        (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
      K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        ∑ c ∈ (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms \
            U.truncation.terms,
          ‖((wordSplits word).map fun qp =>
            transitionWeightJet (E i) t.sign t.band c qp.1 z *
              ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum‖ := by
  rw [transitionRemainderJet_enlarge (E i) t
    (truncation_terms_subset_source U.truncation U.truncation_terms) word z]
  exact (norm_sub_le _ _).trans (add_le_add
    (uniformTransition_remainder_estimate U i word hw hz hr) (norm_sum_le _ _))

/-- A common exponential bound for the added children gives a bound for the
source truncation at the original transition budget. -/
theorem uniformTransition_source_remainder_estimate
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K B : ℝ}
    (U : UniformTransition A E t H K) (i : ι)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room t.sign t.band).fringe)
    (hr : (A.test i).InWindow H z.re)
    (hextra : ∀ c ∈
        (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms \
          U.truncation.terms,
      ‖((wordSplits word).map fun qp =>
        transitionWeightJet (E i) t.sign t.band c qp.1 z *
          ((E i).raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum‖ ≤
        B * Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖transitionRemainderJet (E i) t
        (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms word z‖ ≤
      (K + (((sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms \
          U.truncation.terms).card : ℝ) * B) *
        Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  refine (uniformTransition_source_remainder_norm_le U i word hw hz hr).trans ?_
  calc
    _ ≤ K * Real.exp (-t.budget *
          (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        ∑ _c ∈ (sourcePrefixTruncation C.tree t.sign t.band t.prefixValues t.budget).terms \
            U.truncation.terms,
          B * Real.exp (-t.budget *
            (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
      add_le_add le_rfl (Finset.sum_le_sum hextra)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- The polynomial side demand includes the side demand of each prepared
input map. -/
theorem input_sideNeed_le (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) (K : ℝ)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (e : Fin s) :
    (A.evaluationMap e).sideNeed
      (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)) K ≤
      (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).minimumSideWeight :=
  polyInput_sideNeed_le A p R K hside e

/-- Input bounds on the common prepared source request, transported from the
given base family. Source: 04-calculus.tex:101–109,291–309. -/
def inputBoundsOfBase (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight) (e : Fin s) :=
  let R_src := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)
  let P := commonSourcePreparation A R_src
  ((A.evaluationMap e).boundsOfBase ι R_src Q ((P.source e).trans hsrc)
    A_base E_base K B_base (PacketLabelGrowth.of_refines (P.source e) hG)
    (input_sideNeed_le A p R K hside e)).choose

/-- The input transition produced by the bounds transport controls the
explicit remainder of the weakened input evaluation at a derivative word
requested from that input. Source: 04-calculus.tex:49–53,291–309. -/
theorem input_transition_remainder_estimate
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight)
    (e : Fin s) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (α : Space t.band.val) (M : ℝ)
    (hq : (.input e, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ Q.derivatives)
    (hwsrc : word ∈ (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R)).derivatives)
    {z : ℂ} (hz : z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe)
    (hr : (A_base.test i).InWindow
      (inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e).threshold z.re) :
    let Bin := inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e
    let t_in : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
    let U := Bin.transition t_in (source_input_transition_mem A.toPacketTuple p R t ht e α M hq)
    ‖transitionRemainderJet
      ((A.evaluationMap e).evaluateOverlay
        (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
          (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc) (E_base i))
      t_in U.truncation.terms word z‖ ≤
      Bin.constant * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  dsimp only
  exact uniformTransition_remainder_estimate
    ((inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e).transition
      ⟨t.sign, t.band, α, M⟩ (source_input_transition_mem A.toPacketTuple p R t ht e α M hq))
    i word hwsrc (by
      let S := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)
      let h := PacketRequest.overlay_refines_right ((commonSourcePreparation A S).refines.trans hsrc)
      change z ∈ (((A_base.test i).weaken h).geometry.room t.sign t.band).fringe
      rw [(A_base.test i).weaken_room_of_backstep h rfl]
      exact hz) hr

/-- At the input source truncation the transported estimate has precisely a
finite added-child error. Every exponent of this error exceeds the input
budget by `source_extra_budget_lt`. The derivative word is requested from
the same input source. Source: 04-calculus.tex:49–53,291–309. -/
theorem input_source_remainder_norm_le
    (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (hsrc : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    {ι : Type} (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    (hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (hside : polySideNeed A p R K ≤ R.minimumSideWeight)
    (e : Fin s) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (α : Space t.band.val) (M : ℝ)
    (hq : (.input e, α, M) ∈ polyTransitionSources A.toPacketTuple t.sign p t.band
      t.prefixValues t.budget)
    (i : ι) (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ Q.derivatives)
    (hwsrc : word ∈ (polyOrdinarySourceRequest A.toPacketTuple p
      (polyTransitionClosure A.toPacketTuple p R)).derivatives)
    {z : ℂ} (hz : z ∈ ((A_base.test i).geometry.room t.sign t.band).fringe)
    (hr : (A_base.test i).InWindow
      (inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e).threshold z.re) :
    let Bin := inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e
    let t_in : TransitionRequest m := ⟨t.sign, t.band, α, M⟩
    let U := Bin.transition t_in (source_input_transition_mem A.toPacketTuple p R t ht e α M hq)
    let Ein := (A.evaluationMap e).evaluateOverlay
      (((commonSourcePreparation A (polyOrdinarySourceRequest A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R))).source e).trans hsrc) (E_base i)
    ‖transitionRemainderJet Ein t_in
      (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms word z‖ ≤
      Bin.constant * Real.exp (-M *
        (((A_base.test i).geometry.determination t.sign t.band).scale t.band z).re) +
        ∑ c ∈ (sourcePrefixTruncation (A.core e).tree t.sign t.band α M).terms \
            U.truncation.terms,
          ‖((wordSplits word).map fun qp =>
            transitionWeightJet Ein t.sign t.band c qp.1 z *
              (Ein.raw t.sign (PacketLabel.child t.band α c)).jet qp.2 z).sum‖ := by
  dsimp only
  exact uniformTransition_source_remainder_norm_le
    ((inputBoundsOfBase A p hsrc A_base E_base B_base K hG hside e).transition
      ⟨t.sign, t.band, α, M⟩ (source_input_transition_mem A.toPacketTuple p R t ht e α M hq))
    i word hwsrc (by
      let S := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)
      let h := PacketRequest.overlay_refines_right ((commonSourcePreparation A S).refines.trans hsrc)
      change z ∈ (((A_base.test i).weaken h).geometry.room t.sign t.band).fringe
      rw [(A_base.test i).weaken_room_of_backstep h rfl]
      exact hz) hr

/-- The polynomial factor accompanying the exponential of a transition
weight after taking independent derivatives. -/
def transitionWeightJetFactor (F : FlagSignature m k) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (c B V : ℝ) : ℝ :=
  (word.length.factorial : ℝ) *
    (max 1 ((2 : ℝ) ^ word.length * |c| *
      (scaleJetConst F word.length * B * V) ^
        ((2 * (word.length + 1)) ^ (m - j.val)))) ^ word.length

theorem transitionWeightJetFactor_nonneg (F : FlagSignature m k) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (c B V : ℝ) :
    0 ≤ transitionWeightJetFactor F j word c B V := by
  unfold transitionWeightJetFactor
  positivity

/-- A differentiated transition weight keeps its exact exponential factor;
only a polynomial in retained scale values is lost. Background jets are
bounded only for the sublists of the requested word.
Source: 04-calculus.tex:301–309,356–367. -/
theorem transitionWeightJet_norm_le {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (sign : Bool) (j : Fin m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) {B V : ℝ}
    (hB : 1 ≤ B) (hV : 1 ≤ V) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain)
    (hbg : ∀ l : Fin m, j ≤ l → ∀ u, u.Sublist word →
      ‖(E.background sign j l).jet u z‖ ≤ B)
    (hscale : ∀ l : Fin m, j ≤ l →
      ‖(T.geometry.determination sign j).scale l z‖ ≤ V) :
    ‖transitionWeightJet E sign j c word z‖ ≤
      transitionWeightJetFactor F j word c B V *
        Real.exp (-c * ((T.geometry.determination sign j).scale j z).re) := by
  obtain ⟨room, hx, htag, hlog, hbgval⟩ := exists_band_room E sign j hz
  have hvalues := (room_matches_determination E sign j room hz hlog hbgval).1
  have hbackground : ∀ l : Fin m, j ≤ l →
      SubJetBound ((C.background sign j l).value (room.background l)) (T.input z) word B := by
    intro l hl u hu
    have heq := (evaluation_jet_at_representative (E.background sign j l) hz
      ⟨room.background l, ((room.mem_domain _).mp hx).2 l,
        (room.background_lift l).trans (htag.trans (E.background_lift sign j l).symm)⟩ u).symm
    rw [heq]
    exact hbg l hl u hu
  have hs := currentRoom_scale_subJetBound room hx word hB hV j hbackground
    (fun l hl => (hvalues l).symm ▸ hscale l hl) j le_rfl
  let L := (scaleJetConst F word.length * B * V) ^
    ((2 * (word.length + 1)) ^ (m - j.val))
  let D := max 1 ((2 : ℝ) ^ word.length * |c| * L)
  have hsc : SubJetBound (room.scaleValue j) (T.input z) word L := hs
  have hm := subJetBound_const_mul room.domain_open (room.scale_smooth j) hx (-(c : ℂ)) hsc
  have hm' : SubJetBound (fun y => -(c : ℂ) * room.scaleValue j y)
      (T.input z) word D := by
    apply hm.mono
    simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs] using le_max_right 1
      ((2 : ℝ) ^ word.length * |c| * L)
  have hb := subJetBound_exp room.domain_open
    (contDiffOn_const.mul (room.scale_smooth j)) hx (le_max_left _ _) hm'
  have h := hb word (List.Sublist.refl word)
  rw [transitionWeightJet_eq_complexIndependentJet E sign j c word hz room hx htag] at h
  have he : ‖Complex.exp (-(c : ℂ) * room.scaleValue j (T.input z))‖ =
      Real.exp (-c * ((T.geometry.determination sign j).scale j z).re) := by
    rw [hvalues j, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
  rw [he] at h
  exact h

/-- One bound on the background jets controls every requested weight jet
through its explicit polynomial factor on the base family. -/
theorem transitionWeightJet_family_norm_le
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B_base : DifferentiatedPacketBounds A E) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
      (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
      ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
      B_base.threshold.Ready (A.test i).path z.re →
      ‖transitionWeightJet (E i) sign j c word z‖ ≤
        transitionWeightJetFactor F j word c B
          (1 + ∑ l ∈ Finset.univ.filter (j ≤ ·),
            ‖((A.test i).geometry.determination sign j).scale l z‖) *
          Real.exp (-c * (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨Kbg, hbg⟩ := B_base.background_jets
  refine ⟨max 1 Kbg, le_max_left _ _, ?_⟩
  intro i sign j c word hw z hz hr
  have hsum : 0 ≤ ∑ l ∈ Finset.univ.filter (j ≤ ·),
      ‖((A.test i).geometry.determination sign j).scale l z‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  apply transitionWeightJet_norm_le (E i) sign j c word (le_max_left _ _) (by linarith) hz.1
  · intro l _ u hu
    exact (hbg i sign j l u (R.derivatives_sublist word hw u hu) z hz hr).trans
      (le_max_right _ _)
  · intro l hl
    have h := Finset.single_le_sum
      (f := fun l => ‖((A.test i).geometry.determination sign j).scale l z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
    linarith

/-- The finite set of added source children has a common strictly positive
margin beyond its input transition budget. -/
theorem source_extra_uniform_margin
    {tree : PacketTree m n b} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    (P : PrefixTruncation tree sign j α M) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈
      (sourcePrefixTruncation tree sign j α M).terms \ P.terms, M + 3 * η ≤ a := by
  classical
  have hfinite : ∀ S : Finset ℝ, (∀ a ∈ S, M < a) →
      ∃ η : ℝ, 0 < η ∧ ∀ a ∈ S, M + 3 * η ≤ a := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by norm_num, by simp⟩
    | insert a S ha ih =>
      intro hS
      obtain ⟨η, hη, hbound⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx))
      have hMa := hS a (Finset.mem_insert_self _ _)
      refine ⟨min η ((a - M) / 3), lt_min hη (by linarith), ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hx
      · subst x
        linarith [min_le_right η ((a - M) / 3)]
      · linarith [hbound x hx, min_le_left η ((a - M) / 3)]
  apply hfinite
  intro a ha
  obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
  exact source_extra_budget_lt P ha hnot

/-- A positive exponent margin pays for small exponential losses in the
weight jets and the child jets, for every Leibniz split of a word. -/
theorem weighted_child_jet_norm_le {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T)
    (t : TransitionRequest m) (c : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    {η Kw Kc : ℝ} (hKw : 0 ≤ Kw) (hKc : 0 ≤ Kc)
    (hscale : 0 ≤ ((T.geometry.determination t.sign t.band).scale t.band z).re)
    (hmargin : t.budget + 2 * η ≤ c)
    (hweight : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E t.sign t.band c qp.1 z‖ ≤
        Kw * Real.exp (-(c - η) *
          ((T.geometry.determination t.sign t.band).scale t.band z).re))
    (hchild : ∀ qp ∈ wordSplits word,
      ‖(E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z‖ ≤
        Kc * Real.exp (η *
          ((T.geometry.determination t.sign t.band).scale t.band z).re)) :
    ‖((wordSplits word).map fun qp =>
      transitionWeightJet E t.sign t.band c qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z).sum‖ ≤
      ((2 : ℝ) ^ word.length * Kw * Kc) *
        Real.exp (-t.budget *
          ((T.geometry.determination t.sign t.band).scale t.band z).re) := by
  let S := ((T.geometry.determination t.sign t.band).scale t.band z).re
  have hterm : ∀ qp ∈ wordSplits word,
      ‖transitionWeightJet E t.sign t.band c qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z‖ ≤
      Kw * Kc * Real.exp (-t.budget * S) := by
    intro qp hqp
    rw [norm_mul]
    calc
      _ ≤ (Kw * Real.exp (-(c - η) * S)) * (Kc * Real.exp (η * S)) :=
        mul_le_mul (hweight qp hqp) (hchild qp hqp) (norm_nonneg _)
          (mul_nonneg hKw (Real.exp_nonneg _))
      _ = Kw * Kc * Real.exp ((-c + 2 * η) * S) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Kw * Kc * Real.exp (-t.budget * S) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith) hscale)) (mul_nonneg hKw hKc)
  refine (norm_list_sum_le_map _ _).trans ?_
  have h := list_sum_le_length_mul
    ((wordSplits word).map fun qp =>
      ‖transitionWeightJet E t.sign t.band c qp.1 z *
        (E.raw t.sign (PacketLabel.child t.band t.prefixValues c)).jet qp.2 z‖)
    (Kw * Kc * Real.exp (-t.budget * S)) (by
      intro x hx
      obtain ⟨qp, hqp, rfl⟩ := List.mem_map.mp hx
      exact hterm qp hqp)
  simpa only [List.length_map, wordSplits_card, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    using h


/-- Below a side, an arbitrarily small multiple of the current scale pays
for any fixed linear loss in the reference logarithm, after a logarithm
threshold. Source: 04-calculus.tex:301–309,356–367. -/
theorem belowSide_reference_loss_le {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).belowSide) {c L η : ℝ}
    (hc : G.constant ≤ c) (hη : 0 ≤ η)
    (hf : 5040 * c * L ≤ η * P.referenceLog j z.re) :
    L * P.referenceLog j z.re ≤ η * ((G.determination sign j).scale j z).re := by
  have hdom := hz.1
  have hbuf := G.inward_buffer sign j z hdom hz.2
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
      ((G.determination sign j).scale i z).re :=
    Finset.sum_nonneg fun i hi =>
      (G.scale_re_positive (le_of_lt (Finset.mem_filter.mp hi).2) hdom).le
  have hW := mul_nonneg G.sideWeight_positive.le hsum
  let f := P.referenceLog j z.re
  have hf1 : 1 < f := G.reference_positive sign j j z.re hdom.1
  have hf0 : 0 < f := lt_trans zero_lt_one hf1
  have hc0 := G.constant_positive
  have hcpos : 0 < c := hc0.trans_le hc
  have hrpow : Real.rpow f (G.sidePower + 1) ≤ f ^ 5 := by
    rw [← Real.rpow_natCast f 5]
    apply Real.rpow_le_rpow_of_exponent_le hf1.le
    norm_num only [Nat.cast_ofNat]
    linarith [G.sidePower_upper]
  have hrpow_pos := Real.rpow_pos_of_pos hf0 (G.sidePower + 1)
  have hmain : Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) ≤
      ((G.determination sign j).scale j z).re := by
    change P.scale j z.re / _ ≤ _
    linarith
  have hexp7 : f ^ 7 / 5040 ≤ Real.exp f := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp f hf0.le 7
  have hlow : f ^ 2 / (5040 * c) ≤ ((G.determination sign j).scale j z).re := by
    calc f ^ 2 / (5040 * c) = (f ^ 7 / 5040) / (c * f ^ 5) := by
          field_simp
          <;> ring
      _ ≤ Real.exp f / (c * f ^ 5) :=
        div_le_div_of_nonneg_right hexp7 (by positivity)
      _ ≤ Real.exp f / (G.constant * Real.rpow f (G.sidePower + 1)) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos hc0 hrpow_pos)
          (mul_le_mul hc hrpow hrpow_pos.le hcpos.le)
      _ ≤ _ := hmain
  have hfirst : L * f ≤ η * (f ^ 2 / (5040 * c)) := by
    calc L * f = (5040 * c * L * f) / (5040 * c) := by field_simp
      _ ≤ (η * f * f) / (5040 * c) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf hf0.le) (by positivity)
      _ = _ := by ring
  exact hfirst.trans (mul_le_mul_of_nonneg_left hlow hη)

/-- A polynomial weight factor at an exponentially bounded scale loses only
an exponential in the reference logarithm. -/
theorem transitionWeightJetFactor_exp_le (F : FlagSignature m k) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (c B D V f : ℝ)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hV : 0 ≤ V) (hf : 0 ≤ f)
    (hVD : V ≤ D * Real.exp f) :
    transitionWeightJetFactor F j word c B V ≤
      transitionWeightJetFactor F j word c B D *
        Real.exp ((((2 * (word.length + 1)) ^ (m - j.val) * word.length : ℕ) : ℝ) * f) := by
  let N := (2 * (word.length + 1)) ^ (m - j.val)
  let a := (2 : ℝ) ^ word.length * |c| * (scaleJetConst F word.length * B * D) ^ N
  have hκ := (one_le_scaleJetConst F word.length).trans' zero_le_one
  have hb : 0 ≤ scaleJetConst F word.length * B := mul_nonneg hκ hB
  have he : 1 ≤ Real.exp ((N : ℝ) * f) := Real.one_le_exp (by positivity)
  have hp : (2 : ℝ) ^ word.length * |c| *
      (scaleJetConst F word.length * B * V) ^ N ≤ a * Real.exp ((N : ℝ) * f) := by
    calc _ ≤ (2 : ℝ) ^ word.length * |c| *
          (scaleJetConst F word.length * B * (D * Real.exp f)) ^ N := by
            gcongr
      _ = a * Real.exp ((N : ℝ) * f) := by
        dsimp [a]
        rw [← mul_assoc, mul_pow, Real.exp_nat_mul]
        ring
  have hmax : max 1 ((2 : ℝ) ^ word.length * |c| *
      (scaleJetConst F word.length * B * V) ^ N) ≤ max 1 a * Real.exp ((N : ℝ) * f) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) he
    · exact hp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
  unfold transitionWeightJetFactor
  change (word.length.factorial : ℝ) * _ ≤ (word.length.factorial : ℝ) * _ * _
  calc _ ≤ (word.length.factorial : ℝ) *
        (max 1 a * Real.exp ((N : ℝ) * f)) ^ word.length := by
          gcongr
    _ = _ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      simp only [Nat.cast_mul]
      change (word.length.factorial : ℝ) * (max 1 a ^ word.length *
          Real.exp ((word.length : ℝ) * ((N : ℝ) * f))) =
        (word.length.factorial : ℝ) * max 1 a ^ word.length *
          Real.exp (((N : ℝ) * (word.length : ℝ)) * f)
      rw [mul_assoc]
      congr 2
      ring

/-- The reference-logarithm threshold that pays for all the scale polynomial
factors of the requested weight jets. -/
def transitionWeightLossThreshold {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (η : ℝ) : RateThreshold m :=
  ⟨(scaleModulusThreshold A).comparisons ++
    R.derivatives.toList.flatMap (fun word => (List.finRange m).map fun j =>
      (RateExpression.logarithm j,
        5040 * A.commonBound *
          (((2 * (word.length + 1)) ^ (m - j.val) * word.length : ℕ) : ℝ) / η))⟩

theorem transitionWeightLossThreshold_expressions
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (η : ℝ) :
    ∀ e ∈ (transitionWeightLossThreshold A η).comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact scaleModulusThreshold_expressions A e he
  · obtain ⟨word, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, he⟩ := A.logarithm_comparisons j
    exact ⟨t, ht, he.symm⟩

/-- Every retained scale has one common exponential bound in the reference
logarithm. The added one in the scale sum is included in the same bound. -/
theorem retained_scale_sum_exp_le {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (hr : (scaleModulusThreshold A).Ready (A.test i).path z.re) :
    1 + ∑ l ∈ Finset.univ.filter (j ≤ ·),
        ‖((A.test i).geometry.determination sign j).scale l z‖ ≤
      ((m : ℝ) + 1) * Real.exp 1 * Real.exp ((A.test i).path.referenceLog j z.re) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (j ≤ ·)
  let f := (A.test i).path.referenceLog j z.re
  have hf : 0 ≤ f := le_trans zero_le_one
    ((A.test i).geometry.reference_positive sign j j z.re hz.1).le
  have he : 1 ≤ Real.exp (f + 1) := Real.one_le_exp (by linarith)
  have hsum : ∑ l ∈ S, ‖((A.test i).geometry.determination sign j).scale l z‖ ≤
      (m : ℝ) * Real.exp (f + 1) := by
    calc _ ≤ ∑ _l ∈ S, Real.exp (f + 1) := by
          apply Finset.sum_le_sum
          intro l hl
          exact scaleModulus_norm_le A i (Finset.mem_filter.mp hl).2 hz ((A.test i).cut_le_re_of_mem_room hz) hr
      _ = (S.card : ℝ) * Real.exp (f + 1) := by simp
      _ ≤ (m : ℝ) * Real.exp (f + 1) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        have hcard : S.card ≤ m := by
          simpa [S] using Finset.card_le_card (Finset.filter_subset (j ≤ ·) Finset.univ)
        exact_mod_cast hcard
  calc _ ≤ 1 + (m : ℝ) * Real.exp (f + 1) := add_le_add le_rfl hsum
    _ ≤ Real.exp (f + 1) + (m : ℝ) * Real.exp (f + 1) := add_le_add he le_rfl
    _ = _ := by rw [Real.exp_add]; ring

/-- With any prescribed positive loss, all requested weight jets retain
exponential decay at rate `c - η`. The prefactor is independent of the
family member and the point. Source: 04-calculus.tex:301–309,356–367. -/
theorem transitionWeightJet_family_small_loss
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B_base : DifferentiatedPacketBounds A E) (η : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (i : ι) (sign : Bool) (j : Fin m) (c : ℝ)
      (word : List (ComplexDerivativeSlot (n + k))), word ∈ R.derivatives →
      ∀ z : ℂ, z ∈ ((A.test i).geometry.room sign j).belowSide →
      B_base.threshold.Ready (A.test i).path z.re →
      (transitionWeightLossThreshold A η).Ready (A.test i).path z.re →
      ‖transitionWeightJet (E i) sign j c word z‖ ≤
        transitionWeightJetFactor F j word c B (((m : ℝ) + 1) * Real.exp 1) *
          Real.exp (-(c - η) *
            (((A.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨B, hB, hweight⟩ := transitionWeightJet_family_norm_le B_base
  refine ⟨B, hB, ?_⟩
  intro i sign j c word hw z hz hb hr
  have hrs : (scaleModulusThreshold A).Ready (A.test i).path z.re :=
    fun e he => hr e (List.mem_append_left _ he)
  let f := (A.test i).path.referenceLog j z.re
  let V := 1 + ∑ l ∈ Finset.univ.filter (j ≤ ·),
    ‖((A.test i).geometry.determination sign j).scale l z‖
  let D := ((m : ℝ) + 1) * Real.exp 1
  let L : ℝ := (((2 * (word.length + 1)) ^ (m - j.val) * word.length : ℕ) : ℝ)
  have hf : 0 ≤ f := le_trans zero_le_one
    ((A.test i).geometry.reference_positive sign j j z.re hz.1.1).le
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hfactor := transitionWeightJetFactor_exp_le F j word c B D V f
    (zero_le_one.trans hB) hD hV hf (retained_scale_sum_exp_le A i sign j hz.1 hrs)
  have hlog : 5040 * A.commonBound * L / η ≤ f := by
    exact hr (.logarithm j, 5040 * A.commonBound * L / η)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨word, by simpa using hw,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩))
  have hlog' : 5040 * A.commonBound * L ≤ η * f := by
    simpa only [mul_comm f η] using (div_le_iff₀ hη).mp hlog
  have hloss := belowSide_reference_loss_le (A.test i).geometry hz (A.geometry_bound i)
    hη.le hlog'
  let S := (((A.test i).geometry.determination sign j).scale j z).re
  calc ‖transitionWeightJet (E i) sign j c word z‖
      ≤ transitionWeightJetFactor F j word c B V * Real.exp (-c * S) :=
        hweight i sign j c word hw z hz hb
    _ ≤ (transitionWeightJetFactor F j word c B D * Real.exp (L * f)) *
        Real.exp (-c * S) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_nonneg _)
    _ = transitionWeightJetFactor F j word c B D * Real.exp (L * f - c * S) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ transitionWeightJetFactor F j word c B D * Real.exp (-(c - η) * S) := by
      apply mul_le_mul_of_nonneg_left _ (transitionWeightJetFactor_nonneg _ _ _ _ _ _)
      apply Real.exp_le_exp.mpr
      change L * f ≤ η * S at hloss
      linarith


/-- The owning fringe lies strictly below the next band's entering good
collar, by the nesting of contours. Source: 02-flags.tex:581–634. -/
theorem fringe_height_lt_next_good {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) :
    signedHeight sign z < (G.room sign ⟨j.val + 1, h⟩).good z.re -
      (G.room sign ⟨j.val + 1, h⟩).collarWidth z.re := by
  have hstart : G.commonStart < z.re := by
    simpa only [G.common_start] using hz.1.1
  have hside := (G.room sign j).side_positive z.re hz.1.1
  have hnested := G.contours_nested sign j h z.re hstart
  exact hz.2.2.trans_lt (by linarith)

/-- A point of the owning fringe is below the next band's side. It is not
on the next band's own fringe. Source: 02-flags.tex:581–634. -/
theorem fringe_subset_next_belowSide {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} (h : j.val + 1 < m) {z : ℂ}
    (hz : z ∈ (G.room sign j).fringe) :
    z ∈ (G.room sign ⟨j.val + 1, h⟩).belowSide ∧
      z ∉ (G.room sign ⟨j.val + 1, h⟩).fringe := by
  have hdom := G.fringe_overlap sign j h hz
  have hheight := fringe_height_lt_next_good G h hz
  have hcollar := (G.room sign ⟨j.val + 1, h⟩).collar_positive z.re hdom.1
  have hside := (G.room sign ⟨j.val + 1, h⟩).side_positive z.re hdom.1
  have hordered := (G.room sign ⟨j.val + 1, h⟩).ordered z.re hdom.1
  refine ⟨⟨hdom, by linarith [hordered.2.1]⟩, ?_⟩
  intro hfringe
  exact (not_lt_of_ge hheight.le) hfringe.2.1

/-- On the preceding band's fringe the available raw growth estimate
retains the next band's entering-exceptional term.
Source: 03-separation.tex:149–172; 04-calculus.tex:301–309. -/
theorem next_raw_jet_on_fringe_norm_le
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : UniformPacketBounds A E) (i : ι) (sign : Bool) (j : Fin m)
    (h : j.val + 1 < m) (α : Space (j.val + 1))
    (hα : (sign, ⟨⟨j.val + 1, by omega⟩, α⟩) ∈ R.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ R.derivatives)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign j).fringe)
    (hr : (A.test i).InWindow B.threshold z.re) :
    ‖((E i).raw sign ⟨⟨j.val + 1, by omega⟩, α⟩).jet word z‖ ≤
      Real.exp (B.constant *
        (((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale
          ⟨j.val + 1, h⟩ z).re +
        B.constant * (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩) := by
  have below := (fringe_subset_next_belowSide (A.test i).geometry h hz).1
  exact norm_le_exp_of_logPlusNorm (B.raw_growth i sign ⟨j.val + 1, h⟩ α word hw z
    ⟨⟨below, hr⟩, Or.inl ⟨⟨j.val + 1, h⟩, α, rfl, hα, below⟩⟩)


/-- The exceptional-speed bound controls the entering exceptional constant
with an explicit loss of the distance from the path anchor.
Source: 02-flags.tex:793–830. -/
theorem enteringExceptional_le_log_speed_anchor {P : FreePath F} (G : AngularGeometry P)
    (sign : Bool) (j : Fin m) (h : 0 < j.val) (u : ℝ)
    (hu : (G.room sign j).start < u) {c : ℝ} (hc : G.constant ≤ c) :
    P.enteringExceptional j ≤ max c
      (Real.log (c * P.rate ⟨j.val - 1, by omega⟩ u) + P.anchor - u) := by
  have hc0 : 0 < c := G.constant_positive.trans_le hc
  have hr : 0 < P.rate ⟨j.val - 1, by omega⟩ u := by
    have hroom : (G.room sign ⟨j.val - 1, by omega⟩).start < u := by
      simpa only [G.common_start] using hu
    exact G.rates_positive sign ⟨j.val - 1, by omega⟩ u hroom
  by_cases hD : P.enteringExceptional j ≤ c
  · exact hD.trans (le_max_left _ _)
  · have hlarge : G.constant < P.enteringExceptional j := hc.trans_lt (lt_of_not_ge hD)
    have hspeed := G.exceptional_large_speed sign j h u hu hlarge
    have hspeed' : Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) ≤
        c * P.rate ⟨j.val - 1, by omega⟩ u := by
      calc _ ≤ P.rate ⟨j.val - 1, by omega⟩ u * G.constant :=
          (div_le_iff₀ G.constant_positive).mp hspeed
        _ ≤ P.rate ⟨j.val - 1, by omega⟩ u * c :=
          mul_le_mul_of_nonneg_left hc hr.le
        _ = _ := mul_comm _ _
    have hexp : Real.exp (P.enteringExceptional j) ≤
        Real.exp (Real.log (c * P.rate ⟨j.val - 1, by omega⟩ u) + P.anchor - u) := by
      calc _ = (Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor)) *
            Real.exp (P.anchor - u) := by
              rw [mul_assoc, ← Real.exp_add]
              simp
        _ ≤ (c * P.rate ⟨j.val - 1, by omega⟩ u) * Real.exp (P.anchor - u) :=
          mul_le_mul_of_nonneg_right hspeed' (Real.exp_nonneg _)
        _ = _ := by
          rw [show Real.log (c * P.rate ⟨j.val - 1, by omega⟩ u) + P.anchor - u =
            Real.log (c * P.rate ⟨j.val - 1, by omega⟩ u) + (P.anchor - u) by ring,
            Real.exp_add, Real.exp_log (mul_pos hc0 hr)]
    exact (Real.exp_le_exp.mp hexp).trans (le_max_right _ _)

end Hilbert16.PacketCalculus.SourceAlgebra
