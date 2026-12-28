import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceOperandFringe
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Nonterminal child evaluation on its parent's fringe

Source: 03-separation.tex:91–147; 04-calculus.tex:95–109,245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The prepared occurrence of a raw prefix on this transition's fringe. -/
abbrev PolyFringeOperandRequested (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (hj : t.band.val + 1 < m)
    (β : Space (t.band.val + 1)) : Prop :=
  (⟨t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩, none, t.band, .fringe⟩ :
    PacketDomainUse m) ∈ (polyOrdinarySourceRequest A p (polyTransitionClosure A p W)).domainUses

/-- The selected sub-expression child has its operands on the actual fringe. -/
theorem source_child_prefixes_on_fringe (A : PacketTuple C s) (p : PacketPolynomial s)
    (W : PacketRequest m n k b) (t : TransitionRequest m) (ht : t ∈ W.transitions)
    (hj : t.band.val + 1 < m) (q : PacketPolynomial s) (α : Space t.band.val) (M : ℝ)
    (hq : (q, α, M) ∈ polyTransitionSources A t.sign p t.band t.prefixValues t.budget)
    (c : ℝ) (hc : c ∈ (sourcePrefixTruncation (polyRawFamily A q).tree t.sign t.band α M).terms)
    (β : Space (t.band.val + 1))
    (hβ : β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc
      (Fin.snoc α c)) : PolyFringeOperandRequested A p W t hj β :=
  source_child_fringe_use A p W t ht q α M hq c hc β hβ

section Child

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (W Q : PacketRequest m n k b)
  (hMO : ((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).prepare W).Refines Q)
  {T : PacketTest F n b Q} (E : PacketEvaluation C T)
  (t : TransitionRequest m) (hj : t.band.val + 1 < m)

/-- The literal next-band input representative is restricted to the common
fringe domain of the actual transition. -/
def polyFringeInputEvaluation (e : Fin s) (β : Space (t.band.val + 1))
    (used : PolyFringeOperandRequested A p W t hj β) :
    LiftedEvaluation ((A.core e).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩)
      (polyOperandFringe A evalMap p W Q hMO E t.sign t.band) T.input :=
  let u : PacketDomainUse m :=
    ⟨t.sign, ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, β⟩, none, t.band, .fringe⟩
  liftedEvaluation_restrict ((polyOperandEvaluation A evalMap p W Q hMO E e).raw t.sign u.label)
    (polyOperandFringe_subset A evalMap p W Q hMO E t.sign t.band e u used
      ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)

theorem polyFringeInputEvaluation_lift (e : Fin s) (β : Space (t.band.val + 1))
    (used : PolyFringeOperandRequested A p W t hj β) :
    (polyFringeInputEvaluation A evalMap p W Q hMO E t hj e β used).lift =
      E.lift t.sign ⟨t.band.val + 1, hj⟩ := by
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  let R := polyOrdinarySourceRequest A p (polyTransitionClosure A p W)
  let P := commonSourcePreparation { A with evaluationMap := evalMap } R
  let Ee := (evalMap e).evaluateOverlay ((P.source e).trans hMO) E
  change (Ee.raw t.sign ⟨next.castSucc, β⟩).lift = E.lift t.sign next
  rw [Ee.raw_lift t.sign next β]
  exact congrFun (congrFun ((evalMap e).evaluateOverlay_lift ((P.source e).trans hMO) E) t.sign) next

/-- Restricting the ordinary scoped evaluator to the prepared fringe uses
gives the sub-expression child at the same next-band lift. -/
def polySubFringeScopedEval (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (source : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β) :
    LiftedEvaluation ((polyRawFamily A q).raw t.sign ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩)
      (polyOperandFringe A evalMap p W Q hMO E t.sign t.band) T.input :=
  (polyRawScopedEval A t.sign (⟨t.band.val + 1, hj⟩ : Fin m).castSucc T
    (polyOperandFringe A evalMap p W Q hMO E t.sign t.band) (E.lift t.sign ⟨t.band.val + 1, hj⟩)
    (PolyFringeOperandRequested A p W t hj) (polyFringeInputEvaluation A evalMap p W Q hMO E t hj)
    (polyFringeInputEvaluation_lift A evalMap p W Q hMO E t hj) q α source).1

theorem polySubFringeScopedEval_lift (q : PacketPolynomial s) (α : Space (t.band.val + 1))
    (source : ∀ β ∈ polyRawSourcePrefixes A t.sign q (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β) :
    (polySubFringeScopedEval A evalMap p W Q hMO E t hj q α source).lift =
      E.lift t.sign ⟨t.band.val + 1, hj⟩ :=
  (polyRawScopedEval A t.sign (⟨t.band.val + 1, hj⟩ : Fin m).castSucc T
    (polyOperandFringe A evalMap p W Q hMO E t.sign t.band) (E.lift t.sign ⟨t.band.val + 1, hj⟩)
    (PolyFringeOperandRequested A p W t hj) (polyFringeInputEvaluation A evalMap p W Q hMO E t hj)
    (polyFringeInputEvaluation_lift A evalMap p W Q hMO E t hj) q α source).2

/-- The selected constant has the same jet on the fringe operand domain. -/
theorem polySubFringeScopedEval_constant_jet_eq (c : ℂ) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign (.constant c)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubFringeScopedEval A evalMap p W Q hMO E t hj (.constant c) α hα).jet word z =
      (if word = [] then (if α = 0 then c else 0) else 0) := rfl

/-- An input child is the original prepared representative restricted to
the fringe operand domain. -/
theorem polySubFringeScopedEval_input_jet_eq (e : Fin s) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign (.input e)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubFringeScopedEval A evalMap p W Q hMO E t hj (.input e) α hα).jet word z =
      ((polyOperandEvaluation A evalMap p W Q hMO E e).raw t.sign
        ⟨(⟨t.band.val + 1, hj⟩ : Fin m).castSucc, α⟩).jet word z := rfl

/-- Mid-band addition uses the same fringe evaluation for both summands. -/
theorem polySubFringeScopedEval_add_jet_eq (f g : PacketPolynomial s) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign (.add f g)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (polySubFringeScopedEval A evalMap p W Q hMO E t hj (.add f g) α hα).jet word z =
      (polySubFringeScopedEval A evalMap p W Q hMO E t hj f α
        (fun β hβ => hα β (Finset.mem_union_left _ hβ))).jet word z +
      (polySubFringeScopedEval A evalMap p W Q hMO E t hj g α
        (fun β hβ => hα β (Finset.mem_union_right _ hβ))).jet word z := rfl

/-- A product child uses the exact finite convolution on the common
fringe operand domain. -/
theorem polySubFringeScopedEval_mul_jet_eq (f g : PacketPolynomial s) (α : Space (t.band.val + 1))
    (hα : ∀ β ∈ polyRawSourcePrefixes A t.sign (.mul f g)
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
      PolyFringeOperandRequested A p W t hj β)
    (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ polyOperandFringe A evalMap p W Q hMO E t.sign t.band) :
    (polySubFringeScopedEval A evalMap p W Q hMO E t hj (.mul f g) α hα).jet word z =
      ∑ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign
        (⟨t.band.val + 1, hj⟩ : Fin m).castSucc α,
        ((wordSplits word).map fun qp =>
          (polySubFringeScopedEval A evalMap p W Q hMO E t hj f fib.val.1
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))).jet qp.1 z *
          (polySubFringeScopedEval A evalMap p W Q hMO E t hj g fib.val.2
            (fun β hβ => hα β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))).jet qp.2 z).sum := by
  let next : Fin m := ⟨t.band.val + 1, hj⟩
  let left (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign next.castSucc α) :
      ∀ β ∈ polyRawSourcePrefixes A t.sign f next.castSucc fib.val.1,
        PolyFringeOperandRequested A p W t hj β :=
    fun β hβ => hα β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)
  let right (fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) t.sign next.castSucc α) :
      ∀ β ∈ polyRawSourcePrefixes A t.sign g next.castSucc fib.val.2,
        PolyFringeOperandRequested A p W t hj β :=
    fun β hβ => hα β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)
  exact rawProductEvaluation_jet_eq t.sign next.castSucc α
    (polyOperandFringe A evalMap p W Q hMO E t.sign t.band) T.input (E.lift t.sign next)
    (fun fib => polySubFringeScopedEval A evalMap p W Q hMO E t hj f fib.val.1 (left fib))
    (fun fib => polySubFringeScopedEval A evalMap p W Q hMO E t hj g fib.val.2 (right fib))
    (fun fib => polySubFringeScopedEval_lift A evalMap p W Q hMO E t hj f fib.val.1 (left fib))
    (fun fib => polySubFringeScopedEval_lift A evalMap p W Q hMO E t hj g fib.val.2 (right fib))
    word z hz

end Child

#print axioms source_child_prefixes_on_fringe
#print axioms polySubFringeScopedEval_lift
#print axioms polySubFringeScopedEval_mul_jet_eq

end Hilbert16.PacketCalculus
