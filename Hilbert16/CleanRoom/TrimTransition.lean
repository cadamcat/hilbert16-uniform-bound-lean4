import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CleanedTransitionIdentity
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TargetJet
import Hilbert16.ExponentialMonomial.MonomialEstimates
/-! # Restricting a deeper input transition to the selected child list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.AnalyticOperations Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {t : PacketTest F n b R}

/-- The extra unit of precision is fixed before the choice
of any truncation or its growth constants.
Source: `04-calculus.tex:95–109,288–313,632–652`. -/
def deeperInput (u : TransitionRequest m) : TransitionRequest m :=
  {u with budget := max 0 u.budget + 1}

variable (u : TransitionRequest m)
  (S : PrefixTruncation C.tree u.sign u.band u.prefixValues (deeperInput u).budget)

def selectedTerms (C : PacketCore Tag F n b) (u : TransitionRequest m) :=
  (sourcePrefixTruncation C.tree u.sign u.band u.prefixValues u.budget).terms.filter (0 ≤ ·)

def extraTerms (u : TransitionRequest m)
    (S : PrefixTruncation C.tree u.sign u.band u.prefixValues (deeperInput u).budget) :=
  S.terms.filter (0 ≤ ·) \ selectedTerms C u

theorem selectedTerms_subset :
    selectedTerms C u ⊆ S.terms.filter (0 ≤ ·) := by
  intro a ha
  obtain ⟨hit,pos⟩ := Finset.mem_filter.mp ha
  have inside := ((sourcePrefixTruncation C.tree u.sign u.band u.prefixValues
    u.budget).exact_terms a).mp hit
  exact Finset.mem_filter.mpr ⟨(S.exact_terms a).mpr ⟨inside.1,inside.2.trans S.deeper⟩,pos⟩

theorem extraTerms_large {a : ℝ} (ha : a ∈ extraTerms u S) :
    a ∈ S.terms ∧ max 0 u.budget + 1 ≤ a := by
  obtain ⟨hit,miss⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨mem,pos⟩ := Finset.mem_filter.mp hit
  refine ⟨mem,le_of_not_gt fun small => miss (Finset.mem_filter.mpr ⟨?_,pos⟩)⟩
  exact ((sourcePrefixTruncation _ _ _ _ _).exact_terms a).mpr
    ⟨((S.exact_terms a).mp mem).1,small⟩

/-- At every independent derivative the correction is a finite
sum of the original weighted children on that same fringe.
Source: `04-calculus.tex:141–173,288–313,494–537`. -/
theorem trim_transition (E : PacketEvaluation C t)
    {region : Set ℂ}
    (V : FormulaEvaluation E (cleanedTransitionFormula C (deeperInput u) S.terms) region)
    (zero : u.prefixValues = 0)
    (w : List (ComplexDerivativeSlot (n+k))) {z : ℂ}
    (hz : z ∈ region) :
    transitionRemainderJet E u (selectedTerms C u) w z =
      V.jet w z + ∑ a ∈ extraTerms u S,
        weightedRawChildJet E u.sign u.band u.prefixValues a w z := by
  rcases u with ⟨sign,j,α,L⟩
  change α = 0 at zero
  subst α
  let v : TransitionRequest m := ⟨sign,j,0,L⟩
  rw [target_jet (E := E) (deeperInput v) (S.terms.filter (0 ≤ ·)) V w hz]
  let g := fun a => weightedRawChildJet E sign j 0 a w z
  let x := (E.raw sign ⟨j.castSucc,0⟩).jet w z
  change x - ∑ a ∈ selectedTerms C v, g a =
    (x - ∑ a ∈ S.terms.filter (0 ≤ ·), g a) + ∑ a ∈ extraTerms v S, g a
  have eq : ∑ a ∈ extraTerms v S, g a + ∑ a ∈ selectedTerms C v, g a =
      ∑ a ∈ S.terms.filter (0 ≤ ·), g a :=
    Finset.sum_sdiff (selectedTerms_subset v S)
  rw [← eq]
  abel

#print axioms selectedTerms_subset
#print axioms extraTerms_large
#print axioms trim_transition

end Hilbert16.CleanRoom.Calculation
