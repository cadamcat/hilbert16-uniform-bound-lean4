import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedGrowthDemands
import Hilbert16.CleanRoom.Calculus.SolvedMemberTails
import Hilbert16.CleanRoom.Calculus.SymbolCeilingRequests
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # Working controls for two kept owning-tail requests

A step request and its growth extension keep the same finite items.
Their demand words, orders and side needs can all be bounded before
the working answer. The working controls determine their reply without
changing the growth price.
Source: `03-separation.tex:91–112,191–205`; `04-calculus.tex:95–127,356–402,417–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
  {j : Fin m} {slot : ComplexDerivativeSlot (n + k)}

/-- The two requests of a tail that are retained in a part's demands. -/
structure KeptTailPair (s : OwningDerivativeSymbol C j slot) (I : ItemSet m) where
  step : PacketRequest m n k b
  growth : PacketRequest m n k b
  stepTail : TailRequest j step
  growthTail : TailRequest j growth
  extension : growth.GrowthExtension step
  guarded : TailUsesGuarded step
  joinless : step.retainedJoins = ∅
  stepKept : DemandKept I (s.demand step stepTail)
  growthKept : DemandKept I (s.demand growth growthTail)

namespace KeptTailPair

variable {s : OwningDerivativeSymbol C j slot} {I : ItemSet m} (T : KeptTailPair s I)

/-- The derivative length needed to cover both prepared demands. -/
def demandLength : ℕ :=
  max ((s.demand T.step T.stepTail).derivatives.sup List.length)
    ((s.demand T.growth T.growthTail).derivatives.sup List.length)

/-- The orders and side need required of the old working request. -/
def controlBound (g : PacketRequest m n k b → ℝ) : ℕ :=
  let R := s.demand T.step T.stepTail
  let Q := s.demand T.growth T.growthTail
  ⌈s.sideNeed T.step (g R)⌉₊ + R.jetOrder + R.taylorOrder + Q.jetOrder + Q.taylorOrder

/-- The two tail requests at a working member have their old demands
paid, and the step has the side weight it needs. -/
theorem working (g : PacketRequest m n k b → ℝ) (shape : ∀ R R', R.SameGrowthShape R' → g R = g R')
    (reads : SymbolCeilingRead s)
    (need : ∀ R R', R.SameBeforeCeiling R' → ∀ K, s.sideNeed R K = s.sideNeed R' K)
    {Q W : PacketRequest m n k b}
    (items : I.In Q) (inW : DemandsIn Q W) (fits : RoomInRequirements W)
    (words : ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ T.demandLength → w ∈ Q.derivatives)
    (jet : T.controlBound g ≤ W.jetOrder) (taylor : T.controlBound g ≤ W.taylorOrder)
    (side : (T.controlBound g : ℝ) ≤ W.minimumSideWeight) :
    let R₀ := withCeilingOf T.step W
    let Q₀ := withCeilingOf T.growth W
    let hR := tailRequest_withCeilingOf W T.stepTail
    let hQ := tailRequest_withCeilingOf W T.growthTail
    Q₀.GrowthExtension R₀ ∧ TailUsesGuarded R₀ ∧
      (s.demand R₀ hR).Refines W ∧ (s.demand Q₀ hQ).Refines W ∧
      s.sideNeed R₀ (g (s.demand R₀ hR)) ≤ R₀.minimumSideWeight ∧
      s.growth Q₀ (g (s.demand Q₀ hQ)) = s.growth T.growth (g (s.demand T.growth T.growthTail)) := by
  have roomR := T.stepKept.room_in items inW fits
  have roomQ := T.growthKept.room_in items inW fits
  have wordR : (s.demand T.step T.stepTail).derivatives ⊆ Q.derivatives :=
    fun w hw => words w ((Finset.le_sup (f := List.length) hw).trans (le_max_left _ _))
  have wordQ : (s.demand T.growth T.growthTail).derivatives ⊆ Q.derivatives :=
    fun w hw => words w ((Finset.le_sup (f := List.length) hw).trans (le_max_right _ _))
  dsimp only [controlBound] at jet taylor side
  refine ⟨growthExtension_withCeilingOf T.extension W, T.guarded, ?_, ?_, ?_,
    symbol_price_at_working_controls s T.growthTail g shape⟩
  · exact symbol_refines_withCeilingOf s reads T.stepTail ((T.stepKept.demandsIn items wordR).trans inW)
      (by rw [T.joinless]; exact Finset.empty_subset _) (by omega) (by omega) roomR.1 roomR.2
  · exact symbol_refines_withCeilingOf s reads T.growthTail ((T.growthKept.demandsIn items wordQ).trans inW)
      (by rw [← T.extension.retainedJoins, T.joinless]; exact Finset.empty_subset _) (by omega) (by omega) roomQ.1 roomQ.2
  · have same := sameBeforeCeiling_withCeilingOf T.step W
    have sameShape : T.step.SameGrowthShape (withCeilingOf T.step W) := ⟨rfl, rfl, rfl, rfl⟩
    rw [← shape _ _ (s.demand_sameShape _ _ T.stepTail _ sameShape), ← need _ _ same]
    change s.sideNeed T.step (g (s.demand T.step T.stepTail)) ≤ W.minimumSideWeight
    exact (Nat.le_ceil _).trans ((Nat.cast_le.mpr (by omega)).trans side)

end KeptTailPair

#print axioms KeptTailPair.working

end Hilbert16.CleanRoom.Series
