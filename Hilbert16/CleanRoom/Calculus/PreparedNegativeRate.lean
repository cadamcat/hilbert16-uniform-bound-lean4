import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveCoreMark
import Hilbert16.CleanRoom.Calculus.PositiveNegativeAfter
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeReduction
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWordBounds
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
/-! # The angular cleanup rate from the finite derivative values

The word-value estimates and the symbol bounds share the requested word set.
Their ordinary rooms intersect and their order and side requirements are combined
before the carried family is chosen. Source: `04-calculus.tex:95–109,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The negative rate on configured responses satisfying a chosen admission. -/
def NegativeRateBelowLastAfterOn (D : PacketData C) (continuation : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag)
    (admission : ∀ {room words}, CoreConfiguration D continuation room words → Prop) : Prop :=
  C.tree.array.IsPositive → ZeroPrefixPruned C → ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∃ (J : ℕ) (E : List (PacketRequest m n k b))
      (room : Set (ComplexSpace n)) (lead : ℝ), IsOpen room ∧ complexify b ∈ room ∧ 0 ≤ lead ∧
      ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
        J ≤ words.jetOrder → J ≤ words.taylorOrder →
        ∃ c₀ θ₀ sideFloor : ℝ, 0 < c₀ ∧ 0 < θ₀ ∧
          ∀ c : CoreConfiguration D continuation room words, c.AnglesBelow θ₀ →
            sideFloor ≤ (D.plan c.Q).working.minimumSideWeight → c.Demands E → c.Asked →
            c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            admission c → c.ChildDecayAtOn c₀ (fun p => lead ≤ familyLead c.A p.i p.z)

/-- The order and demands for the Leibniz terms can be added to the finite
word-value preparation without changing its lead. -/
theorem negativeRateBelowLastAfterOn_of_wordValues (hm : 0 < m)
    (admission : ∀ {room words}, CoreConfiguration D S room words → Prop)
    (prepare : ∀ (positive : C.tree.array.IsPositive), ZeroPrefixPruned C → ∀ N : ℕ,
      ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (lead rate angle side : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ 0 ≤ lead ∧ 0 < rate ∧ 0 < angle ∧
          ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D S room words),
            OwningSymbols.wordBound c.request' ≤ N → J ≤ (D.plan c.Q).working.jetOrder →
            J ≤ (D.plan c.Q).working.taylorOrder → (D.plan c.Q).working.ordinary.larger ⊆ U →
            side ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow angle → c.Demands E → c.Asked →
            c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            admission c → c.NegativeValuesAtOn (retainedChain hm C D positive) rate (c.PastLead lead)) :
    NegativeRateBelowLastAfterOn D S mark admission := by
  intro positive pruned _ _ asked
  let N := asked.sum List.length
  obtain ⟨E, J, U, lead, rate, θ, side, Uopen, Ugerm, lead0, rate0, θ0, values⟩ := prepare positive pruned N
  obtain ⟨E', J', U', θ', side', open', germ', θ'0, cleanup⟩ :=
    negativeChildDecayAfter_of_wordValues hm D S positive pruned N (sideV := side) (lead := lead) rate0 θ0
  refine ⟨max J J', E ++ E', U ∩ U', lead, Uopen.inter open', ⟨Ugerm, germ'⟩, lead0, ?_⟩
  intro words _ asks jet taylor
  refine ⟨rate / 2, θ', side', half_pos rate0, θ'0, ?_⟩
  intro c angles sideC demands asksC marks within admitted
  have length : OwningSymbols.wordBound c.request' ≤ N := by
    unfold OwningSymbols.wordBound
    rw [c.before.derivatives]
    exact Finset.sup_le fun word hw =>
      Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) (asks hw)
  have bigJet : max J J' ≤ (D.plan c.Q).working.jetOrder := by
    have bound := c.working.2.2.2.2.2.2.2.2.1
    rw [c.before.jetOrder] at bound
    exact jet.trans bound
  have bigTaylor : max J J' ≤ (D.plan c.Q).working.taylorOrder := by
    have bound := c.working.2.2.2.2.2.2.2.2.2.1
    rw [c.before.taylorOrder] at bound
    exact taylor.trans bound
  have fit : (D.plan c.Q).working.ordinary.larger ⊆ U ∩ U' := subset_closure.trans c.closed
  have decay := cleanup _ words c length ((le_max_right _ _).trans bigJet) ((le_max_right _ _).trans bigTaylor)
    (fit.trans inter_subset_right) sideC angles asksC (fun e he => demands e (List.mem_append_right _ he))
    (fun sideU angleU => values _ words c length ((le_max_left _ _).trans bigJet) ((le_max_left _ _).trans bigTaylor)
      (fit.trans inter_subset_left) sideU angleU (fun e he => demands e (List.mem_append_left _ he)) asksC marks within admitted)
  intro p remaining after
  exact decay p remaining (fun q => by
    have h := after q
    unfold familyLead at h
    unfold CoreConfiguration.PastLead
    linarith)

/-- The order and demands for the Leibniz terms can be added to the finite
word-value preparation without changing its lead. -/
theorem negativeRateBelowLastAfter_of_wordValues (hm : 0 < m)
    (prepare : ∀ (positive : C.tree.array.IsPositive), ZeroPrefixPruned C → ∀ N : ℕ,
      ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (lead rate angle side : ℝ),
        IsOpen U ∧ complexify b ∈ U ∧ 0 ≤ lead ∧ 0 < rate ∧ 0 < angle ∧
          ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b) (c : CoreConfiguration D S room words),
            OwningSymbols.wordBound c.request' ≤ N → J ≤ (D.plan c.Q).working.jetOrder →
            J ≤ (D.plan c.Q).working.taylorOrder → (D.plan c.Q).working.ordinary.larger ⊆ U →
            side ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow angle → c.Demands E → c.Asked →
            c.Marked mark → TerminalStripMode.familyWithin .bounded c.A →
            c.NegativeValuesAtOn (retainedChain hm C D positive) rate (c.PastLead lead)) :
    NegativeRateBelowLastAfter D S mark := by
  have serve := negativeRateBelowLastAfterOn_of_wordValues (D := D) (S := S) (mark := mark) hm
    (fun {_ _} _ => True) (fun positive pruned N => by
      obtain ⟨E, J, U, lead, rate, angle, side, opened, centre, lead0, rate0, angle0, read⟩ := prepare positive pruned N
      exact ⟨E, J, U, lead, rate, angle, side, opened, centre, lead0, rate0, angle0,
        fun room words c len jet taylor fit sides angles demands asked marked within _ =>
          read room words c len jet taylor fit sides angles demands asked marked within⟩)
  intro positive pruned request germ asked
  obtain ⟨J, E, U, lead, opened, centre, lead0, chosen⟩ := serve positive pruned request germ asked
  refine ⟨J, E, U, lead, opened, centre, lead0, fun words keeps uses jet taylor => ?_⟩
  obtain ⟨rate, angle, side, rate0, angle0, read⟩ := chosen words keeps uses jet taylor
  exact ⟨rate, angle, side, rate0, angle0, fun c angles side demands asks marked within =>
    read c angles side demands asks marked within trivial⟩

/-- With one band there are no negative children before the last band. -/
theorem negativeRateBelowLastAfter_of_one (one : m = 1) : NegativeRateBelowLastAfter D S mark := by
  intro _ _ _ _ _
  refine ⟨0, [], univ, 0, isOpen_univ, mem_univ _, le_rfl,
    fun _ _ _ _ _ => ⟨1, 1, 0, one_pos, one_pos, ?_⟩⟩
  intro c _ _ _ _ _ _ p earlier
  have := earlier 0
  omega

#print axioms negativeRateBelowLastAfterOn_of_wordValues
#print axioms negativeRateBelowLastAfter_of_wordValues
#print axioms negativeRateBelowLastAfter_of_one

end Hilbert16.CleanRoom
