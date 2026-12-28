import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveDerivChain
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.SolvedCleanupBudgets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.Retest.FormalArray
/-! # The angle of a fixed cleanup budget -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}

/-- A fixed positive decay rate and read angle give one cleanup angle for
all words that keep the requested labels and transition budgets. The room,
orders, side and far threshold can be fitted after the words.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:504–534`. -/
theorem exists_cleanupAngleForKeptLabels (request : PacketRequest m n k b)
    {rate readAngle : ℝ} (rate0 : 0 < rate) (angle0 : 0 < readAngle) :
    ∃ angle, 0 < angle ∧ angle ≤ readAngle ∧
      ∀ (words : PacketRequest m n k b), KeepsLabels request words →
        ∀ {room T : Set (ComplexSpace n)} (c : CoreConfiguration D S room words),
          C.tree.array.IsPositive →
          (∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
            ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
              T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) →
          (D.plan c.Q).working.ordinary.larger ⊆ T → c.AnglesBelow angle →
          ∀ {selected : c.Point → Prop}, c.ChildDecayAtOn rate selected →
            ∃ q₀ : ℕ, ∀ p : c.Point, selected p →
              ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z → c.Bound 1 p := by
  obtain ⟨κ, κ0, fixed⟩ := exists_cleanupBudgetAtJoins (C := C) request.transitions
  let total := ∑ j : Fin m, κ j
  let angle := min readAngle (rate / (4 * (max total 0 + 1)))
  refine ⟨angle, lt_min angle0 (div_pos rate0 (by positivity)), min_le_left _ _, ?_⟩
  intro words kept room T c positive terminal inside angles selected decay
  have budget (p : c.Point) (a : ℝ) (term : a ∈ ((D.plan c.Q).truncation p.t p.ht).terms) (negative : a < 0) :
      p.t.budget + 2 - a ≤ total := by
    have bound := fixed p.t.band D S room words
      (fun t ht _ => kept.2.2.2.2.1 ▸ ht) c p rfl a term negative
    exact bound.trans (Finset.single_le_sum (f := κ) (fun j _ => κ0 j) (Finset.mem_univ _))
  exact c.exists_level_of_decayAt_on positive terminal inside rate0 budget angles (min_le_right _ _) decay

/-- At fixed value rate, read angle and bound on the product of word
length and symbol growth exponent, the normalized cleanup has one angle.
The selected points may start further along the path for longer words.
Source: `04-calculus.tex:504–534`. -/
theorem exists_cleanupAngleForWordValues (request : PacketRequest m n k b)
    {rate readAngle loss : ℝ} (rate0 : 0 < rate) (angle0 : 0 < readAngle) (loss0 : 0 < loss) :
    ∃ angle, 0 < angle ∧ angle ≤ readAngle ∧
      ∀ (words : PacketRequest m n k b), KeepsLabels request words →
        ∀ {room T : Set (ComplexSpace n)} (c : CoreConfiguration D S room words)
          {hm : 0 < m} (Dc : DerivativeChain C hm),
          C.tree.array.IsPositive → ZeroPrefixPruned C →
          (∀ sign (j : Fin m) (π : Space j.val) (a : ℝ), π = 0 → a ∈ C.tree.children sign j π → a < 0 →
            ∀ terminal : (PacketLabel.child j π a).1 = Fin.last m,
              T ⊆ (C.coefficient sign ((PacketLabel.child j π a).terminalExponent terminal)).domain) →
          (D.plan c.Q).working.ordinary.larger ⊆ T → c.AnglesBelow angle →
          ∀ {K : ℝ}, 0 ≤ K → (OwningSymbols.wordBound c.request' : ℝ) * K ≤ loss →
          c.FringeSymbolGrowth Dc K → ∀ {selected : c.Point → Prop}, c.NegativeValuesAtOn Dc rate selected →
            ∃ q₀ : ℕ, ∀ p : c.Point, selected p →
              ForwardTarget c.A (rateGapLevelThreshold m (q₀ : ℝ)) p.i p.z → c.Bound 1 p := by
  let read : ℝ := min readAngle (rate / (4 * loss))
  have read0 : 0 < read := lt_min angle0 (div_pos rate0 (by positivity))
  obtain ⟨angle, positiveAngle, below, normalize⟩ :=
    exists_cleanupAngleForKeptLabels (D := D) (S := S) request (half_pos rate0) read0
  have spin : angle * (4 * loss) ≤ rate :=
    (le_div_iff₀ (by positivity)).mp (below.trans (min_le_right _ _))
  refine ⟨angle, positiveAngle, below.trans (min_le_left _ _), ?_⟩
  intro words same room T c hm Dc positive pruned terminal inside angles K K0 size growth selected values
  have decay : c.ChildDecayAtOn (rate / 2) selected := by
    apply c.childDecayAtOn_of_parts Dc pruned positiveAngle.le K0 angles values growth
    nlinarith only [spin, mul_le_mul_of_nonneg_left size positiveAngle.le]
  exact normalize words same c positive terminal inside angles decay

#print axioms exists_cleanupAngleForKeptLabels
#print axioms exists_cleanupAngleForWordValues

end Hilbert16.CleanRoom.Series
