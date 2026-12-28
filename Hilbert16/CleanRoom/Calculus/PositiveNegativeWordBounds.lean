import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCeilingCore
import Hilbert16.CleanRoom.Calculus.PositiveCoreGrown
import Hilbert16.CleanRoom.Calculus.PositiveFringeSymbolDemands
import Hilbert16.CleanRoom.Calculus.PositiveNegativeJetsParts
import Hilbert16.CleanRoom.Calculus.PositiveNegativeRate
import Hilbert16.CleanRoom.Calculus.PositiveNegativeSubseq
import Hilbert16.CleanRoom.Calculus.RetainedDerivativeChain
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.ZeroPrefixPruned
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OwningSymbols.SymbolDemand
/-! # Negative-prefix jets from the values of the derivative packets

The value estimates furnish one rate for the finite derivative request. The
symbols in the Leibniz terms grow at the preceding scale. The angle converts
that growth to an arbitrarily small exponent at the join cost, uniformly in
the family. Source: `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected points at which certified word values are read. -/
def CoreConfiguration.PastLead {D : PacketData C} {continuation : RoomComplexPathSupply C D}
    {room : Set (ComplexSpace n)} {words : PacketRequest m n k b}
    (c : CoreConfiguration D continuation room words) (lead : ℝ) (p : c.Point) : Prop :=
  (c.A.test p.i).workingAnchor - (D.plan c.Q).working.backstep + lead ≤ p.z.re

/-- The value estimates give the deleted-child rate `rate / 2` when the angles are small enough for every word. -/
theorem negativeChildDecayAfter_of_wordValues (hm : 0 < m) (D : PacketData C)
    (continuation : RoomComplexPathSupply C D) (positive : C.tree.array.IsPositive)
    (pruned : ZeroPrefixPruned C) (d : ℕ) {rate θv sideV lead : ℝ}
    (hA : 0 < rate) (hθv : 0 < θv) :
    ∃ (E : List (PacketRequest m n k b)) (J : ℕ) (U : Set (ComplexSpace n)) (θ sideFloor : ℝ),
      IsOpen U ∧ complexify b ∈ U ∧ 0 < θ ∧
      ∀ (room : Set (ComplexSpace n)) (words : PacketRequest m n k b)
        (c : CoreConfiguration D continuation room words),
        OwningSymbols.wordBound c.request' ≤ d → J ≤ (D.plan c.Q).working.jetOrder →
        J ≤ (D.plan c.Q).working.taylorOrder → (D.plan c.Q).working.ordinary.larger ⊆ U →
        sideFloor ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow θ →
        c.Asked → c.Demands E →
        (sideV ≤ (D.plan c.Q).working.minimumSideWeight → c.AnglesBelow θv →
          c.NegativeValuesAtOn (retainedChain hm C D positive) rate (c.PastLead lead)) →
        c.ChildDecayAtOn (rate / 2) (c.PastLead lead) := by
  obtain ⟨E, J, U, sideS, openU, germU, symbolBounds⟩ :=
    JointGrowth.fringeSymbolGrowth_of_retained hm C D continuation positive d
  let θ := min θv (rate / (4 * ((d : ℝ) + 1)))
  have θpos : 0 < θ := lt_min hθv (by positivity)
  refine ⟨E, J, U, θ, max sideV sideS, openU, germU, θpos, ?_⟩
  intro room words c within jet taylor inside side angles grows pays valueBounds
  have values := valueBounds ((le_max_left _ _).trans side) (angles.mono (min_le_left _ _))
  have symbols := symbolBounds room words c within jet taylor inside
    ((le_max_right _ _).trans side) grows pays c.rateGap
  apply c.childDecayAtOn_of_parts (retainedChain hm C D positive) pruned θpos.le zero_le_one angles values symbols
  have realWithin : (OwningSymbols.wordBound c.request' : ℝ) ≤ d := by exact_mod_cast within
  have hθ : θ * (4 * ((d : ℝ) + 1)) ≤ rate :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hmul := mul_le_mul_of_nonneg_right realWithin θpos.le
  nlinarith

#print axioms negativeChildDecayAfter_of_wordValues

end Hilbert16.CleanRoom
