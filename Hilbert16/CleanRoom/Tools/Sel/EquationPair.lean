import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationPair
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SeparatedTerms
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.MatchLeaves
import Hilbert16.CleanRoom.Tools.Sel.MatchSyntax
import Hilbert16.CleanRoom.Tools.Sel.PositionStore
import Hilbert16.CleanRoom.Tools.SelCovers
import Hilbert16.Retest.PrefixSupport
/-! # The polynomial equations after a stored operand, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:254–269,319–332,710–724,917–926`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace LiftRequest

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U W R.mode.fresh} {slot : ℕ → ℕ} {f : U.Expression} {g : W.Expression}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace EquationPair

theorem matched_sel (eq : R.EquationPair p slot f g)
    (V : Segment X I E) (τ : ℕ → ℕ) (agree : ∀ i ≤ U.d, τ i = slot i) :
    R.matchedFormulaSel fr V τ pw order accuracy p f g
      {γ | γ ∈ (f.exposed U.instructions).exponents ∧ exponentOfCoordinates U.m γ < 0} := by
  have empty : {γ | γ ∈ (f.exposed U.instructions).exponents ∧ exponentOfCoordinates U.m γ < 0} =
      (∅ : Set (Space U.m)) := by
    refine Set.Subset.antisymm ?_ (Set.empty_subset _)
    rintro γ ⟨mem, neg⟩
    rw [PacketFormula.exponents, eq.nonnegative.1, List.append_nil] at mem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp mem
    exact False.elim (neg.not_ge (eq.nonnegative.2 a ha))
  rw [empty]
  clear empty
  induction eq with
  | @base i j _ read => exact matchedFormulaSel.base ((agree _ (Nat.le_of_lt_succ i.isLt)).trans read)
  | ordinary i => exact matchedFormulaSel.ordinary i
  | const a => exact matchedFormulaSel.const a
  | add _ _ left right => simpa only [Set.empty_union] using left.add right
  | mul one two left right =>
    change R.EquationPair p slot _ _ at one
    change R.EquationPair p slot _ _ at two
    simpa only [Set.empty_union] using left.mul (PacketFormula.separated_of_small (by
      rw [one.plain.1, two.plain.1]; decide)) right

end EquationPair

end LiftRequest

end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.EquationPair.matched_sel
