import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The width is a positive scalar on the old independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Width

variable {X : Endpoint source} {w : StageWidth X}

theorem Regular.admissible (h : w.Regular X) :
    Stage.wellFormed X.slots X.anchors w.formula :=
  ⟨h.1, trivial⟩

open private PacketFormula.order_of_monomial_on from Hilbert16.CleanRoom.Shift

/-- Read strictness from the actual multiplier and monomial on any retained room. -/
theorem Regular.strict_coefficients_on (h : w.Regular X)
    (past : (PacketFormula.CurrentState.initial X.slots X.anchors).Change)
    {out : past.next.Execution} (ok : PacketFormula.interpretOn X.slots w.formula past.next = some out)
    (sign : Bool) : ∀ μ, μ ≤ 0 → ((out.result past.next).core.tree.array sign).coeff μ = 0 := by
  obtain ⟨unit, factor, hu, hf, rule⟩ := PacketFormula.mul_read X.slots ok
  have pos := PacketFormula.positive_on X.slots X.history.positive past hu h.2.1
  have order := (PacketFormula.order_of_monomial_on X.slots w.exponent hf sign).1
  have formal := rule sign
  let left := ((unit.result past.next).core.tree.array sign).toHahnSeries
  let right := ((factor.result unit.change.next).core.tree.array sign).toHahnSeries
  change ((out.result past.next).core.tree.array sign).toHahnSeries = left * right at formal
  have below : ∀ μ, μ < - (0 : Retest.FlagExponent X.m) → right.coeff μ = 0 := by
    rw [neg_zero]
    exact fun μ hμ => order μ (hμ.trans w.strict)
  have both := complementary_orders left right 0 (pos sign) below
  intro μ hμ
  change ((out.result past.next).core.tree.array sign).toHahnSeries.coeff μ = _
  rw [formal]
  rcases hμ.eq_or_lt with rfl | lt
  · have zero : right.coeff 0 = 0 := order 0 w.strict
    rw [both.2, neg_zero, zero, mul_zero]
  · exact both.1 _ lt

/-- On both determinations the bounded multiplier is positive by
the ordinary bound. The strict monomial then annihilates every
coefficient up to and including order zero.
Source: `04-calculus.tex:197–209,315–354,561–586`,
`05-elimination.tex:48–58,233–241,345–352`. -/
theorem Regular.strict_coefficients (h : w.Regular X)
    {Q : RealPacketField X.Tag X.F X.n X.b} (ok : X.history.packet w.formula = some Q)
    (sign : Bool) : ∀ μ, μ ≤ 0 → (Q.core.tree.array sign).coeff μ = 0 := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact h.strict_coefficients_on (PacketFormula.CurrentState.Change.same _) computed sign

/-- Every positive integer power remains strict on the room used by its calculation. -/
theorem Regular.strict_power (h : w.Regular X) (p : ℕ)
    {Q : RealPacketField X.Tag X.F X.n X.b}
    (ok : X.history.packet (w.formula.pow (p + 1)) = some Q) : PacketFormula.StrictArray Q := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact PacketFormula.strict_pow_on X.slots X.anchors h.strict_coefficients_on p
    (PacketFormula.CurrentState.Change.same _) computed

/-- Adjoin the width before the fresh transverse variable exists.
The storage room retains the old anchors on the calculated tail.
Source: `05-elimination.tex:254–262,345–352,917–926`. -/
theorem Regular.store (h : w.Regular X) (calculus : Packages.FormulaPacketClosure source) :
    ∃ (ok : (X.history.packet w.formula).isSome)
      (pos : ((X.history.packet w.formula).get ok).Positive)
      (stored : Stage.canStore X.slots X.anchors w.formula ok),
      let H := X.history.absorb w.formula h.admissible ok pos stored
      let C := X.history.storeSegment w.formula h.admissible ok pos stored
      C.Hits ∧ (X.history.Through → H.Through) ∧
      (∀ sign, ((H.endpoint.slots (Fin.last (X.d + 1))).core.tree.array sign).coeff 0 = 0) ∧
      ∀ x ∈ H.endpoint.field.core.realDomain,
        (H.endpoint.slots (Fin.last (X.d + 1))).value x = w.current X x := by
  obtain ⟨ok,result,pay⟩ := (calculus.1 X).1 w.formula h.admissible
  have coeff := h.strict_coefficients (Option.some_get ok).symm
  have pos : ((X.history.packet w.formula).get ok).Positive :=
    fun sign μ lt => coeff sign μ lt.le
  let stored := (pay pos).1
  refine ⟨ok,pos,stored,X.history.storeSegment_hits w.formula h.admissible ok pos stored,
    X.history.absorb_through w.formula h.admissible ok pos stored,?_,?_⟩
  · intro sign
    rw [X.history.appended_array w.formula h.admissible ok pos stored]
    exact coeff sign 0 le_rfl
  · intro x hx
    rw [X.history.appended_value w.formula h.admissible ok pos stored]
    exact result.2.2.1 ((Stage.store_domain X.slots X.anchors w.formula ok stored 0).subset hx)

#print axioms Regular.strict_coefficients
#print axioms Regular.store

end Width
end Hilbert16.CleanRoom
