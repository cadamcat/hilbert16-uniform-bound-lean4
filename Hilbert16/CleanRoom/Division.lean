import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The packet obtained by dividing by a leading monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace PacketFormula

open private operation_done from Hilbert16.CleanRoom.PacketFormula
open private order_of_monomial_on from Hilbert16.CleanRoom.Shift

/-- At the least paired exponent, the product by the negative
shift has no negative coefficients, and its coefficient at zero
is the old coefficient at the shift, on each side.
Source: `04-calculus.tex:245–264,315–354`, `05-elimination.tex:687–705`. -/
theorem leading_shift (Y : Fin (d + 1) → RealPacketField Tag F n b)
    (B : PacketRegimeWitness (Y 0).core) (i : Fin (d + 1)) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent (Y i).core ν) {R : RealPacketField Tag F n b}
    (h : interpret Y B (.mul (.base i) (.monomial (-exponentCoordinates m ν))) = some R) :
    R.Positive ∧ ∀ sign, (R.core.tree.array sign).coeff 0 = ((Y i).core.tree.array sign).coeff ν := by
  let S := CurrentState.initial Y B
  obtain ⟨out, receipt, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [interpretOn] at receipt
  obtain ⟨X, hX, next⟩ := from_bind receipt
  have base : some (S.lookup i) = some X := hX
  cases Option.some.inj base
  obtain ⟨Z, hZ, finish⟩ := from_bind next
  obtain ⟨out', hQ, eq⟩ := from_bind finish
  cases Option.some.inj eq
  obtain ⟨Q, done, rfl, _⟩ := operation_done hQ
  let result := (Z.change.next.append Q done).result Z.change.next
  change result.Positive ∧ ∀ sign, (result.core.tree.array sign).coeff 0 = ((Y i).core.tree.array sign).coeff ν
  rw [show result = done.field from CurrentState.append_result _ _ _]
  have neg : exponentOfCoordinates m (-exponentCoordinates m ν) = -ν := by
    rw [negate_order, exponentOfCoordinates_coordinates]
  suffices both : ∀ sign, (∀ μ, μ < 0 → (Q.tree.array sign).coeff μ = 0) ∧
      (Q.tree.array sign).coeff 0 = ((Y i).core.tree.array sign).coeff ν from
    ⟨fun sign => (both sign).1, fun sign => (both sign).2⟩
  intro sign
  have right := order_of_monomial_on Y _ hZ sign
  rw [neg] at right
  have formal := Calculation.binary.formal done.2.2.2.2 sign
  change (Q.tree.array sign).toHahnSeries =
    ((Z.change.next.cores (Z.change.keep (S.lookup i).slot)).tree.array sign).toHahnSeries *
      ((Z.change.next.cores Z.slot).tree.array sign).toHahnSeries at formal
  have old := CurrentState.Change.kept_tree _ Z.change (S.lookup i).slot
  change (Z.change.next.cores (Z.change.keep (S.lookup i).slot)).tree = (Y i).core.tree at old
  rw [old] at formal
  let left := ((Y i).core.tree.array sign).toHahnSeries
  let unit := ((Z.result _).core.tree.array sign).toHahnSeries
  change (Q.tree.array sign).toHahnSeries = left * unit at formal
  obtain ⟨pos, coeff⟩ := complementary_orders left unit ν (first.2 sign) right.1
  change (∀ μ, μ < 0 → (Q.tree.array sign).toHahnSeries.coeff μ = 0) ∧
    (Q.tree.array sign).toHahnSeries.coeff 0 = left.coeff ν
  rw [formal, coeff, show unit.coeff (-ν) = 1 from right.2, mul_one]
  exact ⟨pos, rfl⟩


end PacketFormula

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1)) (h : ¬ (X.slots i).core.tree.array.IsZero)

/-- No analytic operation at a negative-order input is used to
form the normalizing quotient. -/
theorem division_wellFormed : Stage.wellFormed X.slots X.anchors (X.division i h) :=
  ⟨trivial, trivial⟩

theorem first_nonnegative : 0 ≤ X.firstExponent i h := by
  obtain ⟨sign, ne⟩ := (first_paired_exponent (X.slots i).core h).choose_spec.1
  exact le_of_not_gt fun lt => ne (X.history.positive i sign _ lt)

/-- The normalized field is computed first, and the identity holds
on its own product room. Source: `05-elimination.tex:687–705`. -/
theorem normalized {R : RealPacketField X.Tag X.F X.n X.b}
    (ok : X.history.packet (X.division i h) = some R) :
    R.Positive ∧
    (∀ sign, (R.core.tree.array sign).coeff 0 =
      ((X.slots i).core.tree.array sign).coeff (X.firstExponent i h)) ∧
    ∀ x ∈ R.core.realDomain, (X.slots i).value x =
      X.field.monomial (X.firstExponent i h) x * R.value x := by
  have first : FirstPairedExponent (X.slots i).core (X.firstExponent i h) :=
    (first_paired_exponent (X.slots i).core h).choose_spec
  obtain ⟨pos, coeff⟩ := PacketFormula.leading_shift X.slots X.anchors i _ first ok
  refine ⟨pos, coeff, ?_⟩
  intro x hx
  rw [(X.history.packet_result _ ok).2.2.1 hx]
  simp only [StageHistory.value, PacketFormula.value, division, PacketFormula.eval,
    RealPacketField.monomial, field]
  rw [mul_left_comm, ← Real.exp_add]
  simp [Finset.sum_neg_distrib]

#print axioms first_nonnegative
#print axioms normalized

end Endpoint
end Hilbert16.CleanRoom
