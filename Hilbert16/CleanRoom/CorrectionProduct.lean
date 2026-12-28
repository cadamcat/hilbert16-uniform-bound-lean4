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
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReadback
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Units of collected products

The product of two corrections has coefficient one on
both determinations. Recovering a multiplier from the
corrected product and its current monomial also has
coefficient one. Each computation uses the arrays of
the actual operands in the formula.
Source: `04-calculus.tex:245–285,315–354`,
`05-elimination.tex:264–281,283–317,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {f g : PacketFormula (E.d + 1) E.n E.m E.k}

namespace PacketFormula

def recoverUnit (u : PacketFormula d n m k) (ν : Space m) :=
  (u.mul (.monomial ν)).mul (.monomial (-ν))

theorem recoverUnit_value (u : PacketFormula d n m k) (ν : Space m)
    (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m) :
    (u.recoverUnit ν).eval base scale = u.eval base scale := by
  funext x
  simp only [recoverUnit, eval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib,
    neg_neg, Real.exp_neg, mul_assoc]
  rw [inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one]

open private order_of_monomial_on from Hilbert16.CleanRoom.Shift

theorem recoverUnit_coefficients
    (Y : Fin (d + 1) → RealPacketField T F n b) (B : PacketRegimeWitness (Y 0).core)
    (u : PacketFormula (d + 1) n m k) (ν : Space m)
    {X Q : RealPacketField T F n b}
    (read : interpret Y B u = some X) (pos : X.Positive)
    (one : ∀ sign, (X.core.tree.array sign).coeff 0 = 1)
    (written : interpret Y B (u.recoverUnit ν) = some Q) :
    Q.Positive ∧ ∀ sign, (Q.core.tree.array sign).coeff 0 = 1 := by
  obtain ⟨out, computed, rfl⟩ := Option.map_eq_some_iff.mp written
  let S := CurrentState.initial Y B
  obtain ⟨H, Z, hH, hZ, product⟩ := mul_read Y computed
  obtain ⟨X', V, hX, hV, inner⟩ := mul_read Y hH
  have value : interpret Y B u = some (X'.result S) := by
    change Option.map (CurrentState.Execution.result S) (interpretOn Y u S) = some (X'.result S)
    rw [hX]
    rfl
  have same := Option.some.inj (value.symm.trans read)
  have exactUnit (s : Bool) :
      (∀ μ, μ < 0 → ((out.result S).core.tree.array s).coeff μ = 0) ∧
        ((out.result S).core.tree.array s).coeff 0 = 1 := by
    have left := order_of_monomial_on Y ν hV s
    have right := order_of_monomial_on Y (-ν) hZ s
    rw [negate_order] at right
    let v := ((V.result X'.change.next).core.tree.array s).toHahnSeries
    let z := ((Z.result H.change.next).core.tree.array s).toHahnSeries
    let x := (X.core.tree.array s).toHahnSeries
    have both := complementary_orders v z _ left.1 right.1
    have all := complementary_orders x (v * z) 0 (pos s) (by rw [neg_zero]; exact both.1)
    have formal := product s
    change ((out.result S).core.tree.array s).toHahnSeries =
      ((H.result S).core.tree.array s).toHahnSeries * z at formal
    have inside := inner s
    change ((H.result S).core.tree.array s).toHahnSeries =
      ((X'.result S).core.tree.array s).toHahnSeries * v at inside
    rw [same] at inside
    rw [inside, mul_assoc] at formal
    change (∀ μ, μ < 0 → ((out.result S).core.tree.array s).toHahnSeries.coeff μ = 0) ∧
      ((out.result S).core.tree.array s).toHahnSeries.coeff 0 = 1
    rw [formal, all.2, neg_zero, both.2]
    exact ⟨all.1, by
      change (X.core.tree.array s).coeff 0 * (v.coeff _ * z.coeff _) = 1
      have oneV : v.coeff (exponentOfCoordinates m ν) = 1 := left.2
      have oneZ : z.coeff (-exponentOfCoordinates m ν) = 1 := right.2
      rw [one, oneV, oneZ, one_mul, one_mul]⟩
  exact ⟨fun s => (exactUnit s).1, fun s => (exactUnit s).2⟩

end PacketFormula

theorem Correction.formed (test : Correction E (some f)) :
    Stage.wellFormed E.slots E.anchors f := by
  obtain ⟨u, eq, adm, _⟩ := test
  obtain rfl := eq_of_heq eq
  exact adm

theorem Correction.mul (calculus : Packages.FormulaPacketClosure source)
    (left : Correction E (some f)) (right : Correction E (some g)) :
    Correction E (some (f.mul g)) := by
  have good : Stage.wellFormed E.slots E.anchors (f.mul g) := ⟨left.formed, right.formed⟩
  obtain ⟨u, hu, _, uOk, uPos, uOne⟩ := left
  obtain ⟨v, hv, _, vOk, vPos, vOne⟩ := right
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hv
  obtain ⟨ok, _, _⟩ := (calculus.1 E).1 _ good
  let S := PacketFormula.CurrentState.initial E.slots E.anchors
  have written : PacketFormula.interpret E.slots E.anchors (u.mul v) = some ((E.history.packet _).get ok) :=
    (Option.some_get ok).symm
  obtain ⟨out, computed, read⟩ := Option.map_eq_some_iff.mp written
  obtain ⟨left, right, hLeft, hRight, rule⟩ := PacketFormula.mul_read E.slots computed
  have mapped : E.history.packet u = some (left.result S) := by
    change Option.map (PacketFormula.CurrentState.Execution.result S)
      (PacketFormula.interpretOn E.slots u S) = some (left.result S)
    rw [hLeft]
    rfl
  have leftEq := Option.some.inj (mapped.symm.trans (Option.some_get uOk).symm)
  have original := E.history.packet_result v (Option.some_get vOk).symm
  have bound := original.boundedNear_of_positive vPos
  have positive := PacketFormula.positive_on E.slots E.history.positive left.change hRight bound
  have listed := left.change.listed E.history.ready.1
  have room : S.SameRoom := E.history.ready.2.2.2
  have sameRoom := PacketFormula.interpretOn_sameRoom room hLeft
  have currentCut := PacketFormula.restriction_on E.slots (left.change.next.compatible listed sameRoom) hRight
  have cut := packetRestriction_comp left.change.context currentCut
  have value := PacketFormula.interpretOn_value left.change hRight
  have law := (right.change.listed listed).complex right.slot
  obtain ⟨K⟩ := limit_of_positive _ law positive
  obtain ⟨L⟩ := limit_of_positive _ original.complex vPos
  have zero (sign) := (OrdinaryPacketLimit.same_zero_of_value (A := E.anchors) K L cut original.1 value original.2.2.1 sign).trans
    (vOne sign)
  refine ⟨_, HEq.rfl, good, ok, ?_⟩
  rw [← read]
  exact ⟨PacketFormula.positive_of_mul rule (leftEq.symm ▸ uPos) positive, fun s => by
    have formal := rule s
    change ((out.result S).core.tree.array s).toHahnSeries =
      ((left.result S).core.tree.array s).toHahnSeries *
        ((right.result left.change.next).core.tree.array s).toHahnSeries at formal
    rw [leftEq] at formal
    change ((out.result S).core.tree.array s).toHahnSeries.coeff 0 = 1
    rw [formal, (complementary_orders _ _ 0 (uPos s) (by rw [neg_zero]; exact positive s)).2, neg_zero]
    exact (congrArg₂ (· * ·) (uOne s) (zero s)).trans (one_mul _)⟩

theorem Correction.recover (calculus : Packages.FormulaPacketClosure source)
    (test : Correction E (some f)) (ν : Space E.m) :
    Correction E (some (f.recoverUnit ν)) := by
  have good : Stage.wellFormed E.slots E.anchors (f.recoverUnit ν) := ⟨⟨test.formed, trivial⟩, trivial⟩
  obtain ⟨u, h, _, uOk, uPos, uOne⟩ := test
  obtain rfl := eq_of_heq h
  obtain ⟨ok, _, _⟩ := (calculus.1 E).1 _ good
  exact ⟨_, HEq.rfl, good, ok, PacketFormula.recoverUnit_coefficients E.slots E.anchors u ν
    (Option.some_get uOk).symm uPos uOne (Option.some_get ok).symm⟩

#print axioms PacketFormula.recoverUnit_value
#print axioms PacketFormula.recoverUnit_coefficients
#print axioms Correction.formed
#print axioms Correction.mul
#print axioms Correction.recover

end Hilbert16.CleanRoom
