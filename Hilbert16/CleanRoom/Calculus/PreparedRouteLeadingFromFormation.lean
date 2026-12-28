import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalPositive
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteFirstTerm
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaState
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawStack
import Hilbert16.CleanRoom.Calculus.PreparedRouteZeroBase
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The first order from the reached prepared formula itself -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The selected formation reader for multiplication by a scale
monomial pays its shifted exponent and the matching signed
coefficients on the actual field returned by formation.
Source: `04-calculus.tex:197–205,223–264,561–586`; `05-elimination.tex:687–705`. -/
theorem PreparedFormationOn.shift_read (formation : PreparedFormationOn later source)
    (E : PreparedEndpoint later source) (i : Fin (E.d+1)) (ν shift : FlagExponent E.m)
    (first : FirstPairedExponent (E.slots i).core ν) :
    ∃ read : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
        (value E.slots (.mul (.base i) (.monomial (-exponentCoordinates E.m shift)))),
      FirstPairedExponent (read.next.fields read.slot).core (ν-shift) ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff (ν-shift) =
        ((E.slots i).core.tree.array sign).coeff ν := by
  let f : PacketFormula (E.d+1) E.n E.m E.k := .mul (.base i) (.monomial (-exponentCoordinates E.m shift))
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨trivial, trivial⟩
  obtain ⟨read⟩ := formation (PreparedRawStack.start E.chain) f valid
  let X := E.slots i
  let Q := read.next.fields read.slot
  have sub : Q.core.realDomain ⊆ X.core.realDomain :=
    read.restriction.real_subset.trans (E.chain.ready.1.2.2.2 i).symm.subset
  have xcut := E.chain.ready.1.2.2.1 i
  have qScale (x : Space (E.n+E.k)) (hx : x ∈ Q.core.realDomain) :
      Q.core.realScaleFunction x = (E.slots 0).core.realScaleFunction x :=
    realScaleFunction_eq_at _ _ read.restriction.logarithm (congrFun read.restriction.lift x)
      (read.restriction.real_subset hx) hx
  have scale (x : Space (E.n+E.k)) (hx : x ∈ Q.core.realDomain) :
      X.core.realScaleFunction x = Q.core.realScaleFunction x :=
    (realScaleFunction_eq_at _ _ xcut.logarithm (congrFun xcut.lift x)
      (read.restriction.real_subset hx) (sub hx)).trans (qScale x hx).symm
  have background (x : Space (E.n+E.k)) (hx : x ∈ Q.core.realDomain) :
      X.core.realBackgroundFunction x = Q.core.realBackgroundFunction x := by
    have room := read.restriction.real_subset hx
    exact (realBackgroundFunction_eq_at _ _ xcut.background (congrFun xcut.lift x) room (sub hx)).trans
      (realBackgroundFunction_eq_at _ _ read.restriction.background
        (congrFun read.restriction.lift x) room hx).symm
  have normalized (x : Space (E.n+E.k)) (hx : x ∈ Q.core.realDomain) : Q.core.realFunction x =
      (Real.exp (∑ j, exponentCoordinates E.m shift j * Q.core.realScaleFunction x j) : ℂ) * X.core.realFunction x := by
    rw [← Q.core.realFunction_identity x hx, Q.actual x hx, read.value_on_result hx,
      ← X.core.realFunction_identity x (sub hx), X.actual x (sub hx)]
    simp only [f, value, PacketFormula.eval, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg,
      Complex.ofReal_mul]
    rw [RealPacketField.scale_eq_real _ _ (read.restriction.real_subset hx), qScale x hx, mul_comm]
  obtain ⟨order, coeff⟩ :=
    leading_shift_of_scaled_room X.data Q.data sub scale background ν shift first normalized
  exact ⟨read, order, coeff⟩

/-- The selected division by the leading monomial is positive and
reads the actual signed zero coefficients.
Source: `04-calculus.tex:197–205,223–264,561–586`; `05-elimination.tex:687–705`. -/
theorem PreparedFormationOn.leading_read (formation : PreparedFormationOn later source)
    (E : PreparedEndpoint later source) (i : Fin (E.d+1)) (ν : FlagExponent E.m)
    (first : FirstPairedExponent (E.slots i).core ν) :
    ∃ read : (PreparedState.initial (A := E.anchors) E.chain.ready.1).Reading
        (value E.slots (.mul (.base i) (.monomial (-exponentCoordinates E.m ν)))),
      (read.next.fields read.slot).Positive ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
        ((E.slots i).core.tree.array sign).coeff ν := by
  obtain ⟨read, order, coeff⟩ := PreparedFormationOn.shift_read formation E i ν ν first
  rw [sub_self] at order coeff
  exact ⟨read, order.2, coeff⟩

/-- On an exact prepared history the actual leading division of the
formation premise determines the first nonzero homogeneous Taylor order.
Source: `04-calculus.tex:223–264,561–586`; `05-elimination.tex:687–718`. -/
theorem PreparedFormationOn.leadingOrder (formation : PreparedFormationOn later source)
    (E : PreparedEndpoint later source) (hit : E.chain.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (nonzero : ¬ (E.slots 0).core.tree.array.IsZero) : ∃ r, PreparedLeadingOrder E r := by
  let ν := (first_paired_exponent (E.slots 0).core nonzero).choose
  have first : FirstPairedExponent (E.slots 0).core ν := (first_paired_exponent _ nonzero).choose_spec
  obtain ⟨read, positive, coefficient⟩ := formation.leading_read E 0 ν first
  obtain ⟨L⟩ := read.ordinary_limit positive
  have both (sign : Bool) : ((E.slots 0).core.tree.array sign).coeff ν =
      realCoefficientGerm L.value L.analytic_at :=
    (coefficient sign).symm.trans (L.zero_coefficient sign)
  obtain ⟨sign, hsign⟩ := first.1
  have germ : realCoefficientGerm L.value L.analytic_at ≠ 0 := fun h => hsign ((both sign).trans h)
  have zero := E.chain.zero_on_anchors hit rootZero
  have center : L.value E.b = 0 := read.limit_center_zero L (fun a => by
    simp [value, PacketFormula.eval, zero a])
  obtain ⟨j, v, _, lower, top⟩ := first_direction L.analytic_at germ center
  exact ⟨j+1, nonzero, L.value, L.analytic_at, Nat.succ_pos _, both,
    fun p hp => lower p (Nat.le_of_lt_succ hp), v, top⟩

/-- The ranked recursion uses the route's actual formation premise
to classify each reached exact chart. Its remaining construction is
the selected exact successor at each calculated first order.
Source: `05-elimination.tex:618–628,687–729,790–816,1098–1125`. -/
theorem PreparedRouteLaws.exact_of_successors
    (laws : PreparedRouteLaws later source)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (advance : ∀ (E : PreparedEndpoint later source) (r : ℕ), E.chain.Through → E.n ≤ n →
      PreparedLeadingOrder E r → PreparedExactSuccessor E r)
    (E : PreparedEndpoint later source) (hit : E.chain.Through) (dimension : E.n ≤ n) :
    Nonempty (ExactZeroChart P A) :=
  prepared_exact_of_ranked_successors rootZero
    (fun J through _ nonzero => PreparedFormationOn.leadingOrder laws.formation J through rootZero nonzero)
    advance E hit dimension

#print axioms PreparedFormationOn.shift_read
#print axioms PreparedFormationOn.leading_read
#print axioms PreparedFormationOn.leadingOrder
#print axioms PreparedRouteLaws.exact_of_successors

end Hilbert16.CleanRoom.Route
