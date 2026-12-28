import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestStore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawLiveFormation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Leading divisions at scheduled formula stores -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The selected formation reader for multiplication by a scale
monomial pays its shifted exponent and the matching signed
coefficients on the actual field returned by formation.
Source: `04-calculus.tex:197–205,223–264,561–586`; `05-elimination.tex:687–705`. -/
theorem ScheduledPreparedFormationOn.shift_read (formation : ScheduledPreparedFormationOn source)
    (E : ScheduledPreparedEndpoint source) (i : Fin (E.d+1)) (ν shift : FlagExponent E.m)
    (first : FirstPairedExponent (E.slots i).core ν) :
    ∃ read : ScheduledPreparedState.Reading E.slots E.anchors
        (value E.slots (.mul (.base i) (.monomial (-exponentCoordinates E.m shift)))),
      FirstPairedExponent (read.next.fields read.slot).core (ν-shift) ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff (ν-shift) =
        ((E.slots i).core.tree.array sign).coeff ν := by
  let f : PacketFormula (E.d+1) E.n E.m E.k := .mul (.base i) (.monomial (-exponentCoordinates E.m shift))
  have valid : Stage.wellFormed E.slots E.anchors f := ⟨trivial, trivial⟩
  obtain ⟨read⟩ := formation (ScheduledPreparedRawStack.start E.chain) f valid
  let X := E.slots i
  let Q := read.next.fields read.slot
  have sub : Q.core.realDomain ⊆ X.core.realDomain :=
    read.restriction.real_subset.trans (E.chain.rawReady.2.2.2 i).symm.subset
  have xcut := E.chain.rawReady.2.2.1 i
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
theorem ScheduledPreparedFormationOn.leading_read (formation : ScheduledPreparedFormationOn source)
    (E : ScheduledPreparedEndpoint source) (i : Fin (E.d+1)) (ν : FlagExponent E.m)
    (first : FirstPairedExponent (E.slots i).core ν) :
    ∃ read : ScheduledPreparedState.Reading E.slots E.anchors
        (value E.slots (.mul (.base i) (.monomial (-exponentCoordinates E.m ν)))),
      (read.next.fields read.slot).Positive ∧
      ∀ sign, ((read.next.fields read.slot).core.tree.array sign).coeff 0 =
        ((E.slots i).core.tree.array sign).coeff ν := by
  obtain ⟨read, order, coeff⟩ := ScheduledPreparedFormationOn.shift_read formation E i ν ν first
  rw [sub_self] at order coeff
  exact ⟨read, order.2, coeff⟩

#print axioms ScheduledPreparedFormationOn.shift_read
#print axioms ScheduledPreparedFormationOn.leading_read

end Hilbert16.CleanRoom.Route
