import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingDivision
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The leading exponent and both leading germs after retesting -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.LocalElimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : ScheduledPreparedEndpoint source} {p : ScheduledPreparedRetention E D}
  {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- A matched bounded normalization fixes the two ordinary limiting
germs, even for independently selected reads on the two charts.
Source: `04-calculus.tex:561–586,1121–1133`. -/
theorem SameStage.normalized_coefficients (same : p.SameStage sub compare)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) (g : PacketFormula (D.d + 1) D.n D.m D.k)
    (eq : p.raise f = g)
    (old : ScheduledPreparedState.Reading E.slots E.anchors (value E.slots f))
    (new : ScheduledPreparedState.Reading D.slots D.anchors (value D.slots g))
    (positive : (old.next.fields old.slot).Positive) :
    (new.next.fields new.slot).Positive ∧
      ∀ side, ((new.next.fields new.slot).core.tree.array side).coeff 0 =
        p.coefficientPullback (((old.next.fields old.slot).core.tree.array side).coeff 0) := by
  subst g
  have bound := boundedNear_of_restriction (A := E.anchors) old.restriction old.value_on_result
    (old.next.ready.1.complex old.slot) positive
  have pos := new.positive_of_bound (same.bound f bound)
  obtain ⟨U⟩ := old.ordinary_limit positive
  obtain ⟨W⟩ := new.ordinary_limit pos
  obtain ⟨rU, hrU, hU⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := E.anchors) U old.restriction old.value_on_result
  obtain ⟨rW, hrW, hW⟩ :=
    OrdinaryPacketLimit.uniform_of_restriction (A := D.anchors) W new.restriction new.value_on_result
  have limits := same.matched_ordinary_limits f hrU hrW hU hW
  refine ⟨pos, fun side => ?_⟩
  rw [U.zero_coefficient side, W.zero_coefficient side]
  apply Subtype.ext
  change ((fun t : Space D.n => (W.value t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((fun t : Space D.n => (U.value (t ∘ p.ordinary) : ℂ)) : Germ (𝓝 D.b) ℂ)
  exact Germ.coe_eq.mpr (limits.mono fun _ eq => congrArg Complex.ofReal eq)

/-- Matching real values on an ordinary neighborhood preserves the
first paired exponent and the two corresponding coefficient germs.
Divide by the retained leading monomial on both charts. The first
normalized exponent must be zero since the normalized germ is nonzero.
Source: `04-calculus.tex:1107–1137`; `05-elimination.tex:687–705`. -/
theorem SameStage.leading (same : p.SameStage sub compare)
    (formation : Route.ScheduledPreparedFormationOn source) (i : Fin (E.d + 1))
    (ν : FlagExponent E.m) (first : FirstPairedExponent (E.slots i).core ν) :
    FirstPairedExponent (D.slots (p.slot i)).core (raiseExponent p.node ν) ∧
      ∀ side, ((D.slots (p.slot i)).core.tree.array side).coeff (raiseExponent p.node ν) =
        p.coefficientPullback (((E.slots i).core.tree.array side).coeff ν) := by
  have nz : ¬ (E.slots i).core.tree.array.IsZero := by
    obtain ⟨side, active⟩ := first.1
    exact fun zero => active (zero side ν)
  obtain ⟨μ, firstNew⟩ := first_paired_exponent (D.slots (p.slot i)).core
    (fun zero => nz ((same.array_zero_iff i).mp zero))
  let η := raiseExponent p.node ν
  obtain ⟨old, pos, coeff⟩ := formation.leading_read E i ν first
  obtain ⟨new, shift, shifted⟩ := formation.shift_read D (p.slot i) μ η firstNew
  have neg : extendScaleCoefficient p.node (-exponentCoordinates E.m ν) = -exponentCoordinates D.m η := by
    unfold η raiseExponent
    rw [exponentCoordinates_ofCoordinates]
    funext j
    rw [Pi.neg_apply]
    by_cases hj : j ∈ range p.node
    · obtain ⟨l, rfl⟩ := hj
      simp only [extendScaleCoefficient_old, Pi.neg_apply]
    · rw [extendScaleCoefficient_new _ _ _ hj, extendScaleCoefficient_new _ _ _ hj, neg_zero]
  let f : PacketFormula (E.d + 1) E.n E.m E.k := .mul (.base i) (.monomial (-exponentCoordinates E.m ν))
  let g : PacketFormula (D.d + 1) D.n D.m D.k := .mul (.base (p.slot i)) (.monomial (-exponentCoordinates D.m η))
  have eq : p.raise f = g := by simp only [f, g, raise, PacketFormula.map, neg]
  obtain ⟨posNew, pulled⟩ := same.normalized_coefficients f g eq old new pos
  have order : μ - η = 0 := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨side, active⟩ := first.1
      have zero := (pulled side).symm.trans (shift.2 side 0 h)
      rw [coeff] at zero
      exact active (p.coefficientPullback_injective (zero.trans (map_zero p.coefficientPullback).symm))
    · by_contra! h
      obtain ⟨side, active⟩ := shift.1
      exact active (posNew side _ h)
  rw [order] at shifted
  have equal := sub_eq_zero.mp order
  refine ⟨show FirstPairedExponent (D.slots (p.slot i)).core η from equal ▸ firstNew, fun side => ?_⟩
  change ((D.slots (p.slot i)).core.tree.array side).coeff η = _
  rw [← equal, ← shifted, pulled, coeff]

/-- Evaluate every retained monomial at the current scales, including
the leading monomial used for a numerical width comparison.
Source: `04-calculus.tex:1121–1133`; `05-elimination.tex:687–705`. -/
theorem AtPoint.monomial {x : Space (D.n + D.k)} (atPoint : p.AtPoint x)
    (ν : FlagExponent E.m) :
    D.field.monomial (raiseExponent p.node ν) x = E.field.monomial ν (p.project x) := by
  simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
    extendScaleCoefficient_sum]
  exact congrArg (fun t : ℝ => Real.exp (-t)) (Finset.sum_congr rfl fun j _ =>
    congrArg (exponentCoordinates E.m ν j * ·) (atPoint.scale j))

/-- The selected monomial values agree on the same cofinal clock. -/
theorem SameStage.monomial (same : p.SameStage sub compare) (ν : FlagExponent E.m) :
    ∀ᶠ a in atTop, D.field.monomial (raiseExponent p.node ν) (D.anchors.point a) =
      E.field.monomial ν (E.anchors.point (sub a)) := by
  filter_upwards [same.germs, same.anchors] with a onRoom hit
  rw [onRoom.self_of_nhds.monomial, hit]

#print axioms SameStage.monomial
#print axioms SameStage.normalized_coefficients
#print axioms SameStage.leading

end Hilbert16.CleanRoom.ScheduledPreparedRetention
