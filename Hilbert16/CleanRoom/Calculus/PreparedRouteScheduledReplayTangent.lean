import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRecordColumn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAllColumns
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayBlocks
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFeedback
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySchur
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The compensated tangent in the independent coordinates -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledComparedLift

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {w : Fin (p.before.d+1)} {extra order target : ℕ} {X : ScheduledTransverseInput p.before D w extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (R : ScheduledComparedLift E D p X ν r s order target)

open ContinuousLinearMap

variable {q d : ℕ}

/-- Independent coordinates for a lower physical block, its
retained records, and one new direction. The remaining coordinates
are unchanged inputs of the completed map. The hypotheses here
are equalities of indices and linear input maps.
Source: `05-elimination.tex:233–245,333–345,367–381`. -/
structure Coordinates (q d : ℕ) where
  includeInputs : Space q × ℝ →L[ℝ] Space (R.result.n+R.result.k)
  unit : ‖includeInputs‖ ≤ 1
  lower : Fin q → Fin (p.before.n+p.before.k)
  records : Fin d → Fin (p.before.n+p.before.k)
  old : ∀ j, retainedRow p (lower j)
  kept : ∀ j, retainedRow p (records j)
  direct : Space (D.n+D.k)
  fixed_axis : direct (Fin.castAdd D.k X.axis) = 0
  fixed_lower : ∀ j, direct (row X (lower j)) = 0
  cover : ∀ a : Fin (D.n+D.k),
    a = Fin.castAdd D.k X.axis ∨
    (∃ j, a = row X (lower j)) ∨
    (∃ j, a = row X (records j)) ∨
    (∃ (i : Fin D.n) (l : Fin R.result.n), a = Fin.castAdd D.k i ∧ i.val = l.val ∧ i.val < extra ∧
      ∀ v, includeInputs v (Fin.castAdd R.result.k l) = v.2 * direct a) ∨
    (∃ i : Fin D.k, a = Fin.natAdd D.n i ∧
      ∀ v, includeInputs v (Fin.natAdd R.result.n (R.complete.oldFree i)) = v.2 * direct a)

private theorem component {a : Fin (D.n+D.k)} {idx : Fin (R.result.n+R.result.k)}
    {x : Space (R.result.n+R.result.k)} (hx : x ∈ R.result.field.core.realDomain)
    (read : ∀ y ∈ R.result.field.core.realDomain, R.complete.map y a = y idx)
    (v : Space (R.result.n+R.result.k)) : fderiv ℝ R.complete.map x v a = v idx := by
  let L : Space (D.n+D.k) →L[ℝ] ℝ := .proj a
  let J : Space (R.result.n+R.result.k) →L[ℝ] ℝ := .proj idx
  have eq : L ∘ R.complete.map =ᶠ[𝓝 x] J := by
    filter_upwards [R.result.field.core.realDomain_open.mem_nhds hx] with y hy
    exact read y hy
  have diff := L.hasFDerivAt.comp x (R.complete.analytic x hx).differentiableAt.hasFDerivAt
  exact congrArg (fun A : Space (R.result.n+R.result.k) →L[ℝ] ℝ => A v)
    (diff.fderiv.symm.trans (eq.fderiv_eq.trans J.hasFDerivAt.fderiv))

namespace Coordinates

variable {R} (C : R.Coordinates q d)

/-- A retained exogenous coordinate may itself move. Subtract
the direct response before measuring the record error. -/
def reference : Space d := fun j => C.direct (row X (C.records j))

def lowerBlock (x : Space (R.result.n+R.result.k)) := R.replayBlock x C.includeInputs C.lower
def recordBlock (x : Space (R.result.n+R.result.k)) := R.replayBlock x C.includeInputs C.records
def lastRow (x : Space (R.result.n+R.result.k)) := fderiv ℝ R.transverse x ∘L C.includeInputs

theorem before_axis {i : Fin (p.before.n+p.before.k)} (ok : retainedRow p i) :
    row X i ≠ Fin.castAdd D.k X.axis := by
  have last := X.last
  have size := X.size
  induction i using Fin.addCases with
  | left j =>
    have early := ok j rfl
    simp only [row, selectIndex, Fin.addCases_left, Ne, Fin.ext_iff, Fin.val_castAdd, shifted]
    omega
  | right j =>
    simp only [row, selectIndex, Fin.addCases_right, Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    omega

/-- After fixing the lower physical output, the error left after
subtracting the direct parameter and the actual transverse
variation is bounded by the difference from the prescribed record column.
Source: `05-elimination.tex:333–345,354–381`. -/
theorem compensation (form : ScheduledRatio r) {x : Space (R.result.n+R.result.k)}
    (hx : x ∈ R.result.field.core.realDomain)
    (regular : (C.lowerBlock x ∘L inl ℝ (Space q) ℝ).IsInvertible) :
    let v := scheduledCompensation (C.lowerBlock x)
    let e := Pi.single (Fin.castAdd D.k X.axis) (1 : ℝ)
    ‖fderiv ℝ R.complete.map x (C.includeInputs v) - C.direct - C.lastRow x v • e‖ ≤
      ‖C.recordBlock x v - C.reference‖ := by
  intro v e
  have one : v.2 = 1 := rfl
  have zero : C.lowerBlock x v = 0 := scheduled_compensates _ regular
  have onAxis : C.lastRow x v =
      fderiv ℝ R.complete.map x (C.includeInputs v) (Fin.castAdd D.k X.axis) :=
    (R.transverse_derivative form x hx _).1
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases axis : a = Fin.castAdd D.k X.axis
  · subst a
    simp only [e, Pi.single_eq_same, mul_one, C.fixed_axis, sub_zero, onAxis, sub_self, norm_zero]
    exact norm_nonneg _
  rw [show e a = 0 from Pi.single_eq_of_ne axis _, mul_zero, sub_zero]
  rcases C.cover a with last | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, l, rfl, eq, lt, h⟩ | ⟨i, rfl, h⟩
  · exact (axis last).elim
  · rw [C.fixed_lower, sub_zero]
    change ‖C.lowerBlock x v j‖ ≤ _
    rw [zero, Pi.zero_apply, norm_zero]
    exact norm_nonneg _
  · exact norm_le_pi_norm (C.recordBlock x v - C.reference) j
  · have eq' := component R (x := x) (a := Fin.castAdd D.k i) (idx := Fin.castAdd R.result.k l) hx
      (fun y _ => (R.extra_coordinates i l eq lt).1 y) (C.includeInputs v)
    rw [eq', h, one, one_mul, sub_self, norm_zero]
    exact norm_nonneg _
  · have eq' := component R (x := x) (a := Fin.natAdd D.n i) (idx := Fin.natAdd R.result.n (R.complete.oldFree i))
      hx (fun y hy => R.complete.free_input y hy i) (C.includeInputs v)
    rw [eq', h, one, one_mul, sub_self, norm_zero]
    exact norm_nonneg _

#print axioms before_axis
#print axioms compensation

end Coordinates

end Hilbert16.CleanRoom.Route.ScheduledComparedLift
