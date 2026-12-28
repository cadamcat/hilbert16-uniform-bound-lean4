import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
/-! # The finite request for the angular trials of an analytic operation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- The trial request carries the operand's words and transitions, with the
auxiliary gap transitions needed by the angular estimate. Its retained angles
leave room to serve the original contours, and its backstep covers the trial's
earlier physical cut.
Source: `03-separation.tex:91–147`; `04-calculus.tex:40–77,494–537,795–855`. -/
def cleanupProbe (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    PacketRequest m n k b :=
  { R.withBandGapTransitions.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative) with
    maximumJoinEpsilon := fun j => if j ∈ R.retainedJoins then 4 * R.maximumJoinEpsilon j else 1
    maximumJoinEpsilon_positive := by
      intro j
      split
      · exact mul_pos (by norm_num) (R.maximumJoinEpsilon_positive j)
      · exact one_pos }

theorem cleanupProbe_retainedAngle (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {j : Fin m} (held : j ∈ R.retainedJoins) :
    (cleanupProbe R nonnegative).maximumJoinEpsilon j = 4 * R.maximumJoinEpsilon j :=
  ite_eq_left held

theorem cleanupProbe_unselectedAngle (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    {j : Fin m} (fresh : j ∉ R.retainedJoins) :
    (cleanupProbe R nonnegative).maximumJoinEpsilon j = 1 :=
  ite_eq_right fresh

/-- Only the retained input angles enter the probe. The unselected output
angles may be capped after the probe's working request is available. -/
theorem cleanupProbe_congr_angles (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (angles : Fin m → ℝ) (positive : ∀ j, 0 < angles j)
    (held : ∀ j ∈ R.retainedJoins, angles j = R.maximumJoinEpsilon j) :
    cleanupProbe { R with maximumJoinEpsilon := angles, maximumJoinEpsilon_positive := positive } nonnegative =
      cleanupProbe R nonnegative := by
  have same : (fun j => if j ∈ R.retainedJoins then 4 * angles j else 1) =
      fun j => if j ∈ R.retainedJoins then 4 * R.maximumJoinEpsilon j else 1 := by
    funext j
    by_cases hj : j ∈ R.retainedJoins
    · simp only [ite_eq_left hj, held j hj]
    · simp only [ite_eq_right hj]
  simp only [cleanupProbe, PacketRequest.withBandGapTransitions, PacketRequest.withBackstep, same]

/-- The probe's finite class is chosen before its angles and backstep. -/
theorem cleanupProbe_sameBeforeCeiling (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    R.withBandGapTransitions.SameBeforeCeiling (cleanupProbe R nonnegative) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Adding the probe controls keeps every requested word and every transition
with its original budget. The native selector also receives the auxiliary
zero-prefix gaps on both sides. -/
theorem cleanupProbe_demands (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve) :
    GapTransitionsAtBands (cleanupProbe R nonnegative) ∧ R.derivatives ⊆ (cleanupProbe R nonnegative).derivatives ∧
      ∀ t ∈ R.transitions, t ∈ (cleanupProbe R nonnegative).transitions :=
  ⟨withBandGapTransitions_gaps R, Finset.Subset.rfl, fun _ mem => List.mem_append_left _ mem⟩

/-- A quarter of the probe's retained-angle ceiling serves as a ceiling for
the original retained angles. -/
theorem cleanupProbe_belowCeiling (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (ceiling : Fin m → ℝ)
    (below : ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling j / 4) :
    ∀ j ∈ (cleanupProbe R nonnegative).retainedJoins, (cleanupProbe R nonnegative).maximumJoinEpsilon j ≤ ceiling j := by
  intro j hj
  rw [cleanupProbe_retainedAngle R nonnegative (show j ∈ R.retainedJoins from hj)]
  linarith only [below j hj]

/-- At retained joins the native probe keeps its prescribed angles. With
the numerical room fit at the remaining bands, its working request serves
the original contours and the full earlier reserve. -/
theorem cleanupProbe_workingFit {R W : PacketRequest m n k b} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    (working : (cleanupProbe R nonnegative).Refines W)
    (keeps : ∀ j ∈ (cleanupProbe R nonnegative).retainedJoins,
      W.maximumJoinEpsilon j = (cleanupProbe R nonnegative).maximumJoinEpsilon j)
    (unselected : ∀ j ∉ R.retainedJoins, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) :
    R.backstep + reserve ≤ W.backstep ∧ ∀ j, 4 * R.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, backstep, _, _, _⟩ := working
  refine ⟨backstep, fun j => ?_⟩
  by_cases held : j ∈ R.retainedJoins
  · exact ((keeps j held).trans (cleanupProbe_retainedAngle R nonnegative held)).ge
  · exact unselected j held

/-- Put the selected probe under the frame's ceiling before choosing its
working request. This only changes the numerical angles.
Source: `03-separation.tex:91–147`; `04-calculus.tex:40–77,795–855`. -/
def cleanupProbeAtFrameCeiling (R : PacketRequest m n k b) {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) : PacketRequest m n k b :=
  { cleanupProbe R nonnegative with
    maximumJoinEpsilon := fun j => min ((cleanupProbe R nonnegative).maximumJoinEpsilon j) (ceiling j)
    maximumJoinEpsilon_positive := fun j => lt_min ((cleanupProbe R nonnegative).maximumJoinEpsilon_positive j) (positive j) }

theorem cleanupProbeAtFrameCeiling_sameBeforeCeiling (R : PacketRequest m n k b) {reserve : ℝ}
    (nonnegative : 0 ≤ reserve) (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j) :
    R.withBandGapTransitions.SameBeforeCeiling (cleanupProbeAtFrameCeiling R nonnegative ceiling positive) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- At retained joins the frame ceiling leaves the required fourfold
clearance when the original angles lie below a quarter of that ceiling. -/
theorem cleanupProbeAtFrameCeiling_retainedAngle (R : PacketRequest m n k b) {reserve : ℝ}
    (nonnegative : 0 ≤ reserve) (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j)
    {j : Fin m} (held : j ∈ R.retainedJoins) (fit : R.maximumJoinEpsilon j ≤ ceiling j / 4) :
    (cleanupProbeAtFrameCeiling R nonnegative ceiling positive).maximumJoinEpsilon j = 4 * R.maximumJoinEpsilon j := by
  change min ((cleanupProbe R nonnegative).maximumJoinEpsilon j) (ceiling j) = _
  rw [cleanupProbe_retainedAngle R nonnegative held]
  exact min_eq_left (by linarith only [fit])

/-- The selected working request inherits the cap of the probe. -/
theorem cleanupProbeAtFrameCeiling_working {R W : PacketRequest m n k b} {reserve : ℝ}
    {nonnegative : 0 ≤ reserve} {ceiling : Fin m → ℝ} {positive : ∀ j, 0 < ceiling j}
    (working : (cleanupProbeAtFrameCeiling R nonnegative ceiling positive).Refines W) :
    ∀ j, W.maximumJoinEpsilon j ≤ ceiling j :=
  fun j => (working.2.2.2.2.2.1 j).trans (min_le_right _ _)

/-- Capping the probe by the frame's ceiling depends only on the probe
request, so tightening the unselected output angles keeps this cap. -/
theorem cleanupProbeAtFrameCeiling_congr {R R' : PacketRequest m n k b}
    {reserve : ℝ} (nonnegative : 0 ≤ reserve) (ceiling : Fin m → ℝ) (positive : ∀ j, 0 < ceiling j)
    (same : cleanupProbe R nonnegative = cleanupProbe R' nonnegative) :
    cleanupProbeAtFrameCeiling R nonnegative ceiling positive =
      cleanupProbeAtFrameCeiling R' nonnegative ceiling positive := by
  simp only [cleanupProbeAtFrameCeiling, same]

#print axioms cleanupProbeAtFrameCeiling_congr
#print axioms cleanupProbeAtFrameCeiling_sameBeforeCeiling
#print axioms cleanupProbeAtFrameCeiling_retainedAngle
#print axioms cleanupProbeAtFrameCeiling_working

#print axioms cleanupProbe_congr_angles
#print axioms cleanupProbe_sameBeforeCeiling
#print axioms cleanupProbe_demands
#print axioms cleanupProbe_belowCeiling
#print axioms cleanupProbe_workingFit

end Hilbert16.CleanRoom.PositiveAnalytic
