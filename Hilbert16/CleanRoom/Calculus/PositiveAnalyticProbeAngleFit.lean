import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeRequest
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
/-! # Fitting the unselected angles to the finite analytic probes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {m n k s : ℕ} {b : Space n}

/-- Once the finite probes are selected, the unselected output angles can
be capped for every probe. The selected joins keep their angles and the
probe request stays fixed.
Source: `03-separation.tex:91–147`; `04-calculus.tex:40–77,795–855`. -/
theorem exists_angles_of_cleanupProbes (R : PacketRequest m n k b) (working : Fin s → PacketRequest m n k b)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (retained : ∀ e j, j ∈ R.retainedJoins → 4 * R.maximumJoinEpsilon j ≤ (working e).maximumJoinEpsilon j) :
    ∃ settled : PacketRequest m n k b, R.SameBeforeCeiling settled ∧ LaterRequestExtension R settled ∧
      (∀ e j, 4 * settled.maximumJoinEpsilon j ≤ (working e).maximumJoinEpsilon j) ∧
      cleanupProbe settled nonnegative = cleanupProbe R nonnegative := by
  let values (j : Fin m) :=
    (Finset.univ : Finset (Fin s)).toList.map (fun e => (working e).maximumJoinEpsilon j / 4)
  let cap (j : Fin m) := (values j).foldr min 1
  have cap0 (j : Fin m) : 0 < cap j := by
    apply foldr_min_one_pos
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact div_pos ((working e).maximumJoinEpsilon_positive j) (by norm_num)
  let angle (j : Fin m) := if j ∈ R.retainedJoins then R.maximumJoinEpsilon j else min (R.maximumJoinEpsilon j) (cap j)
  have held (j : Fin m) (hj : j ∈ R.retainedJoins) : angle j = R.maximumJoinEpsilon j := ite_eq_left hj
  have positive (j : Fin m) : 0 < angle j := by
    unfold angle
    split
    · exact R.maximumJoinEpsilon_positive j
    · exact lt_min (R.maximumJoinEpsilon_positive j) (cap0 j)
  have below (j : Fin m) : angle j ≤ R.maximumJoinEpsilon j := by
    unfold angle
    split
    · exact le_rfl
    · exact min_le_left _ _
  let settled := { R with maximumJoinEpsilon := angle, maximumJoinEpsilon_positive := positive }
  refine ⟨settled, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_,
    cleanupProbe_congr_angles R nonnegative angle positive held⟩
  · refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h, le_rfl, below,
       fun _ h => h, Finset.Subset.rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ h => h⟩,
      fun j hj => (held j hj).ge, fun _ h => h, le_rfl, le_rfl, ?_, fun _ h _ => h⟩
    intro _ mem new
    exact (new mem).elim
  · intro e j
    change 4 * angle j ≤ (working e).maximumJoinEpsilon j
    by_cases hj : j ∈ R.retainedJoins
    · rw [held j hj]
      exact retained e j hj
    · rw [show angle j = min (R.maximumJoinEpsilon j) (cap j) from ite_eq_right hj]
      have capLe : cap j ≤ (working e).maximumJoinEpsilon j / 4 := foldr_min_one_le
        (List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
      linarith only [(min_le_right (R.maximumJoinEpsilon j) (cap j)).trans capLe]

/-- The operand representative supplies its side weight and its finite demands.
The output supplies the backstep and the angles at the retained joins.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–855`. -/
def cleanupProbeInput (representative output : PacketRequest m n k b) : PacketRequest m n k b :=
  { representative with
    backstep := output.backstep
    backstep_positive := output.backstep_positive
    maximumJoinEpsilon := output.maximumJoinEpsilon
    maximumJoinEpsilon_positive := output.maximumJoinEpsilon_positive }

theorem cleanupProbeInput_sameBeforeCeiling (representative output : PacketRequest m n k b) :
    representative.SameBeforeCeiling (cleanupProbeInput representative output) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equal backsteps and retained angles identify the two frame-capped probes. -/
theorem cleanupProbeInput_probe_eq (representative : PacketRequest m n k b)
    {O O' : PacketRequest m n k b} (backstep : O'.backstep = O.backstep)
    (held : ∀ j ∈ representative.retainedJoins, O'.maximumJoinEpsilon j = O.maximumJoinEpsilon j)
    {reserve : ℝ} (nonnegative : 0 ≤ reserve) (ceiling : Fin m → ℝ)
    (positive : ∀ j, 0 < ceiling j) :
    cleanupProbeAtFrameCeiling (cleanupProbeInput representative O') nonnegative ceiling positive =
      cleanupProbeAtFrameCeiling (cleanupProbeInput representative O) nonnegative ceiling positive := by
  apply cleanupProbeAtFrameCeiling_congr
  have sameInput : cleanupProbeInput representative O' =
      { cleanupProbeInput representative O with
        maximumJoinEpsilon := O'.maximumJoinEpsilon
        maximumJoinEpsilon_positive := O'.maximumJoinEpsilon_positive } := by
    simp only [cleanupProbeInput, backstep]
  rw [sameInput]
  exact cleanupProbe_congr_angles _ nonnegative _ _ held

/-- After selecting the native probes and their service weights, fit the
output at its fixed backstep. Every probe remains the one already selected.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,795–855`. -/
theorem exists_controls_of_cleanupProbes (O : PacketRequest m n k b)
    (representative working : Fin s → PacketRequest m n k b) (side : Fin s → ℝ)
    (joins : ∀ e, (representative e).retainedJoins = O.retainedJoins)
    (retained : ∀ e j, j ∈ O.retainedJoins → 4 * O.maximumJoinEpsilon j ≤ (working e).maximumJoinEpsilon j) :
    ∃ settled : PacketRequest m n k b, O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧
      settled.backstep = O.backstep ∧ (∑ e, |side e|) ≤ settled.minimumSideWeight ∧
      (∀ e j, 4 * settled.maximumJoinEpsilon j ≤ (working e).maximumJoinEpsilon j) ∧
      ∀ e {reserve : ℝ} (nonnegative : 0 ≤ reserve) (ceiling : Fin m → ℝ)
        (positive : ∀ j, 0 < ceiling j),
        cleanupProbeAtFrameCeiling (cleanupProbeInput (representative e) settled) nonnegative ceiling positive =
          cleanupProbeAtFrameCeiling (cleanupProbeInput (representative e) O) nonnegative ceiling positive := by
  obtain ⟨angles, shape, later, fits, sameProbe⟩ :=
    exists_angles_of_cleanupProbes O working (reserve := 0) le_rfl retained
  have backstep : angles.backstep = O.backstep := by
    simpa [cleanupProbe, PacketRequest.withBackstep] using congrArg PacketRequest.backstep sameProbe
  let settled := angles.raiseSideWeight (∑ e, |side e|)
  have raise : LaterRequestExtension angles settled := by
    refine ⟨⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, fun _ h => h, le_max_left _ _,
      fun _ => le_rfl, fun _ h => h, Finset.Subset.rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl,
      fun _ h => h⟩, fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl, ?_, fun _ h _ => h⟩
    intro _ old new
    exact (new old).elim
  have raisesOnlySide : angles.SameBeforeCeiling settled :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨settled, shape.trans raisesOnlySide, laterExtension_trans later raise,
    backstep, le_max_right _ _, fits, ?_⟩
  intro e reserve nonnegative ceiling positive
  apply cleanupProbeInput_probe_eq (backstep := backstep)
  intro j hj
  have selected : j ∈ O.retainedJoins := joins e ▸ hj
  exact le_antisymm (later.1.2.2.2.2.2.1 j) (later.2.1 j selected)

#print axioms cleanupProbeInput_sameBeforeCeiling
#print axioms cleanupProbeInput_probe_eq
#print axioms exists_controls_of_cleanupProbes

#print axioms exists_angles_of_cleanupProbes

end Hilbert16.CleanRoom.PositiveAnalytic
