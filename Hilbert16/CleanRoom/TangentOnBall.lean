import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ComparedTangent
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutForwardJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TangentAtAnchor
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Derivative comparison in the independent neighborhood

The comparison ball and both domain tests use the same frozen
input. Assembly preserves this slice and has operator norm at most
one. The completed square also has a bounded second derivative,
so its tangent varies by the radius times a constant.
Source: `05-elimination.tex:319–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw accuracy budget cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e r}
  {proj : CommonInputs J I 1} {p : CommonInputs D E R.mode.fresh} {time : ℕ → ℕ}
  {ρ : ℕ → ℝ} {γ : Fin cnt → Space D.m}

theorem Layout.forward_variation (M : Layout V e r)
    (center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (room : RoomIn E.anchors.point ρ pw (frozenSlice V.oldFree E.anchors.point)
      E.field.core.realDomain) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ᶠ i in atTop, ∀ x ∈ ball (M.anchor i) (c * ρ i ^ pw),
      x ∈ M.domain i ∧ ‖fderiv ℝ (M.output i) x‖ ≤ B ∧
      ‖fderiv ℝ (M.square i) (M.anchor i) - fderiv ℝ (M.square i) x‖ ≤ B * ρ i ^ pw := by
  have tr := (Tracks.self tendsto_id E.anchors.ordinary_converges).congr center
  obtain ⟨c, B, hc, hB, jets⟩ := M.forward_jets (time := id) (point := M.anchor) 2 tr unit
    (room.congr_frozen center)
  refine ⟨min c 1, B, lt_min hc one_pos, hB, ?_⟩
  filter_upwards [unit, jets] with i hu hj x hx
  have pos := pow_pos hu.1 pw
  have mem := ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left c 1) pos.le) hx
  refine ⟨(hj x mem).1, ?_, ?_⟩
  · rw [← norm_iteratedFDeriv_one]
    exact ((hj x mem).2.2 1 le_rfl (by decide)).2
  · have variation := (convex_ball (M.anchor i) (c * ρ i ^ pw)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ (M.square i))
      (fun z hz => ((hj z hz).2.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
      (fun z hz => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact ((hj z hz).2.2 2 (by decide) le_rfl).1)
      mem (mem_ball_self (mul_pos hc pos))
    apply variation.trans
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    rw [← dist_eq_norm, dist_comm]
    exact (mem_ball.mp hx).le.trans (mul_le_of_le_one_left pos.le (min_le_right _ _))

namespace LiftRequest

theorem compared.tangent_on_ball
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (hits : C.Hits) (le : 1 + accuracy ≤ budget) :
    ∃ c B K : ℝ, 0 < c ∧ 0 < B ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ x ∈ ball (M.anchor i) (c * V.hitScale ρ i ^ pw),
        x ∈ M.domain i ∧ ‖fderiv ℝ (M.output i) x‖ ≤ B ∧
        ‖fderiv ℝ (M.square i) (M.anchor i) - fderiv ℝ (M.square i) x‖ ≤ B * V.hitScale ρ i ^ pw ∧
        ∀ v j, |M.tangent i x v (R.ambientSlot j) -
          L.tangent (time i) (R.dropParameter x) (R.dropParameter v) j| ≤
          K * V.hitScale ρ i ^ accuracy * ‖v‖ := by
  have aligned := row.final_anchor
  obtain ⟨retain, clock, _, index, keep, lower, _, _, unit, slots, inputs⟩ := row
  obtain ⟨_, _, _, room, old, _⟩ := slots
  have center : ∀ᶠ i in atTop, M.assemble i (M.anchor i) = E.anchors.point i := by
    filter_upwards [aligned] with i hi
    exact M.assemble_anchor_of_free i (R.start_free_of_tracking V retain clock hits p i (time i) (index i) hi)
  obtain ⟨a, B, ha, hB, forward⟩ := M.forward_variation center unit room
  obtain ⟨d, hd, domain⟩ := old
  have nn := unit.mono fun _ h => h.1.le
  obtain ⟨c, K, hc, hK, near⟩ := NearIn.uniform
    (f := fun j _ x => proj.project (V.atStart x) j)
    (g := fun j _ x => C.atStart (p.project x) j)
    (InputsNear.all_coordinates (V := V) (C := C) (R := R) inputs nn le) nn
  refine ⟨min a (min c d), B, K, lt_min ha (lt_min hc hd), hB, hK, ?_⟩
  filter_upwards [near, center, domain, forward, unit] with i hi hz ho hf hu x hx
  have pos := pow_nonneg hu.1.le pw
  obtain ⟨here, recs, variation⟩ :=
    hf x (ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) pos) hx)
  refine ⟨here, recs, variation, fun v j => ?_⟩
  have mem : M.assemble i x ∈
      region E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point) (min c d) i := by
    refine ⟨?_, fun j => ?_⟩
    · rw [← hz]
      exact (M.assemble_dist i x (M.anchor i)).trans_lt
        ((mem_ball.mp hx).trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) pos))
    · rw [← hz]
      exact M.assemble_free i x (M.anchor i) j
  have there : R.dropParameter x ∈ L.domain (time i) := by
    change L.assemble (time i) (R.dropParameter x) ∈ D.field.core.realDomain
    rw [← R.project_assemble thick p keep perm clock index, p.project_eq_select]
    exact ho (mem_region_of_le pos (min_le_right _ _) mem)
  obtain ⟨f, g, bound⟩ := hi _ (mem_region_of_le pos (min_le_left _ _) mem) j
  exact tangent_error thick keep perm lower clock index here there j (f.sub g)
    (bound 1 le_rfl) v

#print axioms Layout.forward_variation
#print axioms compared.tangent_on_ball

end LiftRequest
end Hilbert16.CleanRoom
