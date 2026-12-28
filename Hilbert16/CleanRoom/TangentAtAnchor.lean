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
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartFree
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
/-! # The uniform derivative comparison at the independent anchors

Alignment identifies the lower independent input without any
derivative estimate. The order-one comparison on the cut ball
then gives all selected derivatives with the same power error.
Source: `05-elimination.tex:319–352,383–400,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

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

theorem dropParameter_anchor (thick : R.mode.fresh = 1) (keep : p.retains)
    (perm : M.perm = thicknessOrder thick p) {i t : ℕ}
    (aligned : p.project (E.anchors.point i) = D.anchors.point t) :
    R.dropParameter (M.anchor i) = L.anchor t := by
  funext j
  have eq := congrFun aligned (L.perm (Fin.castAdd Y.k j))
  rw [p.project_position] at eq
  induction j using Fin.addCases with
  | left j =>
    rw [← thicknessOrder_lower p thick keep, ← perm] at eq
    rw [R.dropParameter_apply, Fin.append_left]
    exact eq
  | right j =>
    rw [← thicknessOrder_extra p thick keep, ← perm] at eq
    rw [R.dropParameter_apply, Fin.append_right]
    exact eq

theorem compared.tangent_at_projection {e' r' : ℕ} {N : Layout V e' r'}
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (place : Space (X.n + e') →L[ℝ] Space (Y.n + e))
    (assemble : ∀ i z, p.project (N.assemble i z) = L.assemble (time i) (place z))
    (atHit : ∀ᶠ i in atTop, place (N.anchor i) = L.anchor (time i))
    (hits : C.Hits) (le : 1 + accuracy ≤ budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ v j,
      |N.tangent i (N.anchor i) v (R.ambientSlot j) -
        L.tangent (time i) (L.anchor (time i)) (place v) j| ≤
          K * V.hitScale ρ i ^ accuracy * ‖v‖ := by
  have aligned := row.final_anchor
  obtain ⟨retain, clock, _, index, keep, lower, _, _, unit, _, inputs⟩ := row
  have nn := unit.mono fun _ h => h.1.le
  obtain ⟨c, K, hc, hK, near⟩ := NearIn.uniform
    (f := fun j _ x => proj.project (V.atStart x) j)
    (g := fun j _ x => C.atStart (p.project x) j)
    (InputsNear.all_coordinates (V := V) (C := C) (R := R) inputs nn le) nn
  refine ⟨K, hK, ?_⟩
  filter_upwards [near, aligned, unit, atHit] with i hi ha hu selected v j
  have center := N.assemble_anchor_of_free i
    (R.start_free_of_tracking V retain clock hits p i (time i) (index i) ha)
  have here : N.anchor i ∈ N.domain i := by
    change N.assemble i (N.anchor i) ∈ E.field.core.realDomain
    rw [center]
    exact E.anchors.admissible _
  have there : L.anchor (time i) ∈ L.domain (time i) := by
    change L.assemble (time i) (L.anchor (time i)) ∈ D.field.core.realDomain
    rw [L.assemble_anchor hits]
    exact D.anchors.admissible _
  have mem : N.assemble i (N.anchor i) ∈
      region E.anchors.point (V.hitScale ρ) pw (frozenSlice V.oldFree E.anchors.point) c i := by
    rw [center]
    exact ⟨mem_ball_self (mul_pos hc (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  obtain ⟨f, g, bound⟩ := hi _ mem j
  rw [← selected] at there ⊢
  exact tangent_error_of_projection place lower (assemble i) here there j (f.sub g)
    (bound 1 le_rfl) v

theorem compared.tangent_at_anchor
    (row : R.compared V C.earlier (Or.inl rfl : D.Earlier D) p proj time ρ pw budget γ)
    (thick : R.mode.fresh = 1) (perm : M.perm = thicknessOrder thick p)
    (hits : C.Hits) (le : 1 + accuracy ≤ budget) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ v j,
      |M.tangent i (M.anchor i) v (R.ambientSlot j) -
        L.tangent (time i) (L.anchor (time i)) (R.dropParameter v) j| ≤
          K * V.hitScale ρ i ^ accuracy * ‖v‖ := by
  have aligned := row.final_anchor
  have clock := row.2.1
  have idx := row.2.2.2.1
  have keep := row.2.2.2.2.1
  exact row.tangent_at_projection R.dropParameter
    (R.project_assemble thick p keep perm clock idx)
    (aligned.mono fun _ ha => dropParameter_anchor thick keep perm ha) hits le

#print axioms dropParameter_anchor
#print axioms compared.tangent_at_projection
#print axioms compared.tangent_at_anchor

end Hilbert16.CleanRoom.LiftRequest
