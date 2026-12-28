import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSlope
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Recognition of a physical input from its transverse value -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledTransverse

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {i : Fin (D.d+1)} (regular : ScheduledTransverse D i)

include regular in
/-- Equality of the transverse values recovers the last physical
coordinate when all other physical inputs agree. The comparison
uses one fixed ball in the original product.
Source: `05-elimination.tex:233–245,383–400,710–748`. -/
theorem unique_on_balls (uncut : D.NoCut) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.sourceBall r a, ∀ y ∈ D.sourceBall r a,
      (∀ j : Fin D.n, j.val + 1 < D.n → x (Fin.castAdd D.k j) = y (Fin.castAdd D.k j)) →
      (∀ j : Fin D.k, x (Fin.natAdd D.n j) = y (Fin.natAdd D.n j)) →
      (D.slots i).value x = (D.slots i).value y → x = y := by
  obtain ⟨axis, c, last, nz, limit⟩ := regular.partial_limit uncut
  obtain ⟨r, hr, room⟩ := D.source_eventually.mp
    (uncut.source_inside.and (limit.eventually (eventually_ne_nhds nz)))
  refine ⟨r, hr, ?_⟩
  filter_upwards [room] with a on x hx y hy ordinary free same
  let V := D.sourceBall r a
  let f := (D.slots i).value
  have der : ∀ z ∈ V, HasFDerivWithinAt f (fderiv ℝ f z) V z := fun z hz =>
    ((D.slots i).analytic _ ((D.chain.rawReady.2.2.2 i).symm.subset (on _ hz).1)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  obtain ⟨z, middle, equality⟩ := domain_mvt der convex hy hx
  let j := Fin.castAdd D.k axis
  have split : x-y = (x j-y j) • Pi.single j (1 : ℝ) := by
    funext l
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : l = j
    · simp [h]
    rw [Pi.single_eq_of_ne h, mul_zero, sub_eq_zero]
    induction l using Fin.addCases with
    | left b =>
      have ne : b ≠ axis := fun e => h (congrArg (Fin.castAdd D.k) e)
      have := Fin.val_ne_of_ne ne
      exact ordinary _ (by omega)
    | right b => exact free _
  have gap : f x = f y := same
  rw [gap, sub_self, split, map_smul, smul_eq_mul] at equality
  have unique := (on _ (convex.segment_subset hy hx middle)).2
  have zero := (mul_eq_zero.mp equality.symm).resolve_right unique
  rw [zero, zero_smul] at split
  exact sub_eq_zero.mp split

include regular in
theorem recover (uncut : D.NoCut) {s : ℕ → ℕ} (strict : StrictMono s)
    {x y : ℕ → Space (D.n+D.k)} (left : D.NearSamples s x) (right : D.NearSamples s y)
    (ordinary : ∀ᶠ a in atTop, ∀ j : Fin D.n, j.val + 1 < D.n →
      x a (Fin.castAdd D.k j) = y a (Fin.castAdd D.k j))
    (free : ∀ᶠ a in atTop, ∀ j : Fin D.k, x a (Fin.natAdd D.n j) = y a (Fin.natAdd D.n j))
    (same : ∀ᶠ a in atTop, (D.slots i).value (x a) = (D.slots i).value (y a)) :
    x =ᶠ[atTop] y := by
  obtain ⟨r, hr, room⟩ := regular.unique_on_balls uncut
  filter_upwards [strict.tendsto_atTop.eventually room, left _ hr, right _ hr, ordinary, free, same]
    with a h hx hy ho hf eq
  exact h _ hx _ hy ho hf eq

#print axioms unique_on_balls
#print axioms recover

end Hilbert16.CleanRoom.Route.ScheduledTransverse
