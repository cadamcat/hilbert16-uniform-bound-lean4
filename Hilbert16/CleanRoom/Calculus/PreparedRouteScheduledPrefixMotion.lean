import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBackgroundBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
/-! # Actual prefix centers and their perturbations on common products -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedEndpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {order : ℕ} {p : ScheduledPreparedPosition source (E.n+E.k)}

private theorem embed_value {j l : ℕ} {a : Fin k ↪o Fin j} {b : Fin k ↪o Fin l}
    (count : j = l) (same : HEq a b) (i : Fin k) : (a i).val = (b i).val := by
  subst l
  obtain rfl := eq_of_heq same
  rfl

theorem frozen_at_position (member : p ∈ E.path) {x : Space (E.n+E.k)}
    (hx : x ∈ E.field.core.realDomain) (i : Fin k) :
    p.input x (Fin.natAdd p.before.n (p.before.oldFree i)) = x (Fin.natAdd E.n (E.oldFree i)) := by
  obtain ⟨count, on⟩ := Route.scheduled_suffix_free member
  obtain ⟨_, _, _, _, start, _⟩ := E.chain.suffix_map p member
  have eq := p.before.chain.initial_signature
  rw [start] at eq
  have names : HEq E.oldFree p.before.oldFree := E.chain.initial_signature.2.2.2.symm.trans eq.2.2.2
  exact on _ hx _ _ (embed_value count names i)

variable {s : ℕ → ℕ} {z : ℕ → Space (E.n+E.k)}

/-- Evaluate each prefix at its actual center, the image of
the current reference. Perturbations on the fixed-original-free
slice keep the corresponding earlier slice. A single bound on
the derivative works for the whole finite path.
Source: `05-elimination.tex:486–517,528–564`. -/
theorem NearSamples.prefix_motion (near : E.NearSamples s z) (hs : StrictMono s)
    (uncut : E.NoCut) (order : ℕ) {δ : ℕ → ℝ} (pos : ∀ᶠ a in atTop, 0 < δ a)
    (small : Tendsto δ atTop (𝓝 0)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ x ∈ ball (z a) (δ a) ∩ frozenSlice E.oldFree z a,
      ∀ p ∈ E.path, ControlledAt (E := E) p (order+1) K x ∧
        dist (p.input x) (p.input (z a)) ≤ K * dist x (z a) ∧
        p.input x ∈ frozenSlice p.before.oldFree (p.input ∘ z) a := by
  obtain ⟨K, hK, all⟩ := uncut.common_forward (order+1)
  refine ⟨K, hK, ?_⟩
  filter_upwards [near.on_balls hs small all, pos] with a on width x hx p hp
  let V := ball (z a) (δ a) ∩ frozenSlice E.oldFree z a
  have convex : Convex ℝ V := (convex_ball _ _).inter (frozenSlice_convex _ _ _)
  have center : z a ∈ V := ⟨mem_ball_self width, fun _ => rfl⟩
  refine ⟨(on x hx).2 p hp, ?_, ?_⟩
  · have bound (u : Space (E.n+E.k)) (hu : u ∈ V) : ‖fderiv ℝ p.input u‖ ≤ K := by
      rw [← norm_iteratedFDeriv_one]
      exact ((on _ hu).2 p hp).2.2 _ le_rfl (by omega)
    rw [dist_eq_norm, dist_eq_norm]
    exact convex.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => ((on _ hu).2 p hp).2.1.differentiableAt) bound center hx
  · intro j
    exact (frozen_at_position hp (on _ hx).1 j).trans
      ((hx.2 j).trans (frozen_at_position hp (on _ center).1 j).symm)

#print axioms frozen_at_position
#print axioms NearSamples.prefix_motion

end Hilbert16.CleanRoom.ScheduledPreparedEndpoint
