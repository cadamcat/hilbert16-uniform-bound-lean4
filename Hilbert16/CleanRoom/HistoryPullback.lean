import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.Root
/-! # Comparisons pulled back along the input map of a history

A comparison on cut balls about the anchors of an earlier stage holds,
read through the input map, on cut balls about the anchors of a later
stage, when the input map carries the later anchors to the earlier
ones, has derivatives of bounded growth and maps slices into slices.
Source: `05-elimination.tex:254–262,319–332,425–435`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

theorem NearIn.pullback {D E : Endpoint source} (h : D.Earlier E) (kept : D.AnchorsKept E h)
    {order accuracy power power' : ℕ} {ρ : ℕ → ℝ}
    {slice : ℕ → Set (Space (D.n + D.k))} {slice' : ℕ → Set (Space (E.n + E.k))}
    {f g : Space (D.n + D.k) → ℝ}
    (near : NearIn D.anchors.point ρ power slice order accuracy (fun _ => f) (fun _ => g))
    (grow : ∀ l, GrowDIn E.anchors.point (ρ ∘ D.indexAt E h) power' slice' order 0
      (fun _ x => D.inputAt E h x l))
    (one : 1 ≤ order) (convex : ∀ i, Convex ℝ (slice' i))
    (anchorIn : ∀ᶠ i in atTop, E.anchors.point i ∈ slice' i)
    (into : ∀ᶠ i in atTop, ∀ x ∈ slice' i, D.inputAt E h x ∈ slice (D.indexAt E h i))
    (le : power ≤ power') (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    NearIn E.anchors.point (ρ ∘ D.indexAt E h) power' slice' order accuracy
      (fun _ x => f (D.inputAt E h x)) (fun _ x => g (D.inputAt E h x)) := by
  have tend := (Endpoint.indexAt_strictMono h).tendsto_atTop
  have unit' : ∀ᶠ i in atTop, 0 < (ρ ∘ D.indexAt E h) i ∧ (ρ ∘ D.indexAt E h) i ≤ 1 :=
    tend.eventually unit
  have near' := near.reindex tend
  have maps : MapsRegions E.anchors.point (ρ ∘ D.indexAt E h) power' slice'
      (D.anchors.point ∘ D.indexAt E h) power (slice ∘ D.indexAt E h)
      (fun _ x => D.inputAt E h x) := by
    refine MapsRegions.of_growDIn one grow convex ?_ into le unit'
    filter_upwards [anchorIn, kept] with i hi hk
    exact ⟨hi, hk⟩
  have pulled := NearIn.comp_right' near' grow maps (by simp) unit'
  simp only [Nat.mul_zero, Nat.sub_zero] at pulled
  exact pulled

#print axioms NearIn.pullback

end Hilbert16.CleanRoom
