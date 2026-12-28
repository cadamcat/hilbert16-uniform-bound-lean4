import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.PrefixHitRoom
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
/-! # The room of a layout across the free inputs outside a chosen family

A layout holds the free inputs of its base at their values at the anchors. Its
room across the free inputs outside a chosen family is a power ball about the
anchor in the independent coordinates at every value of those free inputs in a
power box about the anchor values, the chosen ones at the anchor. The original
free inputs alone give the room across the added free scales; the whole family
gives the room of the bounds. The rooms of the earlier charts at the slice of
the chosen family follow as they do from the bounds.
Source: `05-elimination.tex:84–98,387–400,425–435,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

namespace Layout

variable (L : Layout C e r)

/-- The room at every value of the free inputs of the base outside a chosen
family in a power box about the anchor values, the chosen ones at the anchor. -/
def RoomAcross {kF : ℕ} (fr : Fin kF → Fin X.k) (ρ : ℕ → ℝ) (π : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, ∀ g : Space X.k,
    (∀ j, g (fr j) = L.frozenValue a (fr j)) →
    (∀ j, dist (g j) (L.frozenValue a j) < c * ρ a ^ π) →
    ∀ z ∈ ball (L.anchor a) (c * ρ a ^ π), L.assembleAt g z ∈ E.field.core.realDomain

/-- The room across the added free scales: the original free inputs are held
at the anchor. -/
def RoomAcrossAdded (ρ : ℕ → ℝ) (π : ℕ) : Prop := L.RoomAcross X.oldFree ρ π

variable {L}

/-- A larger held family has the room of a smaller one. -/
theorem RoomAcross.mono {kF kG : ℕ} {fr : Fin kF → Fin X.k} {fg : Fin kG → Fin X.k} {ρ : ℕ → ℝ} {π : ℕ}
    (room : L.RoomAcross fr ρ π) (covers : ∀ j, ∃ l, fg l = fr j) : L.RoomAcross fg ρ π := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun a ha g held near z hz => ha g (fun j => ?_) near z hz⟩
  obtain ⟨l, hl⟩ := covers j
  rw [← hl]
  exact held l

/-- The bounds give the room with the whole family held. -/
theorem RoomAcross.of_bounds {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) : L.RoomAcross id ρ powers.availableSource := by
  obtain ⟨c, a₀, a₁, K, hc, -, -, -, ev⟩ := bounds
  refine ⟨c, hc, ev.mono fun a ha g held _ z hz => ?_⟩
  have same : g = L.frozenValue a := funext held
  subst same
  exact ha.1 hz

/-- The free inputs of the final chart at the anchors are the frozen values. -/
theorem anchor_oldFree (h : C.Hits) (a : ℕ) (j : Fin X.k) :
    E.anchors.point a (Fin.natAdd E.n (C.oldFree j)) = L.frozenValue a j := by
  have eq := congrFun (L.assemble_of_old h a (E.anchors.point a) (fun _ => rfl)) (L.perm (Fin.natAdd (X.n + e) j))
  simp only [assemble, Equiv.symm_apply_apply, Fin.append_right] at eq
  rw [L.old] at eq
  exact eq.symm

/-- A point of the final chart is assembled from its own coordinates. -/
theorem assembleAt_coordinates (y : Space (E.n + E.k)) :
    L.assembleAt (fun j => y (Fin.natAdd E.n (C.oldFree j))) (fun i => y (L.perm (Fin.castAdd X.k i))) = y := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  simp only [assembleAt, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right, L.old]

/-- The room across the free inputs outside a family puts every point of the
final chart with the chosen free inputs of the hit and within the power ball
into its room. -/
theorem room_of_roomAcross (h : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {ρ : ℕ → ℝ} {π : ℕ}
    (room : L.RoomAcross fr ρ π) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, ∀ y : Space (E.n + E.k),
      (∀ j, y (Fin.natAdd E.n (C.oldFree (fr j))) =
        E.anchors.point a (Fin.natAdd E.n (C.oldFree (fr j)))) →
      dist y (E.anchors.point a) < c * ρ a ^ π →
      y ∈ E.field.core.realDomain := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ev.mono fun a ha y held near => ?_⟩
  have mem := ha (fun j => y (Fin.natAdd E.n (C.oldFree j))) (fun j => ?_) (fun j => ?_)
    (fun i => y (L.perm (Fin.castAdd X.k i))) ?_
  · rwa [L.assembleAt_coordinates y] at mem
  · rw [held j, L.anchor_oldFree h]
  · rw [← L.anchor_oldFree h]
    exact lt_of_le_of_lt (dist_le_pi_dist _ _ _) near
  · rw [mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) near
    exact dist_le_pi_dist y (E.anchors.point a) (L.perm (Fin.castAdd X.k i))

/-- Every earlier prefix contains in its free domain the free inputs with the
chosen free inputs of the hit and the others within the power ball. -/
theorem free_of_roomAcross (h : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {ρ : ℕ → ℝ} {π : ℕ}
    (room : L.RoomAcross fr ρ π) (positive : ∀ᶠ a in atTop, 0 < ρ a) {U : Endpoint source}
    (hU : U.Earlier E) :
    ∃ (hk : U.k = E.k) (c : ℝ), 0 < c ∧ ∀ᶠ a in atTop, ∀ v : Space E.k,
      (∀ j, v (C.oldFree (fr j)) = E.anchors.point a (Fin.natAdd E.n (C.oldFree (fr j)))) →
      (∀ j, dist (v j) (E.anchors.point a (Fin.natAdd E.n j)) < c * ρ a ^ π) →
      (fun j : Fin U.k => v (Fin.cast hk j)) ∈ U.field.core.freeDomain := by
  obtain ⟨hk, sub⟩ := hU.free_subset
  obtain ⟨c, hc, ev⟩ := L.room_of_roomAcross h room
  refine ⟨hk, c, hc, ?_⟩
  filter_upwards [ev, positive] with a ha hρ v held near
  let y : Space (E.n + E.k) := Fin.append (fun j => E.anchors.point a (Fin.castAdd E.k j)) v
  have hy : y ∈ E.field.core.realDomain := by
    refine ha y (fun j => ?_) ?_
    · simp only [y, Fin.append_right]
      exact held j
    · rw [dist_pi_lt_iff (by positivity)]
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [y, Fin.append_left, dist_self]
        positivity
      · simp only [y, Fin.append_right]
        exact near j
  have free := ((E.field.core.real_domain_product y).mp hy).2
  simp only [y, Fin.append_right] at free
  exact sub v free

end Layout

#print axioms Layout.RoomAcross.mono
#print axioms Layout.RoomAcross.of_bounds
#print axioms Layout.anchor_oldFree
#print axioms Layout.assembleAt_coordinates
#print axioms Layout.room_of_roomAcross
#print axioms Layout.free_of_roomAcross

end Hilbert16.CleanRoom
