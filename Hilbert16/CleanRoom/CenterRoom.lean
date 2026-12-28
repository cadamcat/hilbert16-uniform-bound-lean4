import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # Rooms of the center at displaced added free inputs

The layout bounds of a center calculation put a power ball about each
hit into the room of its final chart, at the retained old free inputs.
Every point of the final chart with those old free inputs and close
to the hit is assembled from its own layout coordinates, so it lies in
the room. Every earlier prefix then contains its free inputs.
Source: `05-elimination.tex:96–98,495–506,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

/-- Every prefix of a history is earlier than its endpoint. -/
theorem Endpoint.atStep_earlier (Z : Endpoint source) (j : ℕ) : (Z.atStep j).Earlier Z := by
  unfold Endpoint.atStep
  cases h : Z.path[j]? with
  | none => exact Or.inl rfl
  | some p => exact Endpoint.before_earlier (List.mem_of_getElem? h)

namespace Layout

variable (L : Layout C e r)

/-- A point of the final chart whose old free inputs are those of the
hit is assembled from its own layout coordinates. -/
theorem assemble_of_old (h : C.Hits) (a : ℕ) (y : Space (E.n + E.k))
    (old : ∀ j, y (Fin.natAdd E.n (C.oldFree j)) =
      E.anchors.point a (Fin.natAdd E.n (C.oldFree j))) :
    L.assemble a (fun i => y (L.perm (Fin.castAdd X.k i))) = y := by
  funext i
  obtain ⟨i, rfl⟩ := L.perm.surjective i
  simp only [assemble, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right, L.old, old j, ← h.exact_hit, h.explicit _ (E.anchors.admissible a)]
    rfl

/-- The layout bounds put every point of the final chart with the old
free inputs of the hit and within the source power ball into its room. -/
theorem room_of_bounds (h : C.Hits) {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers}
    {accuracy : Option ℕ} (bounds : L.Bounds ρ order powers accuracy) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, ∀ y : Space (E.n + E.k),
      (∀ j, y (Fin.natAdd E.n (C.oldFree j)) =
        E.anchors.point a (Fin.natAdd E.n (C.oldFree j))) →
      dist y (E.anchors.point a) < c * ρ a ^ powers.availableSource →
      y ∈ E.field.core.realDomain := by
  obtain ⟨c, a₀, a₁, K, hc, -, -, -, ev⟩ := bounds
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev] with a ha y old near
  have sub := ha.1
  let z : Space (X.n + e) := fun i => y (L.perm (Fin.castAdd X.k i))
  have hz : z ∈ ball (L.anchor a) (c * ρ a ^ powers.availableSource) := by
    rw [mem_ball]
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) near
    exact dist_le_pi_dist y (E.anchors.point a) (L.perm (Fin.castAdd X.k i))
  have mem := sub hz
  simp only [domain, mem_preimage] at mem
  rwa [L.assemble_of_old h a y old] at mem

/-- Every earlier prefix contains in its free domain the free inputs
with the old free inputs of the hit and added free inputs within the
source power ball. -/
theorem free_of_bounds (h : C.Hits) {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers}
    {accuracy : Option ℕ} (bounds : L.Bounds ρ order powers accuracy)
    (positive : ∀ᶠ a in atTop, 0 < ρ a) {U : Endpoint source} (hU : U.Earlier E) :
    ∃ (hk : U.k = E.k) (c : ℝ), 0 < c ∧ ∀ᶠ a in atTop, ∀ v : Space E.k,
      (∀ j, v (C.oldFree j) = E.anchors.point a (Fin.natAdd E.n (C.oldFree j))) →
      (∀ j, dist (v j) (E.anchors.point a (Fin.natAdd E.n j)) <
        c * ρ a ^ powers.availableSource) →
      (fun j : Fin U.k => v (Fin.cast hk j)) ∈ U.field.core.freeDomain := by
  obtain ⟨hk, sub⟩ := hU.free_subset
  obtain ⟨c, hc, room⟩ := L.room_of_bounds h bounds
  refine ⟨hk, c, hc, ?_⟩
  filter_upwards [room, positive] with a ha hρ v old near
  let y : Space (E.n + E.k) :=
    Fin.append (fun j => E.anchors.point a (Fin.castAdd E.k j)) v
  have hy : y ∈ E.field.core.realDomain := by
    refine ha y (fun j => ?_) ?_
    · simp only [y, Fin.append_right]
      exact old j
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

#print axioms Endpoint.atStep_earlier
#print axioms Layout.assemble_of_old
#print axioms Layout.room_of_bounds
#print axioms Layout.free_of_bounds

end Hilbert16.CleanRoom
