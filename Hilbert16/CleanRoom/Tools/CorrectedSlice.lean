import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.PrefixFreeDrift
/-! Stability of the primitive unit slice under absolute corrections
of its inserted free inputs. Source: `05-elimination.tex:383–400`,
`04-calculus.tex:1121–1125`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A unit slice of a finite free block keeps a half-unit slice after
a correction tending to zero that fixes the original free entries. -/
theorem corrected_unit_slice {k₀ k : ℕ} (free : Fin k₀ ↪o Fin k)
    {old new : ℕ → Space k} {D : Set (Space k)}
    (room : ∀ᶠ a in atTop, ∀ x : Space k, dist x (old a) < 1 →
      (∀ j, x (free j) = old a (free j)) → x ∈ D)
    (small : Tendsto (fun a => new a - old a) atTop (𝓝 0))
    (fixed : ∀ a j, new a (free j) = old a (free j)) :
    ∀ᶠ a in atTop, ∀ x : Space k, dist x (new a) < 1 / 2 →
      (∀ j, x (free j) = new a (free j)) → x ∈ D := by
  have near : ∀ᶠ a in atTop, ‖new a - old a‖ < 1 / 2 :=
    (small.norm).eventually (gt_mem_nhds (by simp : ‖(0 : Space k)‖ < (1 : ℝ) / 2))
  filter_upwards [room, near] with a inside err x hx same
  apply inside x
  · have bound : dist (new a) (old a) < 1 / 2 := by
      rw [dist_eq_norm]
      simpa only [norm_zero] using err
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hx bound).trans_eq (by norm_num))
  · intro j
    exact (same j).trans (fixed a j)

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

open Endpoint in
/-- Apply the unit-slice estimate on the actual clock of the
completed chart. The old free block is read by the earlier prefix's
index and then transported to the current free positions. -/
theorem Endpoint.Earlier.corrected_slice {D E : Endpoint source} (h : D.Earlier E)
    {W : Set (Space D.k)}
    (room : ∀ᶠ a in atTop, ∀ x : Space D.k,
      dist x (D.field.freeInput (D.anchors.point a)) < 1 →
      (∀ j, x (D.oldFree j) = D.field.freeInput (D.anchors.point a) (D.oldFree j)) → x ∈ W) :
    ∃ hk : D.k = E.k,
      ∀ᶠ a in atTop, ∀ x : Space D.k,
        dist x (fun j => E.field.freeInput (E.anchors.point a) (Fin.cast hk j)) < 1 / 2 →
        (∀ j, x (D.oldFree j) = E.field.freeInput (E.anchors.point a) (E.oldFree j)) → x ∈ W := by
  obtain ⟨hk, fixed, drift⟩ := h.freeDrift
  refine ⟨hk, ?_⟩
  let old := fun a => D.field.freeInput (D.anchors.point (D.indexAt E h a))
  let new := fun a (j : Fin D.k) => E.field.freeInput (E.anchors.point a) (Fin.cast hk j)
  have align (j : Fin k) : Fin.cast hk (D.oldFree j) = E.oldFree j := h.oldFree.choose_spec j
  have exactFree (a : ℕ) (j : Fin k) : new a (D.oldFree j) = old a (D.oldFree j) := by
    change E.anchors.point a (Fin.natAdd E.n (Fin.cast hk (D.oldFree j))) =
      D.anchors.point (D.indexAt E h a) (Fin.natAdd D.n (D.oldFree j))
    rw [align]
    exact (fixed j a).symm
  have small : Tendsto (fun a => new a - old a) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have g := drift (Fin.cast hk j)
    simpa only [Fin.cast_cast, Fin.cast_eq_self, new, old, RealPacketField.freeInput, packetFreeInput,
      Pi.sub_apply, Pi.zero_apply] using g
  have out := corrected_unit_slice D.oldFree ((Endpoint.indexAt_strictMono h).tendsto_atTop.eventually room) small exactFree
  filter_upwards [out] with a ha x near same
  apply ha x near
  intro j
  exact (same j).trans (by change _ = E.field.freeInput (E.anchors.point a) (Fin.cast hk (D.oldFree j)); rw [align])

#print axioms corrected_unit_slice
#print axioms Endpoint.Earlier.corrected_slice

end Hilbert16.CleanRoom
