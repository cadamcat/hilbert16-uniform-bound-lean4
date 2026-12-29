import Hilbert16.Blueprint.CoupledPackets
/-!
# Central geometry of the lateral overlap

A point in both lateral coupled domains lies in both original central
rooms, below both good contours.
Source: 03-separation.tex:114–120,270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem signedHeight_positive_of_nonroot {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} (hj : 0 < j.val) {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) : 0 < signedHeight sign z := by
  have hu : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hz.1
  let previous : Fin m := ⟨j.val - 1, by omega⟩
  have hpstart : (geometry.room sign previous).start < z.re := by
    rw [geometry.common_start]; exact hu
  have hsmall := (geometry.room sign previous).collar_small z.re hpstart
  have henter := geometry.entering_boundary sign j hj z.re hu
  have hlower := hz.2.1
  rw [henter] at hlower
  change (geometry.room sign previous).good z.re -
    (geometry.room sign previous).collarWidth z.re < signedHeight sign z at hlower
  linarith

end Hilbert16.PackageProofs.TerminalIsolation
