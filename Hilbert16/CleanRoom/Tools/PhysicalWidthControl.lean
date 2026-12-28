import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPhysicalCosts
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The control width read at the exact original hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I} {ρ η : ℕ → ℝ} {order N : ℕ}
  {L : Layout C e r}

/-- Only the width read at the actual hit enters the prefix and
square-layout bounds; a width may be undefined off its selected clock. -/
theorem Layout.Controlled.weakenWidthAtHits
    (h : L.Controlled D ρ order none)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ C.hitScale η a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 ∧
      (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    L.Controlled (D.weakenWidth N) η order none := by
  obtain ⟨hit,prefixes,records,extra,bounds⟩ := h
  exact ⟨hit,prefixes.weakenWidth floor,records,extra,
    bounds.weakenWidth (floor.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)⟩

/-- A completed calculation controlled by a width also has the
required visible conditioning if the original sample has a fixed
power upper bound in that width. The width is read at the same hits. -/
theorem Layout.Controlled.of_sample_upper
    (h : L.Controlled D ρ order none) (i : Fin (X.d+1))
    (p : ℕ) (hp : 0 < p) {B : ℝ} (hB : 0 < B)
    (units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (positive : ∀ᶠ a in atTop, X.samples i (C.index a) ≠ 0)
    (vanish : Tendsto (fun a => X.samples i (C.index a)) atTop (𝓝 0))
    (upper : ∀ᶠ a in atTop, |X.samples i (C.index a)| ≤ B * (C.hitScale ρ a)^p) :
    L.Controlled (D.weakenWidth 2) (fun a => min 1 |X.samples i (C.clock a)|) order none := by
  let η := fun a => min 1 |X.samples i (C.clock a)|
  have one : Tendsto (fun a => |X.samples i (C.index a)| * B) atTop (𝓝 0) := by
    simpa using vanish.abs.mul_const B
  have abs_result : Tendsto (fun a => |X.samples i (C.index a)|) atTop (𝓝 0) := by
    simpa using vanish.abs
  apply h.weakenWidthAtHits
  filter_upwards [units,positive,abs_result.eventually (gt_mem_nhds zero_lt_one),
    one.eventually (gt_mem_nhds zero_lt_one),upper] with a hu hn hs hsmall hl
  change 0 < min 1 |X.samples i (C.index a)| ∧
    min 1 |X.samples i (C.index a)| ≤ 1 ∧ 0 < C.hitScale ρ a ∧
      C.hitScale ρ a ≤ 1 ∧ (min 1 |X.samples i (C.index a)|)^2 ≤ C.hitScale ρ a
  rw [min_eq_right hs.le]
  refine ⟨abs_pos.mpr hn,hs.le,hu.1,hu.2,?_⟩
  have cmp := pow_le_pow_of_le_one hu.1.le hu.2 hp
  rw [pow_one] at cmp
  calc
    |X.samples i (C.index a)|^2 =
        |X.samples i (C.index a)| * |X.samples i (C.index a)| := sq _
    _ ≤ |X.samples i (C.index a)| * (B * (C.hitScale ρ a)^p) :=
      mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = (|X.samples i (C.index a)| * B) * (C.hitScale ρ a)^p := by ring
    _ ≤ 1 * C.hitScale ρ a :=
      mul_le_mul hsmall.le cmp (pow_nonneg hu.1.le _) (by norm_num)
    _ = _ := one_mul _

#print axioms Layout.Controlled.weakenWidthAtHits
#print axioms Layout.Controlled.of_sample_upper

end Hilbert16.CleanRoom
