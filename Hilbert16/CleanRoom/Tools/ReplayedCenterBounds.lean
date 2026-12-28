import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutRestriction
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.LiftedMemberBounds
import Hilbert16.CleanRoom.Tools.ReplayedCutMemberNear
/-! # The bounds of the replayed center

The replayed member of a block, after its final cut, reads the square and the
output of the block with an identity block for the added input, keeps the
inverse Jacobian bound of the block along the clock of the cut, and has the
power room of the block in the width of the member. When a fixed power of the
width of the member stays below the width of the block along the realization,
the member has the bounds of a center at every record accuracy, with powers
fixed by the order, the powers of the block and that power.
Source: `05-elimination.tex:84–98,184–229,636–673,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- A power room in one width at most one is a power room in any width of which
a fixed power stays below it, at the multiplied power. -/
theorem RoomIn.of_pow_le {d : ℕ} {a : ℕ → Space d} {σ ω : ℕ → ℝ} {pw N q : ℕ}
    {slice : ℕ → Set (Space d)} {U : Set (Space d)} (room : RoomIn a σ pw slice U)
    (le : ∀ᶠ i in atTop, 0 ≤ ω i ∧ ω i ^ N ≤ σ i ∧ σ i ≤ 1) (hq : pw ≤ q) :
    RoomIn a ω (N * q) slice U := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, le] with i hi hle x hx
  refine hi ⟨?_, hx.2⟩
  have σnonneg : 0 ≤ σ i := (pow_nonneg hle.1 N).trans hle.2.1
  have small : ω i ^ (N * q) ≤ σ i ^ pw := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hle.1 N) hle.2.1 q).trans
      (pow_le_pow_of_le_one σnonneg hle.2.2 hq)
  exact ball_subset_ball (mul_le_mul_of_nonneg_left small hc.le) hx.1

/-- The powers of a replayed center: fixed by the order, the power of the
comparison of the widths and the powers of the block. -/
def centerPowers (order N : ℕ) (old : Powers) : Powers :=
  (Layout.lifted_bounds order N (N * (old.availableSource + 1)) old.inverseJacobian old).choose

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The power room of a block, read along a clock in a width of which a fixed
power stays below the width of the block, with only the free inputs of the
start of the block fixed. -/
theorem Layout.blockRoom_along {X I V : Endpoint source} {B : Segment X I V} {r : ℕ} (L : Layout B 0 r)
    (hits : B.Hits) {σ ω : ℕ → ℝ} {order N : ℕ} {old : Powers} (bounds : L.Bounds (B.hitScale σ) order old none)
    {v : ℕ → ℕ} (hv : StrictMono v)
    (scale : ∀ᶠ c in atTop, 0 ≤ ω c ∧ ω c ^ N ≤ B.hitScale σ (v c) ∧ B.hitScale σ (v c) ≤ 1) :
    RoomIn (V.anchors.point ∘ v) ω (N * (old.availableSource + 1))
      (frozenSlice B.oldFree (V.anchors.point ∘ v)) V.field.core.realDomain := by
  have room : RoomIn V.anchors.point (B.hitScale σ) old.availableSource
      (frozenSlice B.oldFree V.anchors.point) V.field.core.realDomain := by
    obtain ⟨c, hc, ev⟩ := L.room_of_bounds hits bounds
    exact ⟨c, hc, by filter_upwards [ev] with a ha y hy using ha y hy.2 (mem_ball.mp hy.1)⟩
  exact (room.reindex hv.tendsto_atTop).of_pow_le scale (Nat.le_succ _)

/-- The replayed center after its final cut has the bounds of a center at every
record accuracy in the width of the member, with the powers of a replayed
center. -/
theorem Layout.replayed_center_bounds {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E}
    {r : ℕ} (L : Layout B 0 r) (M : Layout C 1 r) (hitsC : C.Hits) {τ v : ℕ → ℕ}
    (hτ : Tendsto τ atTop atTop) (index : ∀ a, v (J.indexAt E C.earlier a) = τ a)
    {σ ω : ℕ → ℝ} {order N : ℕ} {old : Powers} (bounds : L.Bounds (B.hitScale σ) order old none)
    (unitσ : ∀ᶠ b in atTop, 0 < B.hitScale σ b ∧ B.hitScale σ b ≤ 1)
    (ωsmall : Tendsto ω atTop (𝓝 0))
    (scale : ∀ᶠ c in atTop, 0 < ω c ∧ ω c ≤ 1 ∧ ω c ^ N ≤ B.hitScale σ (v c))
    (jacobian : ∀ {ρ : ℕ → ℝ} {loss : ℕ}, (∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1) →
      L.JacobianBound id L.anchor ρ loss → M.JacobianBound id M.anchor (ρ ∘ τ) loss)
    (square : ∀ a, ∀ z ∈ M.domain a,
      M.square a z = Fin.append (L.square (τ a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z))
    (output : ∀ a, ∀ z ∈ M.domain a, M.output a z = L.output (τ a) (Elimination.sourceBlock z))
    (anchor : ∀ᶠ a in atTop, Elimination.sourceBlock (M.anchor a) = L.anchor (τ a))
    (room : RoomIn E.anchors.point (C.hitScale ω) (N * (old.availableSource + 1))
      (frozenSlice C.oldFree E.anchors.point) E.field.core.realDomain) :
    ∀ accuracy : Option ℕ, M.Bounds (C.hitScale ω) order (centerPowers order N old) accuracy := by
  have jacL : L.JacobianBound id L.anchor (B.hitScale σ) old.inverseJacobian := by
    obtain ⟨_, _, _, K, _, _, _, hK, ev⟩ := bounds
    exact ⟨K, hK, by filter_upwards [ev] with a ha using ⟨ha.2.2.2.1, ha.2.2.2.2.1⟩⟩
  have jacM := jacobian unitσ jacL
  obtain ⟨c₀, hc₀, ballRoom⟩ := Layout.domain_of_cut_room (time := id) (z := M.anchor) M
    (Eventually.of_forall fun a => M.assemble_anchor hitsC a) room
  have late := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  have scaleM : ∀ᶠ a in atTop, 0 < C.hitScale ω a ∧ C.hitScale ω a ≤ 1 ∧
      C.hitScale ω a ^ N ≤ B.hitScale σ (τ a) := by
    filter_upwards [late.eventually scale] with a ha
    refine ⟨ha.1, ha.2.1, ?_⟩
    have e := index a
    change ω (J.indexAt E C.earlier a) ^ N ≤ B.hitScale σ (τ a)
    rw [← e]
    exact ha.2.2
  exact (Layout.lifted_bounds order N (N * (old.availableSource + 1)) old.inverseJacobian old).choose_spec
    L M hτ hc₀ bounds jacM (ωsmall.comp late) scaleM ballRoom anchor
    (Eventually.of_forall square) (Eventually.of_forall output)

#print axioms RoomIn.of_pow_le
#print axioms Layout.blockRoom_along
#print axioms Layout.replayed_center_bounds

end Hilbert16.CleanRoom
