import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CoarseFloorSize
import Hilbert16.CleanRoom.CoarseImmediate
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityLayout
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestedLeadingSize
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The two immediate coarse exits use the same empty family

Before any accuracy request the empty active plan fixes the original
chart. After realizing the floor, use its retested initial room. Either
the formal data vanish there or the leading monomial is smaller than
every requested power. The real output in both cases is the original
slot restricted to the selected product.
Source: `05-elimination.tex:593–605,636–673,682–705`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {i : Fin (X.d + 1)} {δ : NumericalWidth}

/-- The initial power neighborhood holds the active free inputs
fixed. The exogenous free inputs remain variable there.
Source: `05-elimination.tex:84–98,495–506,636–673`. -/
def FloorPlan.initialRoom (R : FloorPlan X) : Prop :=
  R.OnChart fun J p _ w => ∃ pw : ℕ, 1 ≤ pw ∧
    RoomIn J.anchors.point (w.current J ∘ J.anchors.point)
      pw (frozenSlice p.free J.anchors.point) J.field.core.realDomain

theorem coarse_identity_of_room (calculus : Packages.FormulaPacketClosure source)
    (small : ∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
      FloorNegligible δ (X.leadingSize i nz))
    (existsFloor : ∃ R : FloorPlan X, R.Realizes (Segment.identity X) δ ∧
      R.Permitted (Segment.identity X) [])
    (realize : ∀ R : FloorPlan X, R.Realizes (Segment.identity X) δ →
      R.Permitted (Segment.identity X) [] → R.initialRoom) :
    CoarseOutput X i δ := by
  apply X.reached
  apply X.reached
  obtain ⟨active, record⟩ := Segment.identity_committed X i
  refine ⟨Segment.identity X, 0, (Layout.identity X).records, [], [], active, record,
    Segment.identity_referenceAligned X, Or.inl ⟨rfl, HEq.rfl, rfl⟩, existsFloor, ?_⟩
  intro R ok permitted
  obtain ⟨U, d, Y, B, H, p, t, strict, node, free, ord, points, scales, added, start,
    reg, width, room⟩ := realize R ok permitted
  refine ⟨U, d, Y, B, H, p, t, strict, node, free, ord, points, scales, added, start,
    reg, width, ?_⟩
  have literal := start
  let start := start.starts
  intro w same new moderate M order
  have negligible (nz' : ¬ (H.endpoint.slots (p.slot i)).core.tree.array.IsZero) :
      ∀ N : ℕ, ∀ᶠ a in atTop,
        |H.endpoint.leadingSize (p.slot i) nz' a| ≤ w.current H.endpoint (B.point a) ^ N := by
    have nz : ¬ (X.slots i).core.tree.array.IsZero := fun h => nz' (start.formal_zero h)
    obtain ⟨_, bound⟩ := ok.negligible_leading strict start reg width new same nz (small nz)
    exact bound
  obtain ⟨D, family⟩ := start.identity_family calculus literal i new negligible
    (room w same new moderate) M (max order 2)
  exact ⟨D, .nil, family⟩

#print axioms coarse_identity_of_room

end Hilbert16.CleanRoom
