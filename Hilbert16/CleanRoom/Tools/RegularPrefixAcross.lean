import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.CompositeLayout
import Hilbert16.CleanRoom.Tools.CompositeRecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.CompositeRoomAcrossAdded
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RoomAcross
/-! # The room and records across a completed regular prefix

The regular physical coordinate change preserves the layout of the
independent coordinates and the record functions. The prefix and suffix
use power-comparable widths, so a fixed change of power transfers the
source rooms and inverse record bounds. Source: 05-elimination.tex:636–673,943–968.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {B : Segment X X Y} {G : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (G.extend S.suffix) e r} {ρ η : ℕ → ℝ} {π accuracy : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The suffix's slice estimates give those of the whole layout at the
same width when the regular prefix preserves its independent positions. -/
theorem across_of_regular_prefix (ordinary : X.n = Y.n) (free : X.k = Y.k)
    (perm : HEq L.perm M.perm) (record : ∀ x, L.record x = M.record x)
    (map : ∀ x ∈ E.field.core.realDomain, (G.extend S.suffix).input x = B.input (S.input x))
    (hits : S.Hits) (global : (G.extend S.suffix).Hits)
    (room : M.RoomAcrossAdded η π) (records : M.RecordsAcrossAdded η π accuracy) :
    L.RoomAcrossAdded η π ∧ L.RecordsAcrossAdded η π accuracy := by
  rcases X with ⟨TagX,MX,KX,NX,dX,FX,bX,YX,AX,HX⟩
  rcases Y with ⟨TagY,MY,KY,NY,dY,FY,bY,YY,AY,HY⟩
  change NX = NY at ordinary
  change KX = KY at free
  subst NY KY
  have bijection : insertBijection e (Equiv.refl (Fin (NX + KX))) = Equiv.refl _ := by
    ext j
    simp [insertBijection]
  have placed : L.perm = (insertBijection e (Equiv.refl (Fin (NX + KX)))).trans M.perm := by
    rw [bijection]
    exact eq_of_heq perm
  refine ⟨L.composite_roomAcrossAdded M global hits (Eventually.of_forall fun _ => rfl) room, ?_⟩
  exact L.composite_recordsAcrossAdded M global hits (Equiv.refl _) (φ := id) (fun _ => rfl)
    placed B.input map (fun x hx => (B.input_analytic _ (hits.inside hx)).differentiableAt)
    (fun _ => 0) (fun _ _ => differentiableAt_const 0) (ContinuousLinearMap.id ℝ _)
    (fun x _ => by simpa using record x) (Eventually.of_forall fun _ => rfl) records

/-- Changing between two power-comparable widths costs only the fixed
comparison factor in the radius and in the requested accuracy. -/
theorem across_weaken_width {W W₁ Z : Endpoint source} {D : Segment W W₁ Z}
    (L₀ : Layout D e r) {factor : ℕ}
    (compare : ∀ᶠ a in atTop, 0 < ρ a ∧ 0 < η a ∧ ρ a ^ factor ≤ η a ∧ η a ^ factor ≤ ρ a)
    (room : L₀.RoomAcrossAdded η π) (records : L₀.RecordsAcrossAdded η π (factor * accuracy)) :
    L₀.RoomAcrossAdded ρ (factor * π) ∧ L₀.RecordsAcrossAdded ρ (factor * π) accuracy := by
  have radius (a : ℕ) (positive : 0 < ρ a) (le : ρ a ^ factor ≤ η a) : ρ a ^ (factor * π) ≤ η a ^ π := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg positive.le _) le _
  constructor
  · obtain ⟨c, hc, hr⟩ := room
    refine ⟨c, hc, ?_⟩
    filter_upwards [compare, hr] with a h ha g held near z hz
    have le := mul_le_mul_of_nonneg_left (radius a h.1 h.2.2.1) hc.le
    exact ha g held (fun j => (near j).trans_le le) z (ball_subset_ball le hz)
  · obtain ⟨c, K, hc, hK, hr⟩ := records
    refine ⟨c, K, hc, hK, ?_⟩
    filter_upwards [compare, hr] with a h ha g held near z hz inside inv
    have le := mul_le_mul_of_nonneg_left (radius a h.1 h.2.2.1) hc.le
    refine (ha g held (fun j => (near j).trans_le le) z (ball_subset_ball le hz) inside inv).trans ?_
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg h.2.1.le _) h.2.2.2 _) hK.le

#print axioms across_of_regular_prefix
#print axioms across_weaken_width

end Hilbert16.CleanRoom.Layout
