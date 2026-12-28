import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.RegularPrefixGlobalJacobian
import Hilbert16.CleanRoom.Tools.RegularPrefixMeasuredInverse
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The common measured powers of the whole thickness calculation

Transfer the fixed suffix powers to the original width using a
fixed comparison power. The regular physical prefix gives the
whole square's Jacobian bound. A fixed inverse profile for that
square retains the measured inverse-record precision on a common
image power. The resulting profile is independent of the requested
accuracy. Source: `05-elimination.tex:636–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The measured source and image powers of the composite chart. -/
def compositeMeasuredPowers (p : Powers) (factor order : ℕ) : Powers :=
  let old := p.weakenWidth factor
  let new := comparisonPowers order old.availableSource old.inverseJacobian
  new.recordImage (max old.tangentSource new.tangentSource)

variable {T : Type} {m n k e r order accuracy factor : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {B : Segment X X Y} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r} {ρ η : ℕ → ℝ} {p : Powers}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual measured suffix and the regular physical inverse
supply the entire composite inverse on the fixed common profile. -/
theorem measured_bounds_of_regular_prefix (physical : B.Hits) (plain : B.Plain)
    (ordinary : X.n=Y.n) (free : X.k=Y.k) (perm : HEq L.perm M.perm)
    (record : ∀ x, L.record x = M.record x)
    (clock : (C.extend S.suffix).index = B.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x))
    (hits : S.Hits) (global : (C.extend S.suffix).Hits)
    (fixedFree : ∀ j, S.oldFree (Fin.cast free j) = (C.extend S.suffix).oldFree j)
    (back : Space (X.n+X.k) → Space Y.n)
    (backRead : ∀ x ∈ Y.field.core.realDomain, back (B.input x) = Y.field.ordinaryInput x)
    (backBound : ∃ K : ℝ, 0<K ∧ ∀ᶠ i in atTop,
      DifferentiableAt ℝ back (X.anchors.point ((C.extend S.suffix).index i)) ∧
        ‖fderiv ℝ back (X.anchors.point ((C.extend S.suffix).index i))‖ ≤ K)
    (one : 1 ≤ order) (lim : Tendsto ρ atTop (𝓝 0))
    (compare : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1 ∧ 0 < η a ∧ ρ a^factor ≤ η a ∧ η a^factor ≤ ρ a)
    (lower : M.Bounds η order p (some (factor*accuracy))) :
    L.Bounds ρ order (compositeMeasuredPowers p factor order) (some accuracy) := by
  let old := p.weakenWidth factor
  let new := comparisonPowers order old.availableSource old.inverseJacobian
  have unit : ∀ᶠ i in atTop, 0<ρ i ∧ ρ i≤1 := compare.mono fun _ h => ⟨h.1,h.2.1⟩
  have measured : M.Bounds ρ order old (some accuracy) := by
    apply lower.weakenWidthWithAccuracy (N := factor)
      (compare.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
    filter_upwards [compare] with a ha q hq
    have same := Option.some.inj hq
    refine ⟨factor*accuracy,rfl,?_⟩
    rw [← same,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg ha.2.2.1.le _) ha.2.2.2.2 _
  have jac : M.JacobianBound id M.anchor ρ old.inverseJacobian := by
    obtain ⟨_,_,_,K,_,_,_,hK,ev⟩ := measured
    exact ⟨K,hK,ev.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩
  have room : RoomIn E.anchors.point ρ old.availableSource
      (frozenSlice (C.extend S.suffix).oldFree E.anchors.point) E.field.core.realDomain := by
    obtain ⟨c,hc,ev⟩ := M.room_of_bounds hits measured
    refine ⟨c,hc,ev.mono fun a h x hx => h x ?_ hx.1⟩
    intro j
    obtain ⟨i,rfl⟩ := (finCongr free).surjective j
    rw [show (finCongr free) i = Fin.cast free i from rfl,fixedFree]
    exact hx.2 i
  have full := jacobian_of_regular_prefix (B := B) (L := L) (M := M) physical plain ordinary free perm clock map hits global
    back backRead backBound jac
  have upper : L.Bounds ρ order new none := full.comparison
    (Eventually.of_forall (L.assemble_anchor global)) room lim unit order
  exact record_accuracy_of_regular_prefix (L := L) (M := M) physical plain ordinary free perm record clock map hits one unit measured upper

#print axioms measured_bounds_of_regular_prefix

end Hilbert16.CleanRoom.Layout
