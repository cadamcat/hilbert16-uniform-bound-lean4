import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalFamily
import Hilbert16.CleanRoom.Tools.PromotionPhysicalLowerPlan
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The prescribed power comparison on the chosen member

The physical reference and lower numerical floor are fixed
before the lower member's accuracy. Both inequalities between
powers of these widths therefore pass to its exact selected
reference clock. Source: `05-elimination.tex:636–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases.PromotionCall
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {I V G J E : Endpoint origin.prepared}
  {B : Segment Q.Z I V} {v : ℕ → ℕ} (S : FloorPlan.PhysicalLowerPlan (G := G) B Q.θ v)
  {C : Segment Q.Z J E} {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (M : Q.PhysicalMemberReplay C Start)

/-- The selected physical reference is read on the exact completed
member's clock. -/
def PhysicalMemberReplay.referenceFloor : NumericalWidth :=
  alongFloor Q.θ (C.index ∘ M.a ∘ M.t) ((C.clock_strict.comp (Endpoint.indexAt_strictMono C.earlier)).comp (M.strictA.comp M.strictT))

/-- Both preselected numerical powers and the fixed physical sign
are valid at the exact completed member's references. -/
theorem selected_reference_powers (t : ℕ → ℕ) (ht : StrictMono t)
    {w : StageWidth J} (width : ∀ᶠ a in atTop, w.current J (J.anchors.point a) = S.lower.value (t a))
    (clock : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t)
    (K N : ℕ) (powers : ∀ᶠ a in atTop,
      (Q.θ.value (B.clock (S.lower.extension.subsequence a)))^K ≤ S.lower.value a ∧
      S.lower.value a^N ≤ Q.θ.value (B.clock (S.lower.extension.subsequence a))) :
    ∀ᶠ a in atTop, let ρ := C.hitScale (w.current J ∘ J.anchors.point) (M.a (M.t a))
      0 < ρ ∧ M.referenceFloor.value a^K ≤ ρ ∧ ρ^N ≤ M.referenceFloor.value a := by
  let u := J.indexAt E C.earlier ∘ M.a ∘ M.t
  have hu : StrictMono u := (Endpoint.indexAt_strictMono C.earlier).comp (M.strictA.comp M.strictT)
  filter_upwards [hu.tendsto_atTop.eventually width,(ht.comp hu).tendsto_atTop.eventually powers] with a hw hp
  change 0 < w.current J (J.anchors.point (u a)) ∧
    (Q.θ.value (C.index (M.a (M.t a))))^K ≤ w.current J (J.anchors.point (u a)) ∧
    w.current J (J.anchors.point (u a))^N ≤ Q.θ.value (C.index (M.a (M.t a)))
  rw [hw]
  have tick : C.index (M.a (M.t a)) = B.clock (S.lower.extension.subsequence (t (u a))) := by
    change C.clock (u a) = _
    rw [clock]
    rfl
  rw [tick]
  exact ⟨S.lower.positive _,hp.1,hp.2⟩

/-- The exact final physical values have the sign selected before
choosing the numerical floor. -/
theorem selected_reference_sign (t : ℕ → ℕ) (sg : Bool)
    (clock : C.clock = B.clock ∘ S.lower.extension.subsequence ∘ t)
    (sign : ∀ a, Q.w (B.clock (v a)) = lateralSign sg * Q.θ.value (B.clock (v a))) :
    ∀ a, M.ambient.anchors.point a M.zeroSection.transverseIndex =
      lateralSign sg * Q.θ.value (C.index (M.a a)) := by
  intro a
  rw [M.physicalValue]
  have tick : C.index (M.a a) = B.clock (v (S.physical.extension.subsequence (S.time (t (J.indexAt E C.earlier (M.a a)))))) := by
    unfold Segment.index
    rw [clock,S.clock]
    rfl
  rw [tick]
  exact sign _

#print axioms PhysicalMemberReplay.referenceFloor
#print axioms selected_reference_powers
#print axioms selected_reference_sign

end Hilbert16.CleanRoom.InductionCases.PromotionCall
