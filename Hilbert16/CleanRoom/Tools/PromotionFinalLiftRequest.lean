import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionSectionIndex
/-! # The lift request on the actual physical selected member

The actual matched physical parents and their immediate zero
sections identify the original physical coordinates and the
unique exposed residual. The chosen ambient promotion supplies
the exact same width. Source: `05-elimination.tex:233–269,383–401,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z J E : Endpoint source} {i : Fin (X.d+1)} {p₀ : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {s : ℕ → ℕ} {v : ℕ → ℝ} {C : Segment Z J E}
  (M : ProjectedPhysicalMember C i p₀ j l s v) (L : Layout M.member 1 r)

private theorem zero_append_heq {n l : ℕ} (dim : n = l+1) :
    HEq (0 : Space n) (Fin.append (0 : Space l) (0 : Space 1)) := by
  subst n
  apply heq_of_eq
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Construct the physical promotion lift request from the
actual aligned sections, calibrated width and independent
residual's logarithmic derivative test. -/
theorem ProjectedPhysicalMember.promotion_request
    (p : Promotion M.lower.n M.ambient.m M.ambient.k) (w : StageWidth M.ambient)
    (width : HEq w (p.width (d := M.ambient.d+1)))
    (regular : w.Regular M.ambient) (moderate : w.moderateUnit M.ambient)
    (residual : HEq (L.exogenous 0) p.residual.index)
    (sensitivity : ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd M.ambient.k (Fin.last M.lower.n)) ∧
      ResidualChain p M.retain M.ambient w a True ∧ LogSensitivity M.ambient w a z 1) :
    ∃ R : LiftRequest M.center.ambient M.ambient L,
      R.mode = .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0 ∧
      R.width = w ∧ R.retention = M.retain ∧ R.referenceIndex = M.t ∧ R.retention.LiteralStart R.clock := by
  have base : HEq M.ambient.b (Fin.append (0 : Space M.lower.n) (0 : Space 1)) := by
    rw [M.zeroSection.zero_parent_base]
    exact zero_append_heq M.zeroSection.1
  let R : LiftRequest M.center.ambient M.ambient L :=
    { center := M.center.zeroSection
      augmented := M.zeroSection
      retention := M.retain
      clock := id
      starts := M.starts.starts
      aligned := fun a => by
        rw [M.zeroSection.index_id,M.center.zeroSection.index_id,M.clock,M.startIndex]
        rfl
      lower_inputs := M.lowerInputs
      transverse_input := M.transverseInput
      free_inputs := M.freeInputs
      lower_slots := fun i => by
        have count : M.center.lower.d = M.lower.d :=
          M.center.zeroSection.2.2.1.symm.trans (M.starts.count.trans M.zeroSection.2.2.1)
        rw [M.retain.slot_eq_cast M.starts.count, M.member.retention.slot_eq_cast count]
        rfl
      mode := .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0
      width := w
      prescribed := ⟨rfl,M.zeroSection.1.symm,base,width⟩
      regular := regular
      unit_moderate := moderate
      promotion_slot := by
        intro l d b' p' ξ eq
        cases eq
        exact residual
      sensitivity := by
        intro l d b' p' ξ eq
        cases eq
        exact sensitivity }
  refine ⟨R,rfl,rfl,rfl,?_,M.starts⟩
  funext a
  change M.ambient.indexAt M.lower M.zeroSection.2.2.2.1 (M.lower.indexAt M.final M.member.earlier a) = M.t a
  rw [M.zeroSection.index_id,M.startIndex]
  rfl

#print axioms ProjectedPhysicalMember.promotion_request

namespace PromotionCall

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {J E : Endpoint origin.prepared} {C : Segment Q.Z J E}
  (M : Q.PhysicalMemberReplay C) (L : Layout M.member 1 r)

theorem PhysicalMemberReplay.promotion_request
    (p : Promotion M.lower.n M.ambient.m M.ambient.k) (w : StageWidth M.ambient)
    (width : HEq w (p.width (d := M.ambient.d+1)))
    (regular : w.Regular M.ambient) (moderate : w.moderateUnit M.ambient)
    (residual : HEq (L.exogenous 0) p.residual.index)
    (sensitivity : ∃ a z, HEq a p.directSlot ∧ HEq z (Fin.castAdd M.ambient.k (Fin.last M.lower.n)) ∧
      ResidualChain p M.retain M.ambient w a True ∧ LogSensitivity M.ambient w a z 1) :
    ∃ R : LiftRequest M.center.ambient M.ambient L,
      R.mode = .promotion (M.ambient.d+1) (0 : Space M.lower.n) p 0 ∧
      R.width = w ∧ R.retention = M.retain ∧ R.referenceIndex = M.t ∧ R.retention.LiteralStart R.clock :=
  ProjectedPhysicalMember.promotion_request M L p w width regular moderate residual sensitivity

#print axioms PhysicalMemberReplay.promotion_request

end PromotionCall

end Hilbert16.CleanRoom.InductionCases
