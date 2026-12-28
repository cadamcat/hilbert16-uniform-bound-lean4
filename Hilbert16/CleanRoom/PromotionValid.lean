import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PromotionPrefix
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.ThicknessStep
/-! # The promotion test at its actual position

Scalar stores and the selection precede the width substitution.
At this position the original exponent and affine remainder give
the same width on the smaller room. The selected independent input
is still the designated residual of the initial calculation.
Source: `05-elimination.tex:103–175,233–245,254–269,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag Tag' : Type} {m k n M K d d' l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X E : Endpoint source}
  {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {Z : Fin (d' + 1) → RealPacketField Tag' G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  {H : StageHistory source Y B} {H' : StageHistory source Z B'}
  {p : Promotion l M K}

theorem Promotion.width_on_prefix (p : Promotion l M K)
    (early : H.endpoint.Earlier H'.endpoint)
    (read : H.endpoint.inputAt H'.endpoint early = id)
    (x : Space ((l + 1) + K)) (hx : x ∈ (Z 0).core.realDomain) :
    H'.value p.width.formula x = H.value p.width.formula x := by
  obtain ⟨eq, current⟩ := early.current
  have same : (Z 0).scale x = (Y 0).scale x := by
    funext j
    have e := current x hx j
    rw [read] at e
    exact e.symm
  simp only [StageHistory.value, PacketFormula.value, width, Width.formula,
    PacketFormula.logUnit, PacketFormula.eval, same]

theorem Segment.valid_promotion
    (V : Segment X H.endpoint H'.endpoint) (S : Segment H'.endpoint H'.endpoint E)
    (empty : V.changes.filterMap Change.shape = [])
    (prev : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (read : H.endpoint.inputAt H'.endpoint V.earlier = id)
    (anchors : H.endpoint.AnchorsKept H'.endpoint V.earlier)
    (entry : S.changes = [.promotion (d' + 1) c p none])
    (unused : p.directSlot ∉ range V.retention.position)
    (chain : ResidualChain p V.retention H.endpoint p.width p.directSlot True)
    (test : LogSensitivity H.endpoint p.width p.directSlot (Fin.castAdd K (Fin.last l)) 1) :
    ∀ i a, (V.extend S).changes[i]? = some a → (V.extend S).validChange i a := by
  intro i a ha
  by_cases lt : i < V.changes.length
  · exact V.extend_valid_prefix S prev _ lt _ ha
  obtain ⟨i, rfl⟩ : ∃ t, i = V.changes.length + t := ⟨i - V.changes.length, by omega⟩
  rw [V.extend_getElem?_tail, entry] at ha
  cases i with
  | succ i => simp at ha
  | zero =>
    have eq : (Change.promotion (d' + 1) c p none : Change M K) = a := Option.some.inj ha
    subst a
    simp only [validChange]
    rw [V.extend_stage_tail S, stage_zero_ThicknessStep]
    obtain ⟨same, bound⟩ := residual_prefix (v := p.width) V.earlier read anchors
      (p.width_on_prefix V.earlier read) chain test
    have regular : Width.Regular H'.endpoint p.width :=
      Width.regular_of_log H'.endpoint _ (Or.inr ⟨p.constant, p.remainder, rfl⟩)
    refine ⟨trivial, p.width, p.directSlot, Fin.castAdd K (Fin.last l),
      HEq.rfl, HEq.rfl, HEq.rfl, regular, fun _ => ⟨same, bound⟩, p.directSlot, unused, ?_⟩
    change Change.preserves ((V.extend S).changes.take V.changes.length) _ _
    rw [V.extend_changes, List.take_left, Change.preserves, empty]
    rfl

#print axioms Promotion.width_on_prefix
#print axioms Segment.valid_promotion

end Hilbert16.CleanRoom
