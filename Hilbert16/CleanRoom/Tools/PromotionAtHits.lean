import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationStep
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.PromotionStep
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.ThicknessAnchored
import Hilbert16.CleanRoom.ThicknessMap
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.EventualRegularHits
import Hilbert16.CleanRoom.Tools.PromotionExactHits
import Hilbert16.CleanRoom.Tools.RestrictionSolve
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact hits of a signed direct promotion

The equation's two sides agree at the selected independent anchors.
Select the regular solution on those same anchors, preserving the
physical inputs and every previously independent free coordinate.
Source: `05-elimination.tex:103–117,184–201,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K D l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (D + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

private theorem erase_exact_promoted_input (x : Space (l + K)) (v : Space 1) :
    eraseGraphState (realOrdinaryGraphInput x v) = x := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [eraseGraphState, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
      Fin.append_left, Fin.append_right]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
theorem promotion_at_eventual_corrected_values (calculus : Packages.FormulaPacketClosure source)
    (p : Promotion l M K) (correction : Option (PacketFormula (D+1) (l+1) M K))
    (hp : Width.Regular H.endpoint ((p.width (d := D + 1)).corrected correction))
    (hit : ∀ᶠ a in atTop, B.point a (Fin.castAdd K (Fin.last l)) =
      H.value (p.width.corrected correction).formula (B.point a) * lateralSign p.sign) :
    ∃ (T' : Type) (Y' : Fin (D + 1 + 1 + 1) → RealPacketField T' G l c)
      (B' : PacketRegimeWitness (Y' 0).core) (G' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint G'.endpoint),
      S.Plain ∧ S.Hits ∧
      S.changes = [.promotion (D + 1) c p correction] ∧
      (∀ x, eraseGraphState (q := 1) (S.atStart x) = x) ∧
      (∀ x ∈ G'.endpoint.field.core.realDomain,
        S.atStart x (Fin.castAdd K (Fin.last l)) =
          H.value (p.width.corrected correction).formula (S.atStart x) * lateralSign p.sign) ∧
      (∀ a, B'.point a = eraseGraphState (q := 1) (B.point (S.index a))) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point (ρ ∘ S.index) pw (frozenSlice free B'.point) (Y' 0).core.realDomain := by
  let w : StageWidth H.endpoint := p.width.corrected correction
  obtain ⟨ok₁, pos₁, store₁, _, _, coeff₁, width₁⟩ := hp.store calculus
  let H₁ := H.absorb w.formula hp.admissible ok₁ pos₁ store₁
  have strict₁ : PacketFormula.StrictArray (H₁.endpoint.slots (Fin.last (D + 1))) := by
    intro side μ le
    rcases le.eq_or_lt with rfl | lt
    · exact coeff₁ side
    · exact H₁.positive _ side μ lt
  let g := Replacement.promotionEquation (D + 1) l M K p.sign
  have adm : Stage.wellFormed H₁.endpoint.slots H₁.endpoint.anchors g :=
    Replacement.promotionEquation_admissible p.sign
  obtain ⟨ok₂, _, pay⟩ := (calculus.1 H₁.endpoint).1 g adm
  obtain ⟨pos₂, coeff₂⟩ := Replacement.promotionEquation_coefficients
    H₁.endpoint.slots H₁.endpoint.anchors p.sign strict₁ (Option.some_get ok₂).symm
  have store₂ := (pay pos₂).1
  let H₂ := H₁.absorb g adm ok₂ pos₂ store₂
  let idx := fun _ : Fin 1 => Fin.last (D + 1 + 1)
  have reg : Stage.Regular H₂.endpoint.slots idx :=
    Stage.regular_transverse H₂.endpoint.slots _ fun side =>
      (congrArg (fun a => (a side).coeff 0) (H₁.appended_array g adm ok₂ pos₂ store₂)).trans
        (coeff₂ side)
  have zeros : ∀ᶠ a in atTop, ∀ j : Fin 1, (H₂.endpoint.slots (idx j)).value (H₂.endpoint.anchors.point a) = 0 := by
    let t₁ := fun a => a + (Stage.store_tail _ _ w.formula ok₁ H.ready store₁).choose
    let t₂ := fun a => a + (Stage.store_tail _ _ g ok₂ H₁.ready store₂).choose
    have ht : Tendsto (t₁ ∘ t₂) atTop atTop := (tendsto_add_atTop_nat _).comp (tendsto_add_atTop_nat _)
    filter_upwards [ht.eventually hit] with a hitA
    intro j
    change (H₂.endpoint.slots (Fin.last (D+1+1))).value (H₂.endpoint.anchors.point a) = 0
    erw [H₁.store_last_value g adm ok₂ pos₂ store₂ _ (H₂.endpoint.anchors.admissible a),
      H₁.absorb_anchors g adm ok₂ pos₂ store₂]
    let t := a + (Stage.store_tail _ _ g ok₂ H₁.ready store₂).choose
    change H₁.endpoint.anchors.point t (Fin.castAdd K (Fin.last l)) +
      (-1) * (lateralSign p.sign * (H₁.endpoint.slots (Fin.last (D+1))).value (H₁.endpoint.anchors.point t)) = 0
    erw [width₁ _ (H₁.endpoint.anchors.admissible t), H.absorb_anchors w.formula hp.admissible ok₁ pos₁ store₁, hitA]
    exact H.signed_width_cancels (p.width.corrected correction) _ p.sign
  obtain ⟨ok₃, s, hs, along, solveHit⟩ := H₂.exact_regular_system_eventually calculus idx reg zeros
  let H₃ := H₂.implicit idx reg ok₃ s hs along
  let J := Option.get _ ok₃
  have h₁ := (H.storeSegment w.formula hp.admissible ok₁ pos₁ store₁).earlier
  have h₂ := (H₁.storeSegment g adm ok₂ pos₂ store₂).earlier
  have h₃ := H₂.implicit_earlier idx reg ok₃ s hs along
  have h : H.endpoint.Earlier H₃.endpoint := (h₁.trans h₂).trans h₃
  have expands : H.endpoint.instructions ++
      (Change.promotion (D + 1) c p correction).instructions = H₃.endpoint.instructions := by
    rw [H₂.implicit_instructions idx reg ok₃ s hs along,
      H₁.absorb_instructions g adm ok₂ pos₂ store₂, H.absorb_instructions w.formula hp.admissible ok₁ pos₁ store₁]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  let S := Segment.single h rfl rfl (.promotion (D + 1) c p correction) expands
  have e₁ := H.absorb_inputAt w.formula hp.admissible ok₁ pos₁ store₁ h₁
  have e₂ := H₁.absorb_inputAt g adm ok₂ pos₂ store₂ h₂
  have e₃ := H₂.implicit_inputAt idx reg ok₃ s hs along h₃
  have map : ∀ x : Space (l + K), S.atStart x = J.input x :=
    fun x => Endpoint.inputAt_chain3 h₁ h₂ h₃ e₁ e₂ e₃ h x
  have time₁ := H.absorb_indexAt w.formula hp.admissible ok₁ pos₁ store₁ h₁
  have time₂ := H₁.absorb_indexAt g adm ok₂ pos₂ store₂ h₂
  have time₃ := H₂.implicit_indexAt idx reg ok₃ s hs along h₃
  have times := Endpoint.indexAt_trans h₁ h₂
  rw [time₁, time₂] at times
  have clock := Endpoint.indexAt_last (h₁.trans h₂) h₃ time₃ h
  rw [times] at clock
  have plain : S.Plain := ⟨rfl,rfl⟩
  have hit₁ := (H.storeSegment_plain w.formula hp.admissible ok₁ pos₁ store₁).exact_of_hits
    (H.storeSegment_hits w.formula hp.admissible ok₁ pos₁ store₁)
  have hit₂ := (H₁.storeSegment_plain g adm ok₂ pos₂ store₂).exact_of_hits
    (H₁.storeSegment_hits g adm ok₂ pos₂ store₂)
  have hit₃ (a : ℕ) : H₂.endpoint.inputAt H₃.endpoint h₃ (H₃.endpoint.anchors.point a) =
      H₂.endpoint.anchors.point (H₂.endpoint.indexAt H₃.endpoint h₃ a) := by
    rw [time₃]
    exact solveHit a
  have hitS : S.Hits := plain.hits_three h₁ h₂ h₃ hit₁ hit₂ hit₃
  refine ⟨_, _, _, H₃, S, plain, hitS, rfl, ?_, ?_, ?_, ?_⟩
  · intro x
    erw [map]
    exact erase_exact_promoted_input x _
  · intro x hx
    erw [map]
    have hz := (J.actual 0 hx).1
    have old := (Stage.store_restriction _ _ g ok₂ H₁.ready store₂).real_subset hz
    have zero := J.equations_zero hx 0
    have eq := H₁.store_last_value g adm ok₂ pos₂ store₂ (J.input x) hz
    have width : (H₁.endpoint.slots (Fin.last (D + 1))).value (J.input x) =
        H.value (p.width.corrected correction).formula (J.input x) := width₁ _ old
    have val : H₁.value g (J.input x) = J.input x (Fin.castAdd K (Fin.last l)) +
        (-1) * (lateralSign p.sign * (H₁.endpoint.slots (Fin.last (D + 1))).value (J.input x)) := rfl
    have hu : H₁.value g (J.input x) = 0 := eq.symm.trans zero
    rw [val, width] at hu
    rw [neg_one_mul, ← sub_eq_add_neg] at hu
    exact (sub_eq_zero.mp hu).trans (mul_comm _ _)
  · intro a
    exact (congrFun (H₂.implicit_anchors idx reg ok₃ s hs along) a).trans
      (congrArg (fun t => eraseGraphState (q := 1) (B.point t)) (congrFun clock a).symm)
  · intro k' free ρ pw unit room
    have r₁ := H.roomIn_absorb w.formula hp.admissible ok₁ pos₁ store₁ room unit
    have r₂ := H₁.roomIn_absorb g adm ok₂ pos₂ store₂ r₁ ((tendsto_add_atTop_nat _).eventually unit)
    have r₃ := H₂.roomIn_implicit idx reg ok₃ s hs along r₂
      (Eventually.of_forall fun i => frozen_implicit_into (n := l) (q := 1) (k := K)
        free H₂.endpoint.anchors.point s H₃.endpoint.anchors.point
        (H₂.implicit_anchors idx reg ok₃ s hs along) i)
      (((tendsto_add_atTop_nat _).comp (tendsto_add_atTop_nat _)).eventually unit)
    exact (congrArg (fun t => RoomIn H₃.endpoint.anchors.point (ρ ∘ t) pw
      (frozenSlice free H₃.endpoint.anchors.point) H₃.endpoint.field.core.realDomain) clock).mpr r₃

set_option backward.isDefEq.respectTransparency false in
theorem promotion_at_eventual_values (calculus : Packages.FormulaPacketClosure source)
    (p : Promotion l M K) (hp : Width.Regular H.endpoint (p.width (d := D + 1)))
    (hit : ∀ᶠ a in atTop, B.point a (Fin.castAdd K (Fin.last l)) =
      H.value p.width.formula (B.point a) * lateralSign p.sign) :
    ∃ (T' : Type) (Y' : Fin (D + 1 + 1 + 1) → RealPacketField T' G l c)
      (B' : PacketRegimeWitness (Y' 0).core) (G' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint G'.endpoint),
      S.Plain ∧ S.Hits ∧
      S.changes = [.promotion (D + 1) c p none] ∧
      (∀ x, eraseGraphState (q := 1) (S.atStart x) = x) ∧
      (∀ x ∈ G'.endpoint.field.core.realDomain,
        S.atStart x (Fin.castAdd K (Fin.last l)) =
          H.value p.width.formula (S.atStart x) * lateralSign p.sign) ∧
      (∀ a, B'.point a = eraseGraphState (q := 1) (B.point (S.index a))) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point (ρ ∘ S.index) pw (frozenSlice free B'.point) (Y' 0).core.realDomain :=
  H.promotion_at_eventual_corrected_values calculus p none hp hit

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exact prescribed values in particular supply the eventual calibration. -/
theorem promotion_at_exact_values (calculus : Packages.FormulaPacketClosure source)
    (p : Promotion l M K) (hp : Width.Regular H.endpoint (p.width (d := D + 1)))
    (hit : ∀ a, B.point a (Fin.castAdd K (Fin.last l)) =
      H.value p.width.formula (B.point a) * lateralSign p.sign) :
    ∃ (T' : Type) (Y' : Fin (D + 1 + 1 + 1) → RealPacketField T' G l c)
      (B' : PacketRegimeWitness (Y' 0).core) (G' : StageHistory source Y' B')
      (S : Segment H.endpoint H.endpoint G'.endpoint),
      S.Plain ∧ S.Hits ∧
      S.changes = [.promotion (D + 1) c p none] ∧
      (∀ x, eraseGraphState (q := 1) (S.atStart x) = x) ∧
      (∀ x ∈ G'.endpoint.field.core.realDomain,
        S.atStart x (Fin.castAdd K (Fin.last l)) =
          H.value p.width.formula (S.atStart x) * lateralSign p.sign) ∧
      (∀ a, B'.point a = eraseGraphState (q := 1) (B.point (S.index a))) ∧
      ∀ {k' : ℕ} (free : Fin k' → Fin K) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) →
        RoomIn B.point ρ pw (frozenSlice free B.point) (Y 0).core.realDomain →
        RoomIn B'.point (ρ ∘ S.index) pw (frozenSlice free B'.point) (Y' 0).core.realDomain :=
  promotion_at_eventual_values H calculus p hp (Eventually.of_forall hit)

#print axioms promotion_at_eventual_corrected_values
#print axioms promotion_at_eventual_values
#print axioms promotion_at_exact_values

end Hilbert16.CleanRoom.StageHistory
