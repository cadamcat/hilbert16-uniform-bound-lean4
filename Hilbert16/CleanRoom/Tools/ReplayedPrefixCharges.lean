import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.CalibratedWidthTransport
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.FrontSelectionReceipts
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.MixedRecordChargeScale
import Hilbert16.CleanRoom.Tools.MixedRecordCollectedCharges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.StructuralReplayCharges
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The charges of a replayed prefix in front of a response

A completed prefix replayed on a retest of its start has, at every paired
position, the collected store of the old position on the retained node map, and
every replayed width store has the old width exponent on that map. The old
charges are moderate at the hits of the prefix, and the retained scales at the
composed hits are the old scales there. So the charges of the replayed prefix
are moderate at the composed hits; those of the response follow on the same
clock. Source: `05-elimination.tex:69–83,118–131,233–281,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The exponent of the leading literal monomial of the first instruction. -/
def Change.principal {m k : ℕ} (c : Change m k) : Option (Space m) :=
  c.instructions.head?.bind fun i => (i.literalExponents m).reverse.head?

/-- A change with a width cost stores its width first; the costs are that
width and its rows. -/
theorem Change.widthCosts_of_nonstructural {m k : ℕ} (G : FlagSignature m k) (c : Change m k)
    (h : ¬ c.Structural) : ∃ e, c.principal = some e ∧ Factors.widthCosts G c = Factors.width G e := by
  cases c
  case thickness b u r =>
    refine ⟨r.width.exponent,?_,rfl⟩
    simp [Change.principal,Change.instructions,Replacement.thickness,Replacement.withFresh,
      Instruction.literalExponents,Width.formula,PacketFormula.literalExponents,List.reverse_append]
  case scaling d b u ν strict h₁ h₂ v =>
    refine ⟨ν,?_,rfl⟩
    cases v <;> simp [Change.principal,Change.instructions,Replacement.thickness,Replacement.withFresh,
      Instruction.literalExponents,Width.formula,Width.corrected,PacketFormula.literalExponents,
      List.reverse_append]
  case promotion d b p v =>
    refine ⟨p.exponent,?_,rfl⟩
    cases v <;> simp [Change.principal,Change.instructions,Replacement.promotion,Promotion.width,
      Instruction.literalExponents,Width.formula,Width.corrected,PacketFormula.literalExponents,
      List.reverse_append]
  all_goals exact (h trivial).elim

/-- Paired instructions with lifted literals have lifted principal exponents. -/
theorem principal_of_literal {m M : ℕ} (g : Fin m ↪o Fin M) {is js : List Instruction}
    (h : List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      is js) :
    js.head?.bind (fun j => (j.literalExponents M).reverse.head?) =
      (is.head?.bind (fun i => (i.literalExponents m).reverse.head?)).map (extendScaleCoefficient g) := by
  cases h with
  | nil => rfl
  | cons hij _ =>
    simp only [List.head?_cons,Option.bind_some,hij,← List.map_reverse,List.head?_map]

private theorem drop_flatMap_take' {α β : Type} (f : α → List β) (xs : List α) (j : ℕ) :
    (xs.flatMap f).drop ((xs.take j).flatMap f).length = (xs.drop j).flatMap f := by
  have split : xs.flatMap f = (xs.take j).flatMap f ++ (xs.drop j).flatMap f := by
    rw [← List.flatMap_append,List.take_append_drop]
  exact (congrArg (fun l => l.drop ((xs.take j).flatMap f).length) split).trans List.drop_left

private theorem lifted_prefix_length {m k M K e : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedReplay source e f) cs ds) (j : ℕ) :
    ((cs.take j).flatMap Change.instructions).length = ((ds.take j).flatMap Change.instructions).length := by
  induction pairs generalizing j with
  | nil => simp
  | cons h _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,ih j,h.1.1.length_eq]

private theorem each_literal_store' {m k M K e : ℕ} {f : Fin k ↪o Fin K}
    {cs : List (Change m k)} {ds : List (Change M K)}
    (pairs : List.Forall₂ (LiftedReplay source e f) cs ds) (g : Fin m ↪o Fin M)
    (literal : List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      (cs.flatMap Change.instructions) (ds.flatMap Change.instructions))
    {j : ℕ} {c : Change m k} {d : Change M K} (old : cs[j]? = some c) (new : ds[j]? = some d) :
    List.Forall₂ (fun i j => j.literalExponents M = (i.literalExponents m).map (extendScaleCoefficient g))
      c.instructions d.instructions := by
  obtain ⟨hl,rfl⟩ := List.getElem?_eq_some_iff.mp old
  obtain ⟨hr,rfl⟩ := List.getElem?_eq_some_iff.mp new
  have tail := List.forall₂_drop ((cs.take j).flatMap Change.instructions).length literal
  conv at tail => rhs; rw [lifted_prefix_length pairs j]
  rw [drop_flatMap_take',drop_flatMap_take',List.drop_eq_getElem_cons hl,List.drop_eq_getElem_cons hr,
    List.flatMap_cons,List.flatMap_cons] at tail
  have len : (cs[j]'hl).instructions.length = (ds[j]'hr).instructions.length :=
    ((List.forall₂_iff_get.mp pairs).2 j hl hr).1.1.length_eq
  have head := List.forall₂_take (cs[j]'hl).instructions.length tail
  rw [List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl] at head
  conv at head => rhs; rw [len,List.take_append_of_le_length le_rfl,List.take_of_length_le le_rfl]
  exact head

namespace Segment

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The charges of a replayed prefix followed by a response, from the charges of
the replayed prefix at the composed hits and those of the response. -/
theorem chargesAtHits_of_replayed_parts {X E J I' D : Endpoint source} (V : Segment X J I')
    (S : Segment E I' D) {η τ : ℕ → ℝ}
    (old : ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        ((V.extend S.suffix).hitScale η))
    (lower : S.chargesAtHits τ) (lowerWidth : ∀ a, S.hitScale τ a = (V.extend S.suffix).hitScale η a) :
    (V.extend S.suffix).chargesAtHits η := by
  obtain ⟨TI,MI,KI,NI,dI,FI,bI,YI,BI,HI⟩ := J
  obtain ⟨TJ,MJ,KJ,NJ,dJ,FJ,bJ,YJ,BJ,HJ⟩ := I'
  have frame := V.earlier.frame
  change (⟨MI,KI,FI⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MJ,KJ,FJ⟩ at frame
  cases frame
  let C := V.extend S.suffix
  have castEq : Change.cast V.sameFlag.symm V.sameFree.symm = id := funext fun _ => rfl
  have changes := V.extend_changes S.suffix
  rw [castEq,List.map_id] at changes
  intro γ member
  rw [changes,Factors.inventory_append,V.expands] at member
  rcases List.mem_append.mp member with mem | mem
  · exact old γ mem
  · have same := C.scale_at_suffix S.earlier V.sameFlag
    have eq : (fun a => HJ.endpoint.field.scale (S.atStart (D.anchors.point a))) =
        (fun a => HI.endpoint.field.scale (C.atStart (D.anchors.point a))) := by
      funext a j
      exact congrFun (congrFun same a) j
    have paid := lower γ mem
    change Factors.moderate γ (fun a => HJ.endpoint.field.scale (S.atStart (D.anchors.point a)))
      (S.hitScale τ) at paid
    rw [eq,funext lowerWidth] at paid
    exact paid

end Segment

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The charges of a replayed completed prefix in front of a response are
moderate at the composed hits. Source: `05-elimination.tex:69–83,118–131,233–281,793–816`. -/
theorem composed_charges : ComposedCharges source := by
  intro X I E J I' D C V S q skip t receipt selected insertion _ length ret _ pairs hitsC hitsS _ _ _
    ρ τ η chargesC chargesS widthC widthS
  have scaleC : C.hitScale ρ ∘ S.index = (V.extend S.suffix).hitScale η := funext widthC
  -- the stores of the replayed prefix
  have storePart : ∀ γ ∈ Factors.scan J.F J.instructions (V.changes.flatMap Change.instructions),
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        (C.hitScale ρ ∘ S.index) := by
    intro γ store
    obtain ⟨j,u,lower,get,factor⟩ := Factors.scan_position store
    rw [V.expands] at get factor
    have jBound := (List.getElem?_eq_some_iff.mp get).choose
    rw [Endpoint.instructions,List.length_map] at jBound lower
    let a := j-skip
    have len := receipt.length_eq
    rw [List.length_drop] at len
    have ha : a < E.path.length := by dsimp [a]; omega
    have eq : a+skip = j := by dsimp [a]; omega
    have before : I.instructions.length ≤ a := by
      simp only [Endpoint.instructions,List.length_map]
      dsimp [a]
      omega
    obtain ⟨i,read,collected⟩ :=
      receipt.collected_at_selected C.earlier V.earlier insertion selected ha (eq.symm ▸ get)
    rw [eq] at collected
    have sourcePaid (ν : Space I.m) (used : ν ∈ Factors.charge I.F (E.instructions.take a) i) :
        Factors.moderate (extendScaleCoefficient q.node ν)
          (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a))) (C.hitScale ρ ∘ S.index) := by
      apply C.mixed_record_charge_at_hits V S q insertion hitsS
      rw [← C.expands] at read used
      exact chargesC ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
    obtain ⟨hm,scales⟩ := (V.extend S.suffix).earlier.scale_positions
    exact Factors.charge_of_collected_retest q.node _ _ i u collected D.anchors.flag hm _ _ scales sourcePaid γ factor
  -- the width stores of the replayed prefix
  have lit := receipt.literal_pairs C.earlier V.earlier insertion
  have lit := List.forall₂_drop I.path.length lit
  rw [← C.expands,List.drop_append_of_le_length (by simp [Endpoint.instructions]),
    List.drop_of_length_le (by simp [Endpoint.instructions]),List.nil_append] at lit
  simp only [Endpoint.instructions,List.length_map,Nat.sub_self,List.drop_zero] at lit
  rw [List.drop_drop,Nat.add_comm skip I.path.length,← length] at lit
  have tail : I'.instructions.drop J.path.length = V.changes.flatMap Change.instructions := by
    rw [← V.expands,← show J.instructions.length = J.path.length from List.length_map _,List.drop_left]
  change List.Forall₂ _ _ (I'.instructions.drop J.path.length) at lit
  rw [tail] at lit
  have widthPart : ∀ c ∈ V.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        (C.hitScale ρ ∘ S.index) := by
    intro c mem γ seen
    obtain ⟨j,hj,atj⟩ := List.mem_iff_getElem.mp mem
    have read : V.changes[j]? = some c := (List.getElem?_eq_getElem hj).trans (congrArg some atj)
    have old := pairs.length_eq.symm ▸ hj
    let c₀ := C.changes[j]'old
    have oldAt : C.changes[j]? = some c₀ := List.getElem?_eq_getElem old
    have pair : LiftedReplay source (I'.n-E.n) q.free c₀ c := atj ▸ (List.forall₂_iff_get.mp pairs).2 j old hj
    have literal := each_literal_store' pairs q.node lit oldAt read
    have nonStruct : ¬ c.Structural := by
      intro hs
      cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen <;> exact hs
    have oldNon : ¬ c₀.Structural := fun h => nonStruct (pair.1.2.2.2.1.mp h)
    obtain ⟨e₀,pr₀,costs₀⟩ := Change.widthCosts_of_nonstructural I.F c₀ oldNon
    obtain ⟨e,pr,costs⟩ := Change.widthCosts_of_nonstructural J.F c nonStruct
    have lifted := principal_of_literal q.node literal
    change c.principal = c₀.principal.map (extendScaleCoefficient q.node) at lifted
    rw [pr,pr₀,Option.map_some] at lifted
    have he : e = extendScaleCoefficient q.node e₀ := Option.some.inj lifted
    have oldPaid : e₀ ∈ Factors.inventory I.F I.instructions C.changes := by
      apply (Factors.mem_inventory_iff _ _ _).mpr
      refine ⟨j,c₀,oldAt,?_⟩
      unfold Factors.change
      rw [costs₀]
      exact List.mem_append_left _ List.mem_cons_self
    have principal := C.mixed_record_charge_at_hits V S q insertion hitsS e₀ (chargesC e₀ oldPaid)
    rw [← he] at principal
    rw [costs] at seen
    change γ ∈ e :: Factors.rows J.F e at seen
    rcases List.mem_cons.mp seen with rfl | row
    · exact principal
    · obtain ⟨hm,scales⟩ := (V.extend S.suffix).earlier.scale_positions
      exact principal.rows D.anchors.flag hm scales row
  have oldPart : ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        ((V.extend S.suffix).hitScale η) := by
    intro γ member
    rw [← scaleC]
    rcases Factors.inventory_width_or_store _ _ member with wd | store
    · obtain ⟨c,mem,w⟩ := List.mem_flatMap.mp wd
      exact widthPart c mem γ w
    · exact storePart γ store
  exact Segment.chargesAtHits_of_replayed_parts V S oldPart chargesS widthS

#print axioms Change.widthCosts_of_nonstructural
#print axioms principal_of_literal
#print axioms Segment.chargesAtHits_of_replayed_parts
#print axioms composed_charges

end Hilbert16.CleanRoom
