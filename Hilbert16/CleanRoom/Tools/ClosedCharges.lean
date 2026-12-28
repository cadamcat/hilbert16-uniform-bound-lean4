import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChargeRows
import Hilbert16.CleanRoom.ChargeScan
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBackgrounds
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.MixedRecordChargeScale
import Hilbert16.CleanRoom.Tools.ReplayedPrefixCharges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.VisibleChartAssembly
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The charges of a prefix replayed on a closed start

Every operation of the replayed prefix is the partner of an old operation or a
quiet operation. A partner store collects the old exponents on the node map,
since the closed stage comparison keeps the named monomials at the slots of the
old names; a partner width has the old width exponent on that map. A selection
or a cut charges nothing, and a quiet store pays no charge by hypothesis. The
old charges are moderate at the hits of the prefix, and the retained scales at
the composed hits are the old scales there. So the charges of the replayed
prefix are moderate at the composed hits; those of the response follow on the
same clock. Source: `04-calculus.tex:1121–1137`,
`05-elimination.tex:69–83,118–131,233–289,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Every operation after the start of a calculation lies in one of its changes. -/
theorem Segment.locate_change {X J K : Endpoint source} (V : Segment X J K) {j : ℕ}
    (lo : J.path.length ≤ j) (hi : j < K.path.length) :
    ∃ t < V.changes.length, V.boundary t ≤ j ∧ j < V.boundary (t+1) := by
  have zero : V.boundary 0 = J.path.length := by
    simp [Segment.boundary, Endpoint.instructions]
  have last := V.boundary_end
  have nonempty : 0 < V.changes.length := by
    by_contra h
    have h0 : V.changes.length = 0 := by omega
    rw [h0] at last
    omega
  have ex : ∃ t, j < V.boundary (t+1) := ⟨V.changes.length - 1, by
    rw [Nat.sub_add_cancel nonempty, last]; exact hi⟩
  classical
  let t := Nat.find ex
  have ht : j < V.boundary (t+1) := Nat.find_spec ex
  refine ⟨t, ?_, ?_, ht⟩
  · have le : t ≤ V.changes.length - 1 := Nat.find_min' ex (by
      rw [Nat.sub_add_cancel nonempty, last]; exact hi)
    omega
  · rcases Nat.eq_zero_or_pos t with h0 | pos
    · rw [h0, zero]
      exact lo
    · have below := Nat.find_min ex (show t - 1 < t by omega)
      rw [Nat.sub_add_cancel pos] at below
      omega

private theorem charge_nil_of_frame {U V : Endpoint source} (h : U.frame = V.frame)
    (ps : List Instruction) (i : Instruction) (empty : Factors.charge V.F ps i = []) :
    Factors.charge U.F ps i = [] := by
  obtain ⟨TU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩ := U
  obtain ⟨TV,MV,KV,NV,dV,FV,bV,YV,BV,HV⟩ := V
  change (⟨MU,KU,FU⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MV,KV,FV⟩ at h
  cases h
  exact empty

private theorem collected_transport {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {e : Fin a ↪o Fin b} {e' : Fin a' ↪o Fin b'} (same : HEq e e') (old new : List Instruction)
    (i j : Instruction)
    (h : Factors.collectedStore b new j = (Factors.collectedStore a old i).map (extendScaleCoefficient e)) :
    Factors.collectedStore b' new j = (Factors.collectedStore a' old i).map (extendScaleCoefficient e') := by
  subst ha hb
  rw [eq_of_heq same] at h
  exact h

private theorem position_instruction {E : Endpoint source} {j : ℕ} {y : Position source (E.n+E.k)}
    (hy : E.path[j]? = some y) : E.instructions[j]? = some y.instruction := by
  rw [Endpoint.instructions, List.getElem?_map, hy]
  rfl

private theorem position_prefix {E : Endpoint source} {j : ℕ} {y : Position source (E.n+E.k)}
    (hy : E.path[j]? = some y) : y.before.instructions = E.instructions.take j := by
  have ey : E.atStep j = y.before := by simp [Endpoint.atStep, hy]
  rw [← ey, E.atStep_instructions (List.getElem?_eq_some_iff.mp hy).1.le]

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The charges of a completed prefix replayed on a closed start in front of a
response are moderate at the composed hits.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:69–83,118–131,233–289,793–816`. -/
theorem composed_charges_along : ComposedChargesAlong source := by
  intro X I E J I' D C V S q σ t _ _ quietFree rep insertion _ ret _ hitsC hitsS _ _ _
    ρ τ η chargesC chargesS widthC widthS
  have scaleC : C.hitScale ρ ∘ S.index = (V.extend S.suffix).hitScale η := funext widthC
  have oldArity : ∀ x ∈ E.path, x.before.m = I.m := fun x hx => by
    have h₁ := (E.before_earlier hx).current.choose
    have h₂ := C.earlier.current.choose
    omega
  have newArity : ∀ y ∈ I'.path, y.before.m = J.m := fun y hy => by
    have h₁ := (I'.before_earlier hy).current.choose
    have h₂ := V.earlier.current.choose
    omega
  -- the stores of the replayed prefix
  have storePart : ∀ γ ∈ Factors.scan J.F J.instructions (V.changes.flatMap Change.instructions),
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        (C.hitScale ρ ∘ S.index) := by
    intro γ store
    obtain ⟨j,u,lower,get,factor⟩ := Factors.scan_position store
    rw [V.expands] at get factor
    have jBound := (List.getElem?_eq_some_iff.mp get).choose
    rw [Endpoint.instructions,List.length_map] at jBound lower
    obtain ⟨t', ht', lo, hi⟩ := V.locate_change lower jBound
    by_cases partner : ∃ i < C.changes.length, σ i = t'
    · obtain ⟨i, hi', rfl⟩ := partner
      obtain ⟨hσ, pair, atR⟩ := rep.2.2.1 i hi'
      have hlen : C.changes[i].instructions.length = V.changes[σ i].instructions.length :=
        pair.1.1.length_eq
      have succ := V.boundary_succ (List.getElem?_eq_getElem hσ)
      have hr : j - V.boundary (σ i) < C.changes[i].instructions.length := by omega
      obtain ⟨x, y, hx, hy, sp⟩ := atR _ hr
      have hj : V.boundary (σ i) + (j - V.boundary (σ i)) = j := by omega
      rw [hj] at hy
      obtain rfl : y.instruction = u := Option.some.inj ((position_instruction hy).symm.trans get)
      obtain ⟨g, insG, _, coll⟩ := sp.collected
      have xm : x ∈ E.path := List.mem_of_getElem? hx
      have ym : y ∈ I'.path := List.mem_of_getElem? hy
      rw [position_prefix hx, position_prefix hy] at coll
      have collected := collected_transport (oldArity x xm) (newArity y ym)
        (insG.1.trans insertion.1.symm) _ _ _ _ coll
      let a := C.boundary i + (j - V.boundary (σ i))
      have before : I.instructions.length ≤ a := by
        simp only [a, Segment.boundary]
        omega
      have read : E.instructions[a]? = some x.instruction := position_instruction hx
      have sourcePaid (ν : Space I.m) (used : ν ∈ Factors.charge I.F (E.instructions.take a) x.instruction) :
          Factors.moderate (extendScaleCoefficient q.node ν)
            (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
            (C.hitScale ρ ∘ S.index) := by
        apply C.mixed_record_charge_at_hits V S q insertion hitsS
        rw [← C.expands] at read used
        exact chargesC ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
      obtain ⟨hm,scales⟩ := (V.extend S.suffix).earlier.scale_positions
      exact Factors.charge_of_collected_retest q.node _ _ x.instruction y.instruction collected
        D.anchors.flag hm _ _ scales sourcePaid γ factor
    · push_neg at partner
      obtain ⟨_, y, hy, spell, qy⟩ := rep.2.2.2.2 t' ht' partner
      have succ := V.boundary_succ (List.getElem?_eq_getElem ht')
      rw [spell, List.length_singleton] at succ
      have hj : j = V.boundary t' := by omega
      subst hj
      obtain rfl : y.instruction = u := Option.some.inj ((position_instruction hy).symm.trans get)
      have empty := charge_nil_of_frame V.earlier.frame _ _ (quietFree _ y hy qy)
      rw [empty] at factor
      cases factor
  -- the width stores of the replayed prefix
  have widthPart : ∀ c ∈ V.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale ((V.extend S.suffix).atStart (D.anchors.point a)))
        (C.hitScale ρ ∘ S.index) := by
    intro c mem γ seen
    obtain ⟨t', ht', atj⟩ := List.mem_iff_getElem.mp mem
    by_cases partner : ∃ i < C.changes.length, σ i = t'
    · obtain ⟨i, hi', rfl⟩ := partner
      obtain ⟨hσ, pair₀, atR⟩ := rep.2.2.1 i hi'
      obtain ⟨c₀, oldAt⟩ : ∃ c₀, C.changes[i]? = some c₀ := ⟨_, List.getElem?_eq_getElem hi'⟩
      have l₀ : C.changes[i] = c₀ := (List.getElem?_eq_some_iff.mp oldAt).2
      have newAt : V.changes[σ i]? = some c := (List.getElem?_eq_getElem hσ).trans (congrArg some atj)
      have pair : LiftedReplay source (I'.n-E.n) q.free c₀ c := by
        rw [← l₀, ← atj]
        exact pair₀
      have literal : List.Forall₂ (fun i j => j.literalExponents J.m =
          (i.literalExponents I.m).map (extendScaleCoefficient q.node)) c₀.instructions c.instructions := by
        refine List.forall₂_iff_get.mpr ⟨pair.1.1.length_eq, fun r hr hr' => ?_⟩
        have hr₀ : r < C.changes[i].instructions.length := by rw [l₀]; exact hr
        obtain ⟨x, y, hx, hy, g, t₀, _, _, st, _⟩ := atR r hr₀
        have xm : x ∈ E.path := List.mem_of_getElem? hx
        have ym : y ∈ I'.path := List.mem_of_getElem? hy
        have succ₀ := C.boundary_succ oldAt
        have succ₁ := V.boundary_succ newAt
        have e₁ := C.instruction_inside oldAt (a := C.boundary i + r) (by omega) (by omega)
        have e₂ := V.instruction_inside newAt (a := V.boundary (σ i) + r) (by omega) (by omega)
        rw [position_instruction hx, Nat.add_sub_cancel_left] at e₁
        rw [position_instruction hy, Nat.add_sub_cancel_left] at e₂
        have g₁ : c₀.instructions[r] = x.instruction :=
          Option.some.inj ((List.getElem?_eq_getElem hr).symm.trans e₁.symm)
        have g₂ : c.instructions[r] = y.instruction :=
          Option.some.inj ((List.getElem?_eq_getElem hr').symm.trans e₂.symm)
        change (c.instructions[r]).literalExponents J.m =
          ((c₀.instructions[r]).literalExponents I.m).map _
        rw [g₁, g₂]
        exact st.2.2.1.literals_cast (oldArity x xm) (newArity y ym) q.node
          (st.2.1.1.trans insertion.1.symm)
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
        refine ⟨i,c₀,oldAt,?_⟩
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
    · push_neg at partner
      obtain ⟨quiet, _⟩ := rep.2.2.2.2 t' ht' partner
      rw [atj] at quiet
      cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen <;> exact False.elim quiet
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

/-- The bounded backgrounds of the paired stages of a prefix replayed on a
closed start are those of the old stages.
Source: `05-elimination.tex:100–118,233–269,295–332`. -/
theorem replay_backgrounds_along (solved : SolvedRoomCofinal source) : ReplayBackgroundsAlong source :=
  fun B C p _ _ σ _ _ _ _ => Retention.stageBackgroundsAlong solved p B C σ

/-- A completed prefix followed by a visible chart is a visible chart, given the
cofinality of the solved rooms.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:69–98,233–289,413–435,793–816,1022–1036`. -/
theorem visibleChartComposition_closed {origin : RootCertificate P A}
    (solved : SolvedRoomCofinal origin.prepared) : InductionCases.VisibleChartComposition origin :=
  visibleChartComposition solved (replay_backgrounds_along solved) composed_charges_along

#print axioms Segment.locate_change
#print axioms composed_charges_along
#print axioms replay_backgrounds_along
#print axioms visibleChartComposition_closed

end Hilbert16.CleanRoom
