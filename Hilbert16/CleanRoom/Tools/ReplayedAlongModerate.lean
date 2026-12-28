import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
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
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScanPositions
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedReplay
import Hilbert16.CleanRoom.Tools.CalibratedChargeTransport
import Hilbert16.CleanRoom.Tools.ClosedCharges
import Hilbert16.CleanRoom.Tools.ClosedReplayedBy
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.DirectFactorInventory
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayedPrefixCharges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetestCollectedStores
import Hilbert16.CleanRoom.Tools.RetestLiteralFactors
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The inventory of a prefix replayed on a closed start, moderate where the
old one is carried

Every operation of the replayed prefix is the partner of an old operation or a
quiet operation. A partner store collects the old exponents on the node map; a
partner width has the old width exponent on that map; a selection or a cut
charges nothing, and a quiet store pays no charge. So once every old factor,
carried on the node map, is moderate at the hits of a later chart, so is every
factor of the replayed prefix.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:69–83,118–131,233–289,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem closed_charge_nil_of_frame {U V : Endpoint source} (h : U.frame = V.frame)
    (ps : List Instruction) (i : Instruction) (empty : Factors.charge V.F ps i = []) :
    Factors.charge U.F ps i = [] := by
  obtain ⟨TU,MU,KU,NU,dU,FU,bU,YU,BU,HU⟩ := U
  obtain ⟨TV,MV,KV,NV,dV,FV,bV,YV,BV,HV⟩ := V
  change (⟨MU,KU,FU⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨MV,KV,FV⟩ at h
  cases h
  exact empty

private theorem closed_collected_transport {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    {e : Fin a ↪o Fin b} {e' : Fin a' ↪o Fin b'} (same : HEq e e') (old new : List Instruction)
    (i j : Instruction)
    (h : Factors.collectedStore b new j = (Factors.collectedStore a old i).map (extendScaleCoefficient e)) :
    Factors.collectedStore b' new j = (Factors.collectedStore a' old i).map (extendScaleCoefficient e') := by
  subst ha hb
  rw [eq_of_heq same] at h
  exact h

private theorem closed_position_instruction {E : Endpoint source} {j : ℕ} {y : Position source (E.n+E.k)}
    (hy : E.path[j]? = some y) : E.instructions[j]? = some y.instruction := by
  rw [Endpoint.instructions, List.getElem?_map, hy]
  rfl

private theorem closed_position_prefix {E : Endpoint source} {j : ℕ} {y : Position source (E.n+E.k)}
    (hy : E.path[j]? = some y) : y.before.instructions = E.instructions.take j := by
  have ey : E.atStep j = y.before := by simp [Endpoint.atStep, hy]
  rw [← ey, E.atStep_instructions (List.getElem?_eq_some_iff.mp hy).1.le]

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The factors of a prefix replayed on a closed start are moderate at the hits
of a later chart once the old factors, carried on the node map, are. -/
theorem Segment.replayedAlong_inventory_moderate_at {X I E J I' : Endpoint source} (C : Segment X I E)
    (V : Segment X J I') {r : Retention E I'} {s σ : ℕ → ℕ} {q : Retention I J}
    (rep : r.ReplayedAlong s q C V σ) (insertion : r.sameInsertion q) (quietFree : r.QuietStoresFree)
    {L H : ℕ} {G' : FlagSignature L H} (A : FlagSequence G')
    (pt : ℕ → Space (J.n + J.k)) (hm : J.m = L)
    (scales : ∀ i j, J.field.scale (pt i) j = A.scale i (Fin.cast hm j)) {θ : ℕ → ℝ}
    (transport : ∀ ν ∈ Factors.inventory I.F I.instructions C.changes,
      Factors.moderate (extendScaleCoefficient q.node ν)
        (fun a => J.field.scale (pt a)) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale (pt a)) θ := by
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
      Factors.moderate γ (fun a => J.field.scale (pt a))
        θ := by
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
      obtain rfl : y.instruction = u := Option.some.inj ((closed_position_instruction hy).symm.trans get)
      obtain ⟨g, insG, _, coll⟩ := sp.collected
      have xm : x ∈ E.path := List.mem_of_getElem? hx
      have ym : y ∈ I'.path := List.mem_of_getElem? hy
      rw [closed_position_prefix hx, closed_position_prefix hy] at coll
      have collected := closed_collected_transport (oldArity x xm) (newArity y ym)
        (insG.1.trans insertion.1.symm) _ _ _ _ coll
      let a := C.boundary i + (j - V.boundary (σ i))
      have before : I.instructions.length ≤ a := by
        simp only [a, Segment.boundary]
        omega
      have read : E.instructions[a]? = some x.instruction := closed_position_instruction hx
      have sourcePaid (ν : Space I.m) (used : ν ∈ Factors.charge I.F (E.instructions.take a) x.instruction) :
          Factors.moderate (extendScaleCoefficient q.node ν)
            (fun a => J.field.scale (pt a))
            θ := by
        rw [← C.expands] at read used
        exact transport ν (Factors.scan_inventory _ _ (Factors.charge_at _ _ _ before read used))
      exact Factors.charge_of_collected_retest q.node _ _ x.instruction y.instruction collected
        A hm _ _ scales sourcePaid γ factor
    · push_neg at partner
      obtain ⟨_, y, hy, spell, qy⟩ := rep.2.2.2.2 t' ht' partner
      have succ := V.boundary_succ (List.getElem?_eq_getElem ht')
      rw [spell, List.length_singleton] at succ
      have hj : j = V.boundary t' := by omega
      subst hj
      obtain rfl : y.instruction = u := Option.some.inj ((closed_position_instruction hy).symm.trans get)
      have empty := closed_charge_nil_of_frame V.earlier.frame _ _ (quietFree _ y hy qy)
      rw [empty] at factor
      cases factor
  -- the width stores of the replayed prefix
  have widthPart : ∀ c ∈ V.changes, ∀ γ ∈ Factors.widthCosts J.F c,
      Factors.moderate γ (fun a => J.field.scale (pt a))
        θ := by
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
        rw [closed_position_instruction hx, Nat.add_sub_cancel_left] at e₁
        rw [closed_position_instruction hy, Nat.add_sub_cancel_left] at e₂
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
      have principal := transport e₀ oldPaid
      rw [← he] at principal
      rw [costs] at seen
      change γ ∈ e :: Factors.rows J.F e at seen
      rcases List.mem_cons.mp seen with rfl | row
      · exact principal
      · exact principal.rows A hm scales row
    · push_neg at partner
      obtain ⟨quiet, _⟩ := rep.2.2.2.2 t' ht' partner
      rw [atj] at quiet
      cases c <;> simp only [Factors.widthCosts,List.not_mem_nil] at seen <;> exact False.elim quiet
  intro γ member
  rcases Factors.inventory_width_or_store _ _ member with wd | store
  · obtain ⟨c,mem,w⟩ := List.mem_flatMap.mp wd
    exact widthPart c mem γ w
  · exact storePart γ store

/-- The same at the hits of a later segment. -/
theorem Segment.replayedAlong_inventory_moderate {X I E J I' Z : Endpoint source} (C : Segment X I E)
    (V : Segment X J I') {r : Retention E I'} {s σ : ℕ → ℕ} {q : Retention I J}
    (rep : r.ReplayedAlong s q C V σ) (insertion : r.sameInsertion q) (quietFree : r.QuietStoresFree)
    (Q : Segment X J Z) {θ : ℕ → ℝ}
    (transport : ∀ ν ∈ Factors.inventory I.F I.instructions C.changes,
      Factors.moderate (extendScaleCoefficient q.node ν)
        (fun a => J.field.scale (Q.atStart (Z.anchors.point a))) θ) :
    ∀ γ ∈ Factors.inventory J.F J.instructions V.changes,
      Factors.moderate γ (fun a => J.field.scale (Q.atStart (Z.anchors.point a))) θ := by
  obtain ⟨hm, scales⟩ := Q.earlier.scale_positions
  exact Segment.replayedAlong_inventory_moderate_at C V rep insertion quietFree Z.anchors.flag
    (fun a => Q.atStart (Z.anchors.point a)) hm scales transport

#print axioms Segment.replayedAlong_inventory_moderate_at
#print axioms Segment.replayedAlong_inventory_moderate

end Hilbert16.CleanRoom
