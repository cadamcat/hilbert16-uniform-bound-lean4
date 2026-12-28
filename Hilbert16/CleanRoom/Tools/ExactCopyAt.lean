import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.ExactSlotReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SlotExactCopy
/-! # An exact copy with a correction slot after any earlier stage

Every endpoint has a copy with the same fields, the same free embedding and
final anchors on a selection of its own, whose instructions are those of
the endpoint with two selections and one correction inserted after a given
earlier stage, and every stage of which from that correction on is
anchored at the readings of its own final anchors through its own maps.
The inserted correction carries the selected anchors of the earlier stage
to the readings of the final anchors. After the first chart this is the
copy of every chart with its slot, already exact.
Source: `05-elimination.tex:138–155,334–378,387–400,636–659,870–877`,
`04-calculus.tex:1109–1135`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem regime_at_eq {U I E : Endpoint source} (eq : U = I) (hU : U.Earlier E)
    (h : I.Earlier E) {x : ℕ → Space (E.n + E.k)}
    (r : RegimeAt U.field.core (U.inputAt E hU ∘ x)) : RegimeAt I.field.core (I.inputAt E h ∘ x) := by
  subst eq
  exact r

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After any earlier stage, a slot of two selections and one correction
carries its anchors to the readings of the final anchors along a selection
on which all readings are regimes. -/
theorem slot_start_at {D E : Endpoint source} (h : D.Earlier E) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      (∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
        ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t)) ∧
      ∃ I' : Endpoint source,
        (∃ (s₁ : ℕ → ℕ) (h₁ : StrictMono s₁) (offset : ℕ → Space (D.n + D.k))
          (small : Tendsto offset atTop (𝓝 0))
          (fixed : ∀ a i, offset a (Fin.natAdd D.n (D.history.oldFree i)) = 0)
          (ok : RegimeAt (D.slots 0).core (fun a => D.anchors.point (s₁ (id a)) + offset a)),
          (D.history.slot s₁ h₁ id strictMono_id offset small fixed ok).endpoint = I') ∧
        I'.instructions = D.instructions ++ [.select, .select, .adjust] ∧
        D.FieldsAt I' (D.inputAt E h ∘ E.anchors.point ∘ t) (D.indexAt E h ∘ t) := by
  obtain ⟨t, ht, regimes⟩ := common_pullback_regimes E E.anchors
  have le : D.path.length ≤ E.path.length := by
    have read := congrArg List.length h.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at read
    omega
  have regD := regime_at_eq h.atStep_length (E.atStep_earlier _) h (regimes _ le)
  have drift := readings_sub_anchors_tendsto h ht regD
  have hσ : StrictMono (D.indexAt E h ∘ t) := (indexAt_strictMono h).comp ht
  let σ := D.indexAt E h ∘ t
  let offset : ℕ → Space (D.n + D.k) := fun a =>
    D.inputAt E h (E.anchors.point (t a)) - D.anchors.point (σ a)
  have small : Tendsto offset atTop (𝓝 0) := drift
  have fixed : ∀ a i, offset a (Fin.natAdd D.n (D.history.oldFree i)) = 0 := by
    intro a j
    have e1 := h.input_original_free (E.anchors.point (t a)) j
    have e2 := h.anchor_original_free (t a) j
    change D.inputAt E h (E.anchors.point (t a)) (Fin.natAdd D.n (D.oldFree j)) -
      D.anchors.point (D.indexAt E h (t a)) (Fin.natAdd D.n (D.oldFree j)) = 0
    rw [e1, e2, sub_self]
  obtain ⟨W, hW⟩ := regD
  have ok : RegimeAt (D.slots 0).core (fun a => D.anchors.point (σ (id a)) + offset a) :=
    ⟨W, by
      rw [hW]
      funext a
      exact (add_sub_cancel _ _).symm⟩
  have points : ok.choose.point = D.inputAt E h ∘ E.anchors.point ∘ t := by
    rw [ok.choose_spec]
    funext a
    exact add_sub_cancel _ _
  have start : D.FieldsAt (D.history.slot σ hσ id strictMono_id offset small fixed ok).endpoint
      (D.inputAt E h ∘ E.anchors.point ∘ t) (D.indexAt E h ∘ t) :=
    StageHistory.fieldsAt D.history (D.history.slot σ hσ id strictMono_id offset small fixed ok)
      rfl rfl _ _ points rfl
  exact ⟨t, ht, regimes, _, ⟨σ, hσ, offset, small, fixed, ok, rfl⟩,
    StageHistory.slot_instructions D.history σ hσ id strictMono_id offset small fixed ok, start⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every endpoint has an exact copy with a correction slot after any
earlier stage: the same fields and free embedding, final anchors on a
selection, the instructions with the slot inserted, and every stage from
the slot on anchored at the readings of its own final anchors through its
own maps. -/
theorem exact_copy (calculus : Packages.FormulaPacketClosure source) {D E : Endpoint source}
    (h : D.Earlier E) :
    ∃ (E' : Endpoint source) (τ : ℕ → ℕ), StrictMono τ ∧ E.SelectedFields E' τ ∧
      E'.instructions = D.instructions ++ [.select, .select, .adjust] ++
        E.instructions.drop D.path.length ∧
      ∀ j ≤ (E.instructions.drop D.path.length).length,
        ∃ new : (E'.atStep (D.path.length + 3 + j)).Earlier E', ∀ a,
          (E'.atStep (D.path.length + 3 + j)).anchors.point
              ((E'.atStep (D.path.length + 3 + j)).indexAt E' new a) =
            (E'.atStep (D.path.length + 3 + j)).inputAt E' new (E'.anchors.point a) := by
  obtain ⟨t, ht, regimes, I', _, instr, start⟩ := slot_start_at h
  obtain ⟨E', g, v, hv, sel, list, _, _, stages, ends⟩ :=
    h.replay_completed_on_regime_exact calculus E.anchors id t ht regimes start
  have hlen : I'.path.length = D.path.length + 3 := by
    have e := congrArg List.length instr
    simpa [Endpoint.instructions] using e
  refine ⟨E', t ∘ v, ht.comp hv, sel, by rw [list, instr], fun j hj => ?_⟩
  rw [show D.path.length + 3 + j = I'.path.length + j by omega]
  obtain ⟨s, _, receipt, _⟩ := stages j hj
  obtain ⟨old, new, hmap⟩ := ends j hj
  exact ⟨new, reading_of_fields old new receipt sel hmap⟩

/-- The exact copy of every endpoint with its slot directly after the first
chart: the instructions are the slot followed by all instructions. -/
theorem exact_copy_first (calculus : Packages.FormulaPacketClosure source) (E : Endpoint source) :
    ∃ (E' : Endpoint source) (τ : ℕ → ℕ), StrictMono τ ∧ E.SelectedFields E' τ ∧
      E'.instructions = [.select, .select, .adjust] ++ E.instructions ∧
      ∀ j ≤ E.instructions.length,
        ∃ new : (E'.atStep (3 + j)).Earlier E', ∀ a,
          (E'.atStep (3 + j)).anchors.point ((E'.atStep (3 + j)).indexAt E' new a) =
            (E'.atStep (3 + j)).inputAt E' new (E'.anchors.point a) := by
  have len : (E.atStep 0).path.length = 0 := E.atStep_path_length (Nat.zero_le _)
  have instr0 : (E.atStep 0).instructions = [] := by
    rw [E.atStep_instructions (Nat.zero_le _), List.take_zero]
  obtain ⟨E', τ, hτ, sel, list, ex⟩ := exact_copy calculus (E.atStep_earlier 0)
  rw [len, instr0, List.drop_zero, List.nil_append] at list
  refine ⟨E', τ, hτ, sel, list, fun j hj => ?_⟩
  have e := ex j (by rw [len, List.drop_zero]; exact hj)
  rw [len, Nat.zero_add] at e
  exact e

#print axioms slot_start_at
#print axioms exact_copy
#print axioms exact_copy_first

end Hilbert16.CleanRoom.Endpoint
