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
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedHistorySuffix
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
/-! # A copy anchored at the readings through one correction slot

After a chart, a slot of two selections and one correction changes no
field. Every later endpoint has a copy with the same fields and the same
instructions, in which the slot carries the anchors of the chart to the
readings of the final anchors along a selection, and every later stage is
anchored at the readings of the final anchors. The correction of the slot
tends to zero, since the readings and the anchors have the same ordinary
limit and their free inputs differ by the later corrections, and it fixes
the original free inputs. Later corrections are replayed as zero.
Source: `05-elimination.tex:138–155,334–378,387–400,636–659,870–877`,
`04-calculus.tex:1109–1135`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

variable {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The correction slot after a chart: two selections of the anchors and
one correction fixing the original free inputs. -/
def slot (H : StageHistory source Y B) (s₁ : ℕ → ℕ) (h₁ : StrictMono s₁) (s₂ : ℕ → ℕ)
    (h₂ : StrictMono s₂) (offset : ℕ → Space (n + k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂ a)) + offset a)) :
    StageHistory source Y ok.choose :=
  ((H.subsequence s₁ h₁).subsequence s₂ h₂).adjust offset small fixed ok

theorem slot_instructions (H : StageHistory source Y B) (s₁ : ℕ → ℕ) (h₁ : StrictMono s₁)
    (s₂ : ℕ → ℕ) (h₂ : StrictMono s₂) (offset : ℕ → Space (n + k))
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂ a)) + offset a)) :
    (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.instructions =
      H.endpoint.instructions ++ [.select, .select, .adjust] := by
  have e1 := adjust_instructions ((H.subsequence s₁ h₁).subsequence s₂ h₂) offset small fixed ok
  have e2 := subsequence_instructions (H.subsequence s₁ h₁) s₂ h₂
  have e3 := subsequence_instructions H s₁ h₁
  refine e1.trans ?_
  rw [e2, e3]
  simp

private theorem regime_at_eq {U I E : Endpoint source} (eq : U = I) (hU : U.Earlier E)
    (h : I.Earlier E) {x : ℕ → Space (E.n + E.k)}
    (r : RegimeAt U.field.core (U.inputAt E hU ∘ x)) : RegimeAt I.field.core (I.inputAt E h ∘ x) := by
  subst eq
  exact r

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- After a correction slot, a copy of the slot carries the anchors of the
chart to the readings of the final anchors of every later endpoint along a
selection on which all readings are regimes. -/
theorem slot_start (H : StageHistory source Y B)
    {s₁ : ℕ → ℕ} {h₁ : StrictMono s₁} {s₂ : ℕ → ℕ} {h₂ : StrictMono s₂}
    {offset : ℕ → Space (n + k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0}
    {ok : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂ a)) + offset a)}
    {I E : Endpoint source} (hI : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint = I)
    (h : I.Earlier E) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      (∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
        ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t)) ∧
      ∃ I' : Endpoint source,
        (∃ (s₂' : ℕ → ℕ) (h₂' : StrictMono s₂') (offset' : ℕ → Space (n + k))
          (small' : Tendsto offset' atTop (𝓝 0))
          (fixed' : ∀ a i, offset' a (Fin.natAdd n (H.oldFree i)) = 0)
          (ok' : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂' a)) + offset' a)),
          (H.slot s₁ h₁ s₂' h₂' offset' small' fixed' ok').endpoint = I') ∧
        I'.instructions = I.instructions ∧
        I.FieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t) := by
  subst hI
  obtain ⟨t, ht, regimes⟩ := Endpoint.common_pullback_regimes E E.anchors
  have le : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.path.length ≤ E.path.length := by
    have read := congrArg List.length h.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at read
    omega
  have regI := regime_at_eq h.atStep_length (E.atStep_earlier _) h (regimes _ le)
  have drift := Endpoint.readings_sub_anchors_tendsto h ht regI
  have hσ : StrictMono ((H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.indexAt E h ∘ t) :=
    (Endpoint.indexAt_strictMono h).comp ht
  let σ := (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.indexAt E h ∘ t
  let x : ℕ → Space (n + k) := fun a =>
    (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.inputAt E h (E.anchors.point (t a))
  let offset' : ℕ → Space (n + k) := fun a => x a - B.point (s₁ (s₂ (σ a)))
  let y : ℕ → Space (n + k) := fun q => (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.anchors.point q
  have pt : ∀ q, y q = B.point (s₁ (s₂ q)) + offset q := fun q => congrFun ok.choose_spec q
  have small' : Tendsto offset' atTop (𝓝 0) := by
    have e := drift.add (small.comp hσ.tendsto_atTop)
    rw [add_zero] at e
    refine e.congr fun a => ?_
    change x a - y (σ a) + offset (σ a) = x a - B.point (s₁ (s₂ (σ a)))
    rw [pt, sub_add_eq_sub_sub, sub_add_cancel]
  have fixed' : ∀ a i, offset' a (Fin.natAdd n (H.oldFree i)) = 0 := by
    intro a j
    have e1 : x a (Fin.natAdd n (H.oldFree j)) = E.anchors.point (t a) (Fin.natAdd E.n (E.oldFree j)) :=
      h.input_original_free (E.anchors.point (t a)) j
    have e2 : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.anchors.point (σ a)
        (Fin.natAdd n (H.oldFree j)) = E.anchors.point (t a) (Fin.natAdd E.n (E.oldFree j)) :=
      h.anchor_original_free (t a) j
    have e3 : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.anchors.point (σ a)
        (Fin.natAdd n (H.oldFree j)) =
        B.point (s₁ (s₂ (σ a))) (Fin.natAdd n (H.oldFree j)) +
          offset (σ a) (Fin.natAdd n (H.oldFree j)) := congrFun (pt (σ a)) (Fin.natAdd n (H.oldFree j))
    rw [fixed (σ a) j, add_zero] at e3
    change x a (Fin.natAdd n (H.oldFree j)) - B.point (s₁ (s₂ (σ a))) (Fin.natAdd n (H.oldFree j)) = 0
    rw [e1, ← e3, e2, sub_self]
  obtain ⟨W, hW⟩ := regI
  have ok' : RegimeAt (Y 0).core (fun a => B.point (s₁ ((s₂ ∘ σ) a)) + offset' a) :=
    ⟨W, by
      rw [hW]
      funext a
      exact (add_sub_cancel _ _).symm⟩
  have points : ok'.choose.point =
      (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.inputAt E h ∘ E.anchors.point ∘ t := by
    rw [ok'.choose_spec]
    funext a
    exact add_sub_cancel _ _
  have start : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.FieldsAt
      (H.slot s₁ h₁ (s₂ ∘ σ) (h₂.comp hσ) offset' small' fixed' ok').endpoint
      ((H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.inputAt E h ∘ E.anchors.point ∘ t)
      ((H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint.indexAt E h ∘ id ∘ t) :=
    fieldsAt (H.slot s₁ h₁ s₂ h₂ offset small fixed ok)
      (H.slot s₁ h₁ (s₂ ∘ σ) (h₂.comp hσ) offset' small' fixed' ok') rfl rfl _ _ points rfl
  exact ⟨t, ht, regimes, _, ⟨s₂ ∘ σ, h₂.comp hσ, offset', small', fixed', ok', rfl⟩,
    (slot_instructions H s₁ h₁ (s₂ ∘ σ) (h₂.comp hσ) offset' small' fixed' ok').trans
      (slot_instructions H s₁ h₁ s₂ h₂ offset small fixed ok).symm, start⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every endpoint after a correction slot has a copy with the same fields
and instructions whose slot carries the anchors to the readings of the
final anchors along a selection, and whose later stages are anchored at
the readings of the final anchors, with the same input maps. -/
theorem slot_exact_copy (calculus : Packages.FormulaPacketClosure source) (H : StageHistory source Y B)
    {s₁ : ℕ → ℕ} {h₁ : StrictMono s₁} {s₂ : ℕ → ℕ} {h₂ : StrictMono s₂}
    {offset : ℕ → Space (n + k)} {small : Tendsto offset atTop (𝓝 0)}
    {fixed : ∀ a i, offset a (Fin.natAdd n (H.oldFree i)) = 0}
    {ok : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂ a)) + offset a)}
    {I E : Endpoint source} (hI : (H.slot s₁ h₁ s₂ h₂ offset small fixed ok).endpoint = I)
    (h : I.Earlier E) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∃ I' : Endpoint source,
      (∃ (s₂' : ℕ → ℕ) (h₂' : StrictMono s₂') (offset' : ℕ → Space (n + k))
        (small' : Tendsto offset' atTop (𝓝 0))
        (fixed' : ∀ a i, offset' a (Fin.natAdd n (H.oldFree i)) = 0)
        (ok' : RegimeAt (Y 0).core (fun a => B.point (s₁ (s₂' a)) + offset' a)),
        (H.slot s₁ h₁ s₂' h₂' offset' small' fixed' ok').endpoint = I') ∧
      I.FieldsAt I' (I.inputAt E h ∘ E.anchors.point ∘ t) (I.indexAt E h ∘ t) ∧
      ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
        E.FieldsAt E' (E.anchors.point ∘ (t ∘ v)) (t ∘ v) ∧ E'.instructions = E.instructions ∧
        HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
        ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
          (E.atStep (I.path.length + j)).FieldsAt (E'.atStep (I'.path.length + j))
            ((E.atStep (I.path.length + j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
            ((E.atStep (I.path.length + j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length + j)))
            (new : I'.Earlier (E'.atStep (I'.path.length + j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old) := by
  obtain ⟨t, ht, regimes, I', slotI', instr, start⟩ := slot_start H hI h
  obtain ⟨E', g, v, hv, sel, list, maps, tick, stages⟩ :=
    h.replay_completed_on_regime_with_maps calculus E.anchors id t ht regimes start
  have same : E'.instructions = E.instructions := by
    rw [list, instr, ← h.instructions_eq, List.take_append_drop]
  exact ⟨t, ht, I', slotI', start, E', g, v, hv, sel, same, maps, tick, stages⟩

#print axioms slot_instructions
#print axioms slot_start
#print axioms slot_exact_copy

end StageHistory

end Hilbert16.CleanRoom
