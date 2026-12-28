import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedHistoryDrop
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # The stages of a chart read again without designated selections

A chart whose instructions after a start are some instructions followed by a
tail is read again from a selection of its start with designated selections of
the first part omitted. Every stage within the tail is read again as the stage
of the new chart after the same part of the tail, on a selection of the old
stage with the same fields.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:35–58,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem heq_comp' {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α = α') (hb : β = β') (hc : γ = γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf, eq_of_heq hg]

private theorem path_length_of_instructions {E : Endpoint source} {l : List Instruction}
    (list : E.instructions = l) : E.path.length = l.length := by
  rw [← list]
  simp [Endpoint.instructions]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Omitting designated selections before a tail keeps every stage within the
tail, on a selection with the same fields. -/
theorem Earlier.replay_drop_selections_stages {I I' : Endpoint source} (old new : List Instruction)
    (drop : SelectDrop old new) :
    ∀ (tl : List Instruction) {E : Endpoint source} (h : I.Earlier E),
      E.instructions = I.instructions ++ new ++ tl →
      ∀ (t : ℕ → ℕ), StrictMono t → I.SelectedFields I' (I.indexAt E h ∘ t) →
      ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
        E.SelectedFields E' (t ∘ v) ∧ E'.instructions = I'.instructions ++ old ++ tl ∧
        HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
        ∀ l ≤ tl.length, ∃ u : ℕ → ℕ, StrictMono u ∧
          (E.atStep (I.instructions.length + new.length + l)).SelectedFields
            (E'.atStep (I'.instructions.length + old.length + l)) u := by
  intro tl
  induction tl using List.reverseRecOn with
  | nil =>
    intro E h list t ht start
    obtain ⟨E', g, v, hv, sel, instr, maps, idx⟩ :=
      h.replay_drop_selections old new drop (by simpa using list) t ht start
    refine ⟨E', g, v, hv, sel, by simpa using instr, maps, idx, ?_⟩
    intro l hl
    have l0 : l = 0 := by simpa using hl
    subst l0
    have lenE : I.instructions.length + new.length + 0 = E.path.length := by
      rw [path_length_of_instructions list]
      simp
    have lenE' : I'.instructions.length + old.length + 0 = E'.path.length := by
      rw [path_length_of_instructions instr]
      simp
    rw [lenE, lenE', E.atStep_length, E'.atStep_length]
    exact ⟨t ∘ v, ht.comp hv, sel⟩
  | append_singleton tl i ih =>
    intro E h list t ht start
    obtain ⟨U, p, q, steps, one, leaf, _⟩ :=
      h.lastOfSuffix (new ++ tl) i (by simpa only [List.append_assoc] using list)
    let t₀ := U.indexAt E q ∘ t
    have ht₀ : StrictMono t₀ := (Endpoint.indexAt_strictMono q).comp ht
    have base : I.SelectedFields I' (I.indexAt U p ∘ t₀) := by
      rwa [Endpoint.indexAt_trans p q] at start
    obtain ⟨U', g, v, hv, ref, list', maps, tick, stages⟩ :=
      ih p (by rw [steps, List.append_assoc]) t₀ ht₀ base
    have ready : U.SelectedFields U' (U.indexAt E q ∘ (t ∘ v)) := ref
    obtain ⟨E', g', w, hw, final, list'', maps', tick'⟩ := leaf q (t ∘ v) (ht.comp hv) U' ready
    have instrE' : E'.instructions = I'.instructions ++ old ++ (tl ++ [i]) := by
      rw [list'', list', List.append_assoc]
    refine ⟨E', g.trans g', v ∘ w, hv.comp hw, final, instrE', ?_, ?_, ?_⟩
    · rw [Endpoint.inputAt_trans g g', Endpoint.inputAt_trans p q]
      exact heq_comp' final.space_eq.symm ref.space_eq.symm start.space_eq.symm maps maps'
    · rw [Endpoint.indexAt_trans g g', tick, tick']
    · intro l hl
      have lenU : U.path.length = I.instructions.length + new.length + tl.length := by
        rw [path_length_of_instructions steps]
        simp [Nat.add_assoc]
      have lenU' : U'.path.length = I'.instructions.length + old.length + tl.length := by
        rw [path_length_of_instructions list']
        simp only [List.length_append]
      rcases Nat.lt_or_ge tl.length l with big | small
      · have eq : l = tl.length + 1 := by simp at hl; omega
        subst eq
        have lenE : I.instructions.length + new.length + (tl.length + 1) = E.path.length := by
          rw [path_length_of_instructions list]
          simp [Nat.add_assoc]
        have lenE' : I'.instructions.length + old.length + (tl.length + 1) = E'.path.length := by
          rw [path_length_of_instructions instrE']
          simp [Nat.add_assoc]
        rw [lenE, lenE', E.atStep_length, E'.atStep_length]
        exact ⟨t ∘ (v ∘ w), ht.comp (hv.comp hw), final⟩
      · rw [q.atStep_le (by omega), g'.atStep_le (by omega)]
        exact stages l small

#print axioms Earlier.replay_drop_selections_stages

end Hilbert16.CleanRoom.Endpoint
