import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
/-! # Replaying identity input maps at the completed references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The selected reference points already lie at the desired output
regime. The replay adds the identity selection. -/
theorem completed_subsequence (H : StageHistory source Y B) (s : ℕ → ℕ) (hs : StrictMono s) :
    Endpoint.CompletedStep H.endpoint (H.subsequence s hs).endpoint .select := by
  intro h t W U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.subsequence s hs
  let E' := H'.subsequence id strictMono_id
  let g := H'.subsequence_earlier id strictMono_id
  have pEq : B'.point = W.point := by
    change B'.point = H.endpoint.inputAt E.endpoint h ∘ W.point at points
    rwa [H.subsequence_inputAt s hs h,Function.id_comp] at points
  have gIdx := H'.subsequence_indexAt id strictMono_id g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.subsequence_instructions id strictMono_id,?_,gIdx⟩
  · apply fieldsAt E E' rfl free (W.point ∘ id) (t ∘ id) pEq
    exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.subsequence_inputAt id strictMono_id g,H.subsequence_inputAt s hs h]

set_option backward.isDefEq.respectTransparency false in
/-- The actual reanchored point belongs to the old cut by admission
of the prescribed regime in the cut fields. -/
theorem completed_narrow (H : StageHistory source Y B) (U : Set (Space N)) (W : Set (Space K))
    (cut : Stage.cuttable Y U W) (inside : ∀ a, B.point a ∈ productSet U W) :
    Endpoint.CompletedStep H.endpoint (H.narrow U W cut inside).endpoint (.narrow U W) := by
  intro h t Q U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.narrow U W cut inside
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = Q.point := by
    change B'.point = H.endpoint.inputAt E.endpoint h ∘ Q.point at points
    rwa [maps.1,Function.id_comp] at points
  have inside' (a : ℕ) : B'.point a ∈ productSet U W := by rw [pEq]; exact Q.admissible a
  let E' := H'.narrow U W cut inside'
  let g := H'.narrow_earlier U W cut inside'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.narrow_instructions U W cut inside',?_,maps'.2⟩
  · apply fieldsAt E E' rfl free (Q.point ∘ id) (t ∘ id) pEq
    exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

set_option backward.isDefEq.respectTransparency false in
/-- At the completed reference both sides of a correction already
carry the same point. Replaying a zero offset preserves the actual
instruction and keeps every original free coordinate fixed. -/
theorem completed_adjust (H : StageHistory source Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    Endpoint.CompletedStep H.endpoint (H.adjust offset small fixed ok).endpoint .adjust := by
  intro h t W U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.adjust offset small fixed ok
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  let point : ℕ → Space (N+K) := B'.point
  have pEq : point = W.point := by
    change point = H.endpoint.inputAt E.endpoint h ∘ W.point at points
    rwa [maps.1,Function.id_comp] at points
  let off : ℕ → Space (N+K) := fun _ => 0
  have small' : Tendsto off atTop (𝓝 0) := tendsto_const_nhds
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd N (H'.oldFree i)) = 0 := rfl
  let ok' : RegimeAt (Y 0).core (fun a => point a + off a) :=
    ⟨W,by rw [pEq]; simp [off]⟩
  let E' := H'.adjust off small' fixed' ok'
  let g := H'.adjust_earlier off small' fixed' ok'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.adjust_instructions off small' fixed' ok',?_,maps'.2⟩
  · apply fieldsAt E E' rfl free (W.point ∘ id) (t ∘ id)
    · change ok'.choose.point = W.point ∘ id
      rw [ok'.choose_spec,pEq]
      simp [off]
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

#print axioms completed_subsequence
#print axioms completed_narrow
#print axioms completed_adjust

end Hilbert16.CleanRoom.StageHistory
