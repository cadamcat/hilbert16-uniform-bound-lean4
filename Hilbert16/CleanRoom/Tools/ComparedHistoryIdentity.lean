import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # Replaying identity steps on a fresh corresponding field list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The extra selection has already accounted for the prescribed
output reference indices. The literal selection can use the identity
clock on the freshly calculated fields. -/
theorem compared_subsequence (H : StageHistory source Y B) (s : ℕ → ℕ) (hs : StrictMono s) :
    Endpoint.ComparedStep H.endpoint (H.subsequence s hs).endpoint .select := by
  intro h t W W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,points,clock,common⟩ := replay
  let E := H.subsequence s hs
  let E' := H'.subsequence id strictMono_id
  let g := H'.subsequence_earlier id strictMono_id
  have pEq : W₀.point = W.point := by
    change W₀.point = H.endpoint.inputAt E.endpoint h ∘ W.point at read
    rwa [H.subsequence_inputAt s hs h,Function.id_comp] at read
  have tick := H'.subsequence_indexAt id strictMono_id g
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (W.point ∘ id) (t ∘ id) := by
    refine ⟨Tag',Z,E'.endpoint.anchors,E',rfl,free,?_,?_,common⟩
    · change B'.point ∘ id = W.point ∘ id
      rw [points,pEq]
    · exact Endpoint.selected_step_clock h g t id clock tick
  refine ⟨E'.endpoint,g,id,strictMono_id,ref,H'.subsequence_instructions id strictMono_id,?_,tick⟩
  rw [H'.subsequence_inputAt id strictMono_id g,H.subsequence_inputAt s hs h]

set_option backward.isDefEq.respectTransparency false in
/-- Since the completed references are already at the corrected
coordinates, the new point correction is zero. Its old free inputs,
chronological instruction and identity input map are retained. -/
theorem compared_adjust (H : StageHistory source Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    Endpoint.ComparedStep H.endpoint (H.adjust offset small fixed ok).endpoint .adjust := by
  intro h t W W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,points,clock,common⟩ := replay
  let E := H.adjust offset small fixed ok
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have pEq : W₀.point = W.point := by
    change W₀.point = H.endpoint.inputAt E.endpoint h ∘ W.point at read
    rwa [maps.1,Function.id_comp] at read
  let off : ℕ → Space (H.endpoint.n+H.endpoint.k) := fun _ => 0
  have small' : Tendsto off atTop (𝓝 0) := tendsto_const_nhds
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd H.endpoint.n (H'.oldFree i)) = 0 := rfl
  let ok' : RegimeAt (Z 0).core (fun a => B'.point a + off a) := ⟨B',by simp [off]⟩
  let E' := H'.adjust off small' fixed' ok'
  let g := H'.adjust_earlier off small' fixed' ok'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (W.point ∘ id) (t ∘ id) := by
    refine ⟨Tag',Z,E'.endpoint.anchors,E',rfl,free,?_,?_,common⟩
    · change ok'.choose.point = W.point ∘ id
      rw [ok'.choose_spec,points,pEq]
      simp [off]
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  refine ⟨E'.endpoint,g,id,strictMono_id,ref,H'.adjust_instructions off small' fixed' ok',?_,maps'.2⟩
  rw [maps'.1,maps.1]

#print axioms compared_subsequence
#print axioms compared_adjust

end Hilbert16.CleanRoom.StageHistory
