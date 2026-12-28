import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Replaying selections, cuts and corrections at the selected hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

variable {U V U' V' : Endpoint source}

theorem selected_step_clock (h : U.Earlier V) (g : U'.Earlier V') (t v : ℕ → ℕ)
    (clock : U'.index = U.index ∘ (U.indexAt V h ∘ t)) (idx : U'.indexAt V' g = v) :
    V'.index = V.index ∘ (t ∘ v) := by
  rw [g.index_eq,h.index_eq,clock,idx]
  rfl

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The selected start is already on the desired old selection clock,
so the replayed instruction may select the identity clock. -/
theorem selected_subsequence (H : StageHistory source Y B) (s : ℕ → ℕ) (hs : StrictMono s) :
    Endpoint.SelectedStep H.endpoint (H.subsequence s hs).endpoint .select := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.subsequence s hs
  let E' := H'.subsequence id strictMono_id
  let g := H'.subsequence_earlier id strictMono_id
  have atIdx := H.subsequence_indexAt s hs h
  have gIdx := H'.subsequence_indexAt id strictMono_id g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.subsequence_instructions id strictMono_id,?_,gIdx⟩
  · apply selectedFields E E' rfl free (t ∘ id)
    · change B'.point = B.point ∘ (s ∘ t)
      change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
      rwa [atIdx] at points
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.subsequence_inputAt id strictMono_id g,H.subsequence_inputAt s hs h]

set_option backward.isDefEq.respectTransparency false in
/-- A recut reuses the same ordinary and free rooms, and the selected
anchors still lie in that product. -/
theorem selected_narrow (H : StageHistory source Y B) (U : Set (Space N)) (W : Set (Space K))
    (cut : Stage.cuttable Y U W) (inside : ∀ a, B.point a ∈ productSet U W) :
    Endpoint.SelectedStep H.endpoint (H.narrow U W cut inside).endpoint (.narrow U W) := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.narrow U W cut inside
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = B.point ∘ t := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
    rwa [maps.2] at points
  have inside' (a : ℕ) : B'.point a ∈ productSet U W := by rw [pEq]; exact inside (t a)
  let E' := H'.narrow U W cut inside'
  let g := H'.narrow_earlier U W cut inside'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .narrow U W)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.narrow_instructions U W cut inside',?_,maps'.2⟩
  · apply selectedFields E E' rfl free (t ∘ id)
    · exact pEq
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

set_option backward.isDefEq.respectTransparency false in
/-- The point correction restricted to the same selection still
converges to zero and fixes all original free inputs. -/
theorem selected_adjust (H : StageHistory source Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) :
    Endpoint.SelectedStep H.endpoint (H.adjust offset small fixed ok).endpoint .adjust := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.adjust offset small fixed ok
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = B.point ∘ t := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
    rwa [maps.2] at points
  let off := offset ∘ t
  have small' : Tendsto off atTop (𝓝 0) := small.comp ht.tendsto_atTop
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd N (H'.oldFree i)) = 0 := by
    rw [free]
    exact fixed (t a) i
  let point : ℕ → Space (N+K) := B'.point
  let ok' : RegimeAt (Y 0).core (fun a => point a + off a) :=
    ⟨reindex ok.choose t ht,by
      have pointEq : point = B.point ∘ t := pEq
      rw [pointEq]
      funext a
      exact congrFun ok.choose_spec (t a)⟩
  let E' := H'.adjust off small' fixed' ok'
  let g := H'.adjust_earlier off small' fixed' ok'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.adjust_instructions off small' fixed' ok',?_,maps'.2⟩
  · apply selectedFields E E' rfl free (t ∘ id)
    · change ok'.choose.point = ok.choose.point ∘ (t ∘ id)
      rw [ok'.choose_spec,ok.choose_spec]
      have pointEq : point = B.point ∘ t := pEq
      rw [pointEq]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

end StageHistory

#print axioms Endpoint.selected_step_clock
#print axioms StageHistory.selected_subsequence
#print axioms StageHistory.selected_narrow
#print axioms StageHistory.selected_adjust

end Hilbert16.CleanRoom
