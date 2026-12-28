import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentSolve
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
/-! # Replaying a history on the same fields at selected anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- The fields and the original free embedding are literal copies;
the anchors and the original root times are selected on one clock.
The two stage histories themselves may have different prefixes. -/
def SelectedFields (U V : Endpoint source) (t : ℕ → ℕ) : Prop :=
  ∃ (B' : PacketRegimeWitness U.field.core) (H' : StageHistory source U.slots B'),
    H'.endpoint = V ∧ H'.oldFree = U.oldFree ∧
      B'.point = U.anchors.point ∘ t ∧ V.index = U.index ∘ t

/-- Replay one actual instruction when the new initial regime already
selects the old step's output clock. Only a further cofinal selection
of that same clock is allowed. -/
def SelectedStep (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ), StrictMono t → ∀ U' : Endpoint source,
    SelectedFields U U' (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      SelectedFields V V' (t ∘ v) ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y Z : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

/-- A same-field selected history can be recorded at its actual
endpoints without identifying their earlier prefixes. -/
theorem selectedFields (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (fields : Z = Y) (free : H'.oldFree = H.oldFree) (t : ℕ → ℕ)
    (points : B'.point = B.point ∘ t) (clock : H'.endpoint.index = H.endpoint.index ∘ t) :
    H.endpoint.SelectedFields H'.endpoint t := by
  subst Z
  exact ⟨B',H',rfl,free,points,clock⟩

set_option backward.isDefEq.respectTransparency false in
/-- A store selects the same slot and the same room on the reindexed
start. Its new mandatory tail is a further cofinal selection. -/
theorem selected_store (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok) :
    Endpoint.SelectedStep H.endpoint (H.absorb f adm ok pos can).endpoint (.absorb f) := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.absorb f adm ok pos can
  let N₀ := (Stage.store_tail Y B f ok H.ready can).choose
  have atIdx : H.endpoint.indexAt E.endpoint h = fun a => a + N₀ := H.absorb_indexAt f adm ok pos can h
  have pEq : B'.point = B.point ∘ ((fun a => a+N₀) ∘ t) := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at points
    rwa [atIdx] at points
  have adm' : Stage.wellFormed Y B' f := by
    unfold Stage.wellFormed at adm ⊢
    rw [pEq]
    have hN : StrictMono (fun a : ℕ => a+N₀) := fun _ _ h => Nat.add_lt_add_right h _
    exact PacketFormula.Admissible.comp (hN.comp ht).tendsto_atTop f adm
  have ok' : (H'.packet f).isSome := by
    change (f.interpret Y B').isSome
    rw [← PacketFormula.interpret_regime_irrel Y B B' f]
    exact ok
  have pos' : ((H'.packet f).get ok').Positive := by
    change ((f.interpret Y B').get ok').Positive
    rw [← Stage.interpreted_regime_irrel Y B B' f ok ok']
    exact pos
  let can' := (Stage.canStore_regime_irrel Y B B' f ok ok').mp can
  let E' := H'.absorb f adm' ok' pos' can'
  let N₁ := (Stage.store_tail Y B' f ok' H'.ready can').choose
  let v (a : ℕ) := a+N₁
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  let g := (Endpoint.at_last_step (H'.absorb_path f adm' ok' pos' can')).choose
  have gIdx : H'.endpoint.indexAt E'.endpoint g = v := H'.absorb_indexAt f adm' ok' pos' can' g
  refine ⟨E'.endpoint,g,v,hv,?_,H'.absorb_instructions f adm' ok' pos' can',?_,gIdx⟩
  · apply selectedFields E E' (Stage.store_regime_irrel Y B' B f ok' ok can' can) free (t ∘ v)
    · funext q
      change B'.point (v q) = B.point (t (v q)+N₀)
      rw [pEq]
      rfl
    · rw [g.index_eq,h.index_eq,clock,gIdx]
      rfl
  · rw [H'.absorb_inputAt f adm' ok' pos' can' g,H.absorb_inputAt f adm ok pos can h]

end StageHistory

#print axioms StageHistory.selectedFields
#print axioms StageHistory.selected_store

end Hilbert16.CleanRoom
