import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedSteps
import Hilbert16.CleanRoom.Tools.ReplayNamedAdjustment
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestCorrectionBox
/-! # Compared reference points on a closed comparison

A closed comparison of two charts stays closed when both charts select
synchronized subsequences of their anchors and then move them to points which
the comparison matches. The selection is paired with the selection, the
adjustment with the adjustment, each through the comparison of the stage before.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–262,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem adjust_path (E : Endpoint source) {offset : ℕ → Space (E.n + E.k)}
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) :
    (E.adjustCoordinates offset small fixed ok).path = Position.append E E.path .adjust id id := by
  cases E
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Synchronized selections and adjustments to matched points keep a closed
comparison closed. The pairing may end in quiet operations, since a selection
opens. Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–262,383–401`. -/
theorem select_adjust_closed {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (here : p.FrontStage sub) {l : Bool} (pairs : ClosedPairs p sub true l E.path D.path)
    (names : E.d = D.d)
    {old new anchor : ℕ → ℕ} (hold : StrictMono old) (hnew : StrictMono new) (hanchor : StrictMono anchor)
    (clock : ∀ a, sub (new a) = old (anchor a))
    {offE : ℕ → Space ((E.selectAnchors old hold).n + (E.selectAnchors old hold).k)}
    {offD : ℕ → Space ((D.selectAnchors new hnew).n + (D.selectAnchors new hnew).k)}
    (smallE : Tendsto offE atTop (𝓝 0)) (smallD : Tendsto offD atTop (𝓝 0))
    (fixedE : ∀ a i, offE a (Fin.natAdd (E.selectAnchors old hold).n ((E.selectAnchors old hold).oldFree i)) = 0)
    (fixedD : ∀ a i, offD a (Fin.natAdd (D.selectAnchors new hnew).n ((D.selectAnchors new hnew).oldFree i)) = 0)
    (okE : RegimeAt ((E.selectAnchors old hold).slots 0).core
      (fun a => (E.selectAnchors old hold).anchors.point a + offE a))
    (okD : RegimeAt ((D.selectAnchors new hnew).slots 0).core
      (fun a => (D.selectAnchors new hnew).anchors.point a + offD a))
    (hits : ∀ a, p.project (okD.choose.point a) = okE.choose.point (anchor a)) :
    ((p.selectAnchors hold hnew).adjustCoordinates smallE smallD fixedE fixedD okE okD).Closed anchor ∧
      ((p.selectAnchors hold hnew).adjustCoordinates smallE smallD fixedE fixedD okE okD).FrontRoom ∧
      ((E.selectAnchors old hold).adjustCoordinates offE smallE fixedE okE).d =
        ((D.selectAnchors new hnew).adjustCoordinates offD smallD fixedD okD).d ∧
      ((p.selectAnchors hold hnew).adjustCoordinates smallE smallD fixedE fixedD okE okD).FrontStage anchor ∧
      ClosedPairs ((p.selectAnchors hold hnew).adjustCoordinates smallE smallD fixedE fixedD okE okD) anchor
        true false ((E.selectAnchors old hold).adjustCoordinates offE smallE fixedE okE).path
        ((D.selectAnchors new hnew).adjustCoordinates offD smallD fixedD okD).path := by
  have pairsT : ClosedPairs p sub true true E.path D.path := by
    cases l with
    | false => exact pairs.allow_last
    | true => exact pairs
  have closed : p.Closed sub := .stage here pairsT
  -- the synchronized selection
  let E₁ := E.selectAnchors old hold
  let D₁ := D.selectAnchors new hnew
  let out₁ := p.selectAnchors hold hnew
  have same₁ : out₁.SameStage anchor :=
    p.sameStage_selectAnchors hold hnew here.1 hanchor (Eventually.of_forall clock)
  have ins₁ : out₁.sameInsertion p := ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩
  have room₁ : out₁.FrontRoom := here.2.2.2.1.selectAnchors hold hnew
  obtain ⟨prior, oldMap, oldTime⟩ := Endpoint.at_last_step (E.selectAnchors_path old hold)
  obtain ⟨later, newMap, newTime⟩ := Endpoint.at_last_step (D.selectAnchors_path new hnew)
  have left₁ : E₁.path = Position.append E E.path .select (E.inputAt E₁ prior) (E.indexAt E₁ prior) := by
    rw [oldMap, oldTime]
    exact E.selectAnchors_path old hold
  have right₁ : D₁.path = Position.append D D.path .select (D.inputAt D₁ later) (D.indexAt D₁ later) := by
    rw [newMap, newTime]
    exact D.selectAnchors_path new hnew
  have pairs₁ := pairs.append_nonstore closed here.2.2.2.1 (fun _ => names) here.1 (out := out₁) ins₁ rfl
    (fun _ => rfl) prior later left₁ right₁ (by simp [Retention.step]) rfl
    (by rw [oldTime, newTime]; exact clock)
    (by
      intro a' b'
      have oldInput : E.inputAt E₁ a' = id := oldMap
      have newInput : D.inputAt D₁ b' = id := newMap
      rw [oldInput, newInput]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
    (fun _ => trivial) (.of_not_narrow fun _ _ h => by cases h)
  have front₁ : out₁.FrontStage anchor :=
    here.advance prior later ins₁ same₁ here.2.1 here.2.2.1 room₁
  have closed₁ : out₁.Closed anchor := .stage front₁ pairs₁.1.allow_last
  -- the synchronized adjustment
  let E₂ := E₁.adjustCoordinates offE smallE fixedE okE
  let D₂ := D₁.adjustCoordinates offD smallD fixedD okD
  let out₂ := out₁.adjustCoordinates smallE smallD fixedE fixedD okE okD
  have admit : ∀ᶠ a in atTop, p.FreeAdmitted (okD.choose.point a) := Eventually.of_forall fun a => by
    unfold FreeAdmitted
    rw [hits a]
    exact ((E₁.field.core.real_domain_product _).mp (okE.choose.admissible _)).2
  have box := here.2.2.1.boxAt okD.choose admit
  have same₂ : out₂.SameStage anchor :=
    ⟨same₁.1, Eventually.of_forall fun a => hits a, same₁.2.2.1, box, same₁.2.2.2.2⟩
  have ins₂ : out₂.sameInsertion out₁ := ⟨HEq.rfl, HEq.rfl, here.2.1, rfl⟩
  have oldPath : E₂.path = Position.append E₁ E₁.path .adjust id id := adjust_path E₁ smallE fixedE okE
  have newPath : D₂.path = Position.append D₁ D₁.path .adjust id id := adjust_path D₁ smallD fixedD okD
  obtain ⟨a, aMap, aTime⟩ := Endpoint.at_last_step oldPath
  obtain ⟨b, bMap, bTime⟩ := Endpoint.at_last_step newPath
  have left₂ : E₂.path = Position.append E₁ E₁.path .adjust (E₁.inputAt E₂ a) (E₁.indexAt E₂ a) := by
    rw [aMap, aTime]
    exact oldPath
  have right₂ : D₂.path = Position.append D₁ D₁.path .adjust (D₁.inputAt D₂ b) (D₁.indexAt D₂ b) := by
    rw [bMap, bTime]
    exact newPath
  have room₂ : out₂.FrontRoom := FrontRoom.of_append_adjust left₂ right₂ room₁ (fun m => m) (fun m => m)
  have pairs₂ := pairs₁.1.append_nonstore closed₁ room₁ pairs₁.2 same₁ (out := out₂) ins₂ rfl
    (fun _ => rfl) a b left₂ right₂ (by simp [Retention.step]) rfl
    (by rw [aTime, bTime]; exact fun _ => rfl)
    (by
      intro a' b'
      have oldInput : E₁.inputAt E₂ a' = id := aMap
      have newInput : D₁.inputAt D₂ b' = id := bMap
      rw [oldInput, newInput]
      exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl)
    (fun _ => trivial) (.of_not_narrow fun _ _ h => by cases h)
  have front₂ : out₂.FrontStage anchor :=
    front₁.advance a b ins₂ same₂ here.2.1 here.2.2.1 room₂
  exact ⟨.stage front₂ pairs₂.1.allow_last, room₂, pairs₂.2 rfl, front₂, pairs₂.1⟩

#print axioms select_adjust_closed

end Hilbert16.CleanRoom.Retention
