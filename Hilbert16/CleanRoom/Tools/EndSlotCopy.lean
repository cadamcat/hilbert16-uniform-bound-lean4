import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.ClosedCount
import Hilbert16.CleanRoom.Tools.ClosedLiftReferences
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.ExactSlotReplay
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PairwiseReplay
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # A copy of a calculation with its start at the readings of its hits

The start of a calculation on a closed start is moved to the readings of the
final anchors by one selection and one correction at its end, and the old chart
is selected along the hits with a zero correction at its end. The selection is
paired with the selection and the correction with the correction, so the closed
start is the old one with two pairs appended. The changes are replayed at the
readings. The new start is anchored at the readings of the new final anchors,
which are a selection of the old ones, and the copy reads the old maps.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–262,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

private theorem regime_at_eq {U I E : Endpoint source} (eq : U = I) (hU : U.Earlier E)
    (h : I.Earlier E) {x : ℕ → Space (E.n + E.k)}
    (r : RegimeAt U.field.core (U.inputAt E hU ∘ x)) : RegimeAt I.field.core (I.inputAt E h ∘ x) := by
  subst eq
  exact r

private theorem adjust_path (E : Endpoint source) {offset : ℕ → Space (E.n + E.k)}
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) :
    (E.adjustCoordinates offset small fixed ok).path = Position.append E E.path .adjust id id := by
  cases E
  rfl

/-- A selection followed by a correction appends a selection and a correction. -/
theorem selectAdjust_instructions (E : Endpoint source) (s : ℕ → ℕ) (hs : StrictMono s)
    {offset : ℕ → Space ((E.selectAnchors s hs).n + (E.selectAnchors s hs).k)}
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd (E.selectAnchors s hs).n ((E.selectAnchors s hs).oldFree i)) = 0)
    (ok : RegimeAt ((E.selectAnchors s hs).slots 0).core
      (fun a => (E.selectAnchors s hs).anchors.point a + offset a)) :
    ((E.selectAnchors s hs).adjustCoordinates offset small fixed ok).instructions =
      E.instructions ++ [.select, .adjust] := by
  have e1 := StageHistory.adjust_instructions (E.history.subsequence s hs) offset small fixed ok
  have e2 := StageHistory.subsequence_instructions E.history s hs
  refine e1.trans ?_
  rw [e2, List.append_assoc]
  rfl

/-- Every stage stays a stage after a selection followed by a correction. -/
theorem Earlier.selectAdjust {Q E : Endpoint source} (h : Q.Earlier E) (s : ℕ → ℕ) (hs : StrictMono s)
    {offset : ℕ → Space ((E.selectAnchors s hs).n + (E.selectAnchors s hs).k)}
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd (E.selectAnchors s hs).n ((E.selectAnchors s hs).oldFree i)) = 0)
    (ok : RegimeAt ((E.selectAnchors s hs).slots 0).core
      (fun a => (E.selectAnchors s hs).anchors.point a + offset a)) :
    Q.Earlier ((E.selectAnchors s hs).adjustCoordinates offset small fixed ok) := by
  obtain ⟨last, _, _⟩ := Endpoint.at_last_step (adjust_path (E.selectAnchors s hs) small fixed ok)
  exact (h.selectAnchors s hs).trans last

end Endpoint

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A calculation on a closed start in the stage form has a copy whose start
is anchored at the readings of its final anchors: the old chart selected along
the hits with a zero correction, the start selected and corrected to the
readings, the two corrections paired, and the changes replayed at the readings.
The copy reads the old maps along a selection of the old hits. -/
theorem Segment.end_slot_copy (calculus : Packages.FormulaPacketClosure source)
    {Z I E : Endpoint source} (S : Segment Z I E) (hits : S.Hits)
    (here : S.retention.FrontStage S.clock)
    (pairs : Retention.ClosedPairs S.retention S.clock true true Z.path I.path) (names : Z.d = I.d) :
    ∃ (Z' I' E' : Endpoint source) (S' : Segment Z' I' E') (ν τ : ℕ → ℕ),
      StrictMono ν ∧ S.QuietCopy S' ν τ ∧ Z.Earlier Z' ∧ I.Earlier I' ∧
      Z'.instructions = Z.instructions ++ [.select, .adjust] ∧
      I'.instructions = I.instructions ++ [.select, .adjust] ∧
      S'.retention.Closed S'.clock ∧ S'.retention.FrontStage S'.clock ∧ S'.clock = id ∧
      HEq S'.changes S.changes ∧ HEq S'.retention.free S.retention.free ∧
      (∃ (x : ℕ → Space (I.n+I.k)) (s : ℕ → ℕ), I.FieldsAt I' x s ∧
        s ∘ I'.indexAt E' S'.earlier = I.indexAt E S.earlier ∘ τ) ∧ S.ReplayGeometry S' ∧
      (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
      ∀ a, I'.inputAt E' S'.earlier (E'.anchors.point a) =
        I'.anchors.point (I'.indexAt E' S'.earlier a) := by
  obtain ⟨t, ht, regimes⟩ := Endpoint.common_pullback_regimes E E.anchors
  have le : I.path.length ≤ E.path.length := by
    have read := congrArg List.length S.earlier.instructions_eq
    simp only [List.length_take, Endpoint.instructions, List.length_map] at read
    omega
  have regD : RegimeAt I.field.core (I.inputAt E S.earlier ∘ E.anchors.point ∘ t) :=
    Endpoint.regime_at_eq S.earlier.atStep_length (E.atStep_earlier _) S.earlier (regimes _ le)
  have drift := Endpoint.readings_sub_anchors_tendsto S.earlier ht regD
  have hσ : StrictMono (I.indexAt E S.earlier ∘ t) := (Endpoint.indexAt_strictMono S.earlier).comp ht
  -- the start, selected and corrected to the readings
  let σ := I.indexAt E S.earlier ∘ t
  let I₁ := I.selectAnchors σ hσ
  let offset : ℕ → Space (I₁.n + I₁.k) := fun a =>
    I.inputAt E S.earlier (E.anchors.point (t a)) - I.anchors.point (σ a)
  have small : Tendsto offset atTop (𝓝 0) := drift
  have fixed : ∀ a i, offset a (Fin.natAdd I₁.n (I₁.oldFree i)) = 0 := by
    intro a j
    have e1 := S.earlier.input_original_free (E.anchors.point (t a)) j
    have e2 := S.earlier.anchor_original_free (t a) j
    change I.inputAt E S.earlier (E.anchors.point (t a)) (Fin.natAdd I.n (I.oldFree j)) -
      I.anchors.point (I.indexAt E S.earlier (t a)) (Fin.natAdd I.n (I.oldFree j)) = 0
    rw [e1, e2, sub_self]
  obtain ⟨W, hW⟩ := regD
  have ok : RegimeAt (I₁.slots 0).core (fun a => I₁.anchors.point a + offset a) :=
    ⟨W, by
      rw [hW]
      funext a
      exact (add_sub_cancel _ _).symm⟩
  have points : ok.choose.point = I.inputAt E S.earlier ∘ E.anchors.point ∘ t := by
    rw [ok.choose_spec]
    funext a
    exact add_sub_cancel _ _
  let I' := I₁.adjustCoordinates offset small fixed ok
  have start : I.FieldsAt I' (I.inputAt E S.earlier ∘ E.anchors.point ∘ t) σ :=
    StageHistory.fieldsAt I.history (I₁.history.adjust offset small fixed ok) rfl rfl _ _ points rfl
  -- the old chart along the hits, with a zero correction
  have hν : StrictMono (S.clock ∘ σ) := here.1.1.comp hσ
  let ν := S.clock ∘ σ
  let Z₁ := Z.selectAnchors ν hν
  let zero : ℕ → Space (Z₁.n + Z₁.k) := fun _ => 0
  have zsmall : Tendsto zero atTop (𝓝 0) := tendsto_const_nhds
  have zfixed : ∀ a i, zero a (Fin.natAdd Z₁.n (Z₁.oldFree i)) = 0 := fun _ _ => rfl
  have zok : RegimeAt (Z₁.slots 0).core (fun a => Z₁.anchors.point a + zero a) :=
    ⟨Z₁.anchors, by
      funext a
      exact (add_zero _).symm⟩
  have zpoints : zok.choose.point = Z.anchors.point ∘ ν := by
    rw [zok.choose_spec]
    funext a
    exact add_zero _
  let Z' := Z₁.adjustCoordinates zero zsmall zfixed zok
  have physical : Z.SelectedFields Z' ν :=
    ⟨zok.choose, Z₁.history.adjust zero zsmall zfixed zok, rfl, rfl, zpoints, rfl⟩
  -- the corrected start projects onto the old anchors at the hits
  have hitsEq : ∀ a, S.retention.project (ok.choose.point a) = zok.choose.point (id a) := by
    intro a
    rw [points, zpoints]
    exact hits.exact_hit (t a)
  obtain ⟨closed, _, _, front, _⟩ := Retention.select_adjust_closed here pairs names hν hσ strictMono_id
    (fun _ => rfl) zsmall small zfixed fixed zok ok hitsEq
  -- the changes replayed at the readings
  obtain ⟨E', g, v, hv, sel, list, maps, tick, stages, pairwise⟩ :=
    S.earlier.replay_completed_on_regime_pairwise calculus E.anchors id t ht regimes start
  obtain ⟨BE, HE, hE, freeE, pointsE, indexE⟩ := sel
  subst hE
  have instrI : I'.instructions = I.instructions ++ [.select, .adjust] :=
    Endpoint.selectAdjust_instructions I σ hσ small fixed ok
  have instrZ : Z'.instructions = Z.instructions ++ [.select, .adjust] :=
    Endpoint.selectAdjust_instructions Z ν hν zsmall zfixed zok
  have tail : E.instructions.drop I.path.length = S.changes.flatMap Change.instructions := by
    rw [← S.expands]
    have hl : I.path.length = I.instructions.length := by simp [Endpoint.instructions]
    rw [hl, List.drop_left]
  let S' : Segment Z' I' HE.endpoint :=
    { retention := (S.retention.selectAnchors hν hσ).adjustCoordinates zsmall small zfixed fixed zok ok
      clock := id
      initial := closed.starts
      earlier := g
      sameFlag := S.sameFlag
      sameFree := S.sameFree
      changes := S.changes
      expands := by
        rw [list, tail] }
  have mapEq := eq_of_heq maps
  have copy : S.QuietCopy S' ν (t ∘ v) := by
    refine ⟨physical, ⟨BE, HE, rfl, freeE, pointsE, indexE⟩, ht.comp hv, rfl, rfl, rfl, rfl, HEq.rfl,
      ?_, ?_, maps, ?_, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    · funext a
      show S.clock (σ (id (I'.indexAt HE.endpoint g a))) = S.clock (I.indexAt E S.earlier (t (v a)))
      rw [tick]
      rfl
    · apply heq_of_eq
      funext x
      show S.retention.project (I'.inputAt HE.endpoint g x) = S.retention.project (I.inputAt E S.earlier x)
      rw [mapEq]
    · rw [Change.map_cast_rfl]
      exact Change.QuietlyExtends.refl _
  have aligned : ∀ a, I'.inputAt HE.endpoint g (HE.endpoint.anchors.point a) =
      I'.anchors.point (I'.indexAt HE.endpoint g a) :=
    fun a => (Endpoint.reading_of_fields S.earlier g start ⟨BE, HE, rfl, freeE, pointsE, indexE⟩ maps a).symm
  have geo : S.ReplayGeometry S' :=
    ⟨fun a ha => by
      obtain ⟨s, _, receipt, _⟩ := stages a ha
      exact ⟨_, _, receipt⟩, pairwise⟩
  exact ⟨Z', I', HE.endpoint, S', ν, t ∘ v, hν, copy,
    Endpoint.Earlier.selectAdjust (Or.inl rfl) ν hν zsmall zfixed zok,
    Endpoint.Earlier.selectAdjust (Or.inl rfl) σ hσ small fixed ok, instrZ, instrI, closed, front, rfl,
    HEq.rfl, HEq.rfl, ⟨_, _, start, by
      funext a
      show σ (I'.indexAt HE.endpoint g a) = I.indexAt E S.earlier (t (v a))
      rw [tick]
      rfl⟩, geo, stages, aligned⟩

#print axioms Endpoint.selectAdjust_instructions
#print axioms Segment.end_slot_copy

end Hilbert16.CleanRoom
