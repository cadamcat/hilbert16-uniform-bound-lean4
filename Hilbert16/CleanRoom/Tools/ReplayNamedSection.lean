import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedOrdinaryMove
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestMovedBackgrounds
import Hilbert16.CleanRoom.Tools.RetestReplaySection
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
/-! # Replaying a zero section with retained scalar names

Source: `05-elimination.tex:636–659,870–909,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+1) 0}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+1) 0}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

/-- A selection of the replaying chart alone has commuting input maps. -/
theorem Retention.selectRight_adjacentMaps {E D : Endpoint source} (p : Retention E D) {t : ℕ → ℕ}
    (ht : StrictMono t) : p.AdjacentMaps (p.selectRight ht) := by
  intro o n
  have inE : E.inputAt E o = id := Endpoint.inputAt_refl o
  have inD : D.inputAt (D.selectAnchors t ht) n = id := D.history.subsequence_inputAt t ht n
  rw [inE,inD]
  exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl

set_option backward.isDefEq.respectTransparency false in
/-- The selected refined product admits the actual zero section.
The retained names, dependent background arrays and preceding input
maps pass to that section on the selected reference clock. -/
theorem Retention.replay_named_section [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint)
    (old : ((Move.section NU).calculate YU).isSome)
    (points : RegimeAt ((Move.section NU).slots YU old 0).core ((Move.section NU).sample KU BU.point))
    {sub : ℕ → ℕ} (same : p.SameStage sub) (passive : p.Passive)
    (embedded : p.EmbeddedFreeSteps sub) (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (HW.endpoint.anchors.point a) = HU.endpoint.anchors.point (sub a))
    {J : Endpoint source} {t : ℕ → ℕ} (keep : p.KeepsAddedAt J t)
    (cuts : HW.chain.cutsAdmit (fun x : Space KW => x ∘ p.free ∈ HU.endpoint.field.core.freeDomain)) :
    Reached source fun V => V.first = HW.endpoint.first ∧
      ∃ (out : Retention (HU.move (Move.section NU) old points).endpoint V) (w : ℕ → ℕ) (hw : StrictMono w),
        out.sameInsertion p ∧ (∃ js, p.Trace out [.restrict NU] js) ∧ out.Passive ∧ out.SameStage (sub ∘ w) ∧
        out.MatchesAlongFree ∧ out.BackgroundSeries ∧ out.EmbeddedFreeSteps (sub ∘ w) ∧
        (∀ a, out.project (V.anchors.point a) = (HU.move (Move.section NU) old points).endpoint.anchors.point (sub (w a))) ∧
        out.KeepsAddedAt J (t ∘ w) ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ (HU.move (Move.section NU) old points).endpoint.field.core.freeDomain) ∧
        p.ClosesTo out sub (sub ∘ w) ∧
        (∃ g : HW.endpoint.Earlier V, HW.endpoint.indexAt V g = w) ∧
        SectionOf (HW.subsequence w hw).endpoint V ∧
        (∀ i, (out.slot i).val = (p.slot i).val) ∧
        ∃ (ok : ((Move.section NW).calculate YW).isSome)
          (points : RegimeAt ((Move.section NW).slots YW ok 0).core
            ((Move.section NW).sample KW (reindex BW w hw).point)),
          ((HW.subsequence w hw).move (Move.section NW) ok points).endpoint = V := by
  obtain ⟨new,_,_,_⟩ := (calculus.1 HW.endpoint).2.1 (Move.section NW)
  obtain ⟨sel,hsel,regime⟩ := Move.section_samples BW new
  let E := HU.endpoint
  let H' := HW.subsequence sel hsel
  let D := H'.endpoint
  let r : Retention E D := p.selectRight hsel
  let sub' := sub ∘ sel
  have chron : p.Chronological sub := ⟨same,passive,Or.inr (embedded.at_anchors same)⟩
  have now : r.Chronological sub' := p.selectRight_chronological hsel chron
  have exactHit (a : ℕ) : r.project (D.anchors.point a) = E.anchors.point (sub' a) := hit (sel a)
  have keep' : r.KeepsAddedAt J (t ∘ sel) := fun a => keep (sel a)
  let points' := regime
  let E' := (HU.move (Move.section NU) old points).endpoint
  let V := (H'.move (Move.section NW) new points').endpoint
  have emb : Fin (NU+1) ↪ Fin (NW+1) := r.ordinary
  have le : NU+1 ≤ NW+1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding emb
  have dim : NU ≤ NW := by omega
  have shift : ∀ i : Fin (NU+1), (r.ordinary i).val = (NW+1-(NU+1))+i.val := now.2.1.1
  let sigma : Fin NU ↪ Fin NW := ⟨fun i => ⟨(r.ordinary i.castSucc).val,by rw [shift]; simp only [Fin.val_castSucc]; omega⟩,
    fun i j eq => Fin.castSucc_injective _ (r.ordinary.injective (Fin.ext (congrArg (fun a : Fin NW => a.val) eq)))⟩
  have firstOrd : ∀ i, (sigma i).val = (NW-NU)+i.val := by
    intro i
    change (r.ordinary i.castSucc).val = _
    rw [shift]
    simp only [Fin.val_castSucc]
    omega
  have ord := passiveSigma_of_first sigma r.ordinary dim firstOrd shift
  have lastIndex : r.ordinary (Fin.last NU) = Fin.last NW := by
    rw [show Fin.last NU = Fin.natAdd NU (0 : Fin 1) from rfl,show r.ordinary (Fin.natAdd NU (0 : Fin 1)) = passiveSigma sigma 1 (Fin.natAdd NU (0 : Fin 1)) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_right]
    rfl
  have castIndex (j : Fin NU) : r.ordinary j.castSucc = (sigma j).castSucc := by
    rw [show j.castSucc = Fin.castAdd 1 j from rfl,show r.ordinary (Fin.castAdd 1 j) = passiveSigma sigma 1 (Fin.castAdd 1 j) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_left]
    rfl
  let out := r.moved (Move.section NU) (Move.section NW) old new points points' sigma (fun _ => rfl)
  have pass : out.Passive := ⟨firstOrd,fun _ _ => rfl⟩
  have insertion : r.sameInsertion out := ⟨HEq.rfl,HEq.rfl,pass,by change NW-NU=NW+1-(NU+1); omega⟩
  have action : r.step (.restrict NU) (.restrict NW) := by
    right; right; right; left
    refine ⟨NU,NW,rfl,rfl,rfl,rfl,?_⟩
    change (r.ordinary (Fin.last NU)).val = NW
    rw [lastIndex]
    rfl
  have map := r.moved_map (Move.section NU) (Move.section NW) old new points points' sigma (fun _ => rfl)
    now.2.1 pass action
  have ordMap : ∀ x : Space NW, coordinateSelector (𝕜 := ℝ) r.ordinary ((Move.section NW).ordinary x) =
      (Move.section NU).ordinary (coordinateSelector (𝕜 := ℝ) sigma x) := by
    intro x
    funext j
    induction j using Fin.lastCases with
    | last => simp only [Move.ordinary,coordinateSelector_apply,lastIndex,Fin.snoc_last]
    | cast j => simp only [Move.ordinary,coordinateSelector_apply,castIndex,Fin.snoc_castSucc]
  have continuous : Tendsto (Move.section NW).ordinary (𝓝 (0 : Space NW)) (𝓝 (0 : Space (NW+1))) :=
    (Move.section NW).ordinary_tendsto
  have hits (a : ℕ) : out.project (V.anchors.point a) = E'.anchors.point (sub' a) := by
    change out.project (points'.choose.point a) = points.choose.point (sub' a)
    rw [points'.choose_spec,points.choose_spec]
    change out.project (Move.remove NW KW ((reindex BW sel hsel).point a)) = Move.remove NU KU (BU.point (sub' a))
    rw [out.project_select]
    have read := exactHit a
    change r.project ((reindex BW sel hsel).point a) = BU.point (sub' a) at read
    rw [r.project_select,ord] at read
    rw [← read]
    change select sigma r.free (eraseGraphState (q := 1) ((reindex BW sel hsel).point a)) =
      eraseGraphState (q := 1) (select (passiveSigma sigma 1) r.free ((reindex BW sel hsel).point a))
    exact select_eraseGraphState sigma r.free ((reindex BW sel hsel).point a)
  have stage : out.SameStage sub' := r.sameStage_moved now.1 (Eventually.of_forall hits) continuous map ordMap
  have comparison := MatchesAlongFree.moved r (Move.section NU) (Move.section NW) old new points points'
    sigma (fun _ => rfl) before map
  have background := r.moved_backgroundSeries (Move.section NU) (Move.section NW) old new points points'
    sigma (fun _ => rfl) bg continuous ordMap
  have path := EmbeddedFreeSteps.moved (p := r) (M := Move.section NU) (N := Move.section NW)
    (old := old) (new := new) (oldSamples := points) (newSamples := points')
    (ordinary := sigma) (base := fun _ => rfl) (embedded.selectRight hsel) now.1 passive insertion action
  have first := (H'.move_earlier (Move.section NW) new points').first_eq.symm.trans
    (HW.endpoint.first_selectAnchors sel hsel)
  have record : r.StepRecord out (.restrict NU) (.restrict NW) :=
    StepRecord.of_slots action (ActualStep.move H'.endpoint (Move.section NW) new points')
      ⟨HEq.rfl,HEq.rfl,now.2.1,by change NW+1-(NU+1) = NW-NU; omega⟩ pass rfl (fun _ => rfl)
      (Retention.moved_adjacentMaps r (Move.section NU) (Move.section NW) old new points points' sigma
        (fun _ => rfl) now.2.1 pass action)
  have trace : p.Trace out [.restrict NU] [.select,.restrict NW] :=
    .selected (ActualStep.select HW.endpoint sel hsel) passive ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ now.2.1
      (fun _ => rfl) (p.selectRight_adjacentMaps hsel)
      (.single (ActualStep.move HU.endpoint (Move.section NU) old points) now.2.1 record)
  refine V.reached _ ⟨first,out,sel,hsel,⟨HEq.rfl,HEq.rfl,passive,insertion.2.2.2.symm⟩,⟨_,trace⟩,
     pass,stage,comparison,background,path,hits,?_,?_,?_,?_,?_,fun _ => rfl,⟨new,points',rfl⟩⟩
  · intro a
    refine ⟨(keep' a).1,?_,?_⟩
    · intro i l eq fresh
      have oldFresh : i.castSucc ∉ range r.ordinary := by
        rintro ⟨j,hj⟩
        induction j using Fin.lastCases with
        | last =>
          rw [lastIndex] at hj
          have v := congrArg Fin.val hj
          change NW = i.val at v
          have hi : i.val < NW := i.isLt
          omega
        | cast j =>
          rw [castIndex] at hj
          apply fresh
          exact ⟨j,Fin.castSucc_injective _ hj⟩
      change points'.choose.point a (Fin.castAdd KW i) = _
      rw [points'.choose_spec,Move.sample,Move.remove,Fin.append_left]
      exact (keep' a).2.1 i.castSucc l eq oldFresh
    · intro i l eq fresh
      change points'.choose.point a (Fin.natAdd NW i) = _
      rw [points'.choose_spec,Move.sample,Move.remove,Fin.append_right]
      exact (keep' a).2.2 i l eq fresh
  · change H'.chain.cutsAdmit (fun x : Space KW => x ∘ r.free ∈ E'.field.core.freeDomain)
    have domain : E'.field.core.freeDomain = HU.endpoint.field.core.freeDomain := ((Move.section NU).calculate YU).get old |>.property.2 0 |>.1
    rwa [domain]

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · obtain ⟨rc,rr,rpairs,rnm⟩ := closed.selectRight hsel now.1 passive before
      exact ⟨closed.1.advance (HU.move_earlier (Move.section NU) old points)
          ((HW.subsequence_earlier sel hsel).trans (H'.move_earlier (Move.section NW) new points'))
          ⟨HEq.rfl,HEq.rfl,passive,insertion.2.2.2.symm⟩ stage pass comparison
          (Retention.FrontRoomAt.afterMove (E := HU.endpoint) (M := Move.section NU) (old := old)
            (oldSamples := points) out),
        Retention.ClosedPairs.moved (p := r) (M := Move.section NU) (N := Move.section NW) (old := old)
          (new := new) (oldSamples := points) (newSamples := points') (ordinary := sigma)
          (base := fun _ => rfl) rpairs rc rr rnm now.1 passive insertion action (fun _ => trivial)⟩
    · obtain ⟨rc,rr,rpairs,rnm⟩ := closed.selectRight hsel now.1 passive before
      exact ⟨closed.1.advance (HU.move_earlier (Move.section NU) old points)
          ((HW.subsequence_earlier sel hsel).trans (H'.move_earlier (Move.section NW) new points'))
          ⟨HEq.rfl,HEq.rfl,passive,insertion.2.2.2.symm⟩ stage pass comparison
          (Retention.FrontRoomAt.afterMove (E := HU.endpoint) (M := Move.section NU) (old := old)
            (oldSamples := points) out),
        Retention.ClosedPairsFront.moved (p := r) (M := Move.section NU) (N := Move.section NW) (old := old)
          (new := new) (oldSamples := points) (newSamples := points') (ordinary := sigma)
          (base := fun _ => rfl) rpairs rc rr rnm now.1 passive insertion action (fun _ => trivial)⟩
  · let a := HW.subsequence_earlier sel hsel
    let b := H'.move_earlier (Move.section NW) new points'
    refine ⟨a.trans b,?_⟩
    rw [Endpoint.indexAt_trans a b,HW.subsequence_indexAt sel hsel a,
      H'.move_indexAt (Move.section NW) new points' b,Function.comp_id]
  · exact ⟨rfl,rfl,rfl,H'.move_earlier (Move.section NW) new points',
      H'.move_instructions (Move.section NW) new points'⟩

#print axioms Retention.replay_named_section

end Hilbert16.CleanRoom
