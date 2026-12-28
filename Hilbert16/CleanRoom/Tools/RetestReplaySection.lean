import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveRegime
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RetestReselectedRoom
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
/-! # The matched zero section after a cofinal choice of references -/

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

set_option backward.isDefEq.respectTransparency false in
/-- The selected zero section preserves the retested ordinary block
and has the same matching on every retained free input. -/
theorem Retention.replay_section (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : Retention HU.endpoint HW.endpoint)
    (old : ((Move.section NU).calculate YU).isSome)
    (points : RegimeAt ((Move.section NU).slots YU old 0).core ((Move.section NU).sample KU BU.point))
    {sub : ℕ → ℕ} (chron : p.chronological sub)
    (primitive : ∃ (g : Retention HU.endpoint.first HW.endpoint.first) (u : ℕ → ℕ),
      g.Primitive u ∧ p.sameInsertion g)
    (hit : ∀ a, p.project (HW.endpoint.anchors.point a) = HU.endpoint.anchors.point (sub a))
    {J : Endpoint source} {t : ℕ → ℕ} (keep : p.KeepsAddedAt J t)
    (cuts : HW.chain.cutsAdmit (fun x : Space KW => x ∘ p.free ∈ HU.endpoint.field.core.freeDomain))
    (corr : p.CorrectionsKeepAdded) :
    Reached source fun V => V.first = HW.endpoint.first ∧
      ∃ (out : Retention (HU.move (Move.section NU) old points).endpoint V) (w : ℕ → ℕ),
        StrictMono w ∧ out.sameInsertion p ∧ out.chronological (sub ∘ w) ∧
        (∀ a, out.project (V.anchors.point a) = (HU.move (Move.section NU) old points).endpoint.anchors.point (sub (w a))) ∧
        out.KeepsAddedAt J (t ∘ w) ∧
        V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ out.free ∈ (HU.move (Move.section NU) old points).endpoint.field.core.freeDomain) ∧
        out.CorrectionsKeepAdded := by
  obtain ⟨new,_,_,_⟩ := (calculus.1 HW.endpoint).2.1 (Move.section NW)
  obtain ⟨sel,hsel,regime⟩ := Move.section_samples BW new
  obtain ⟨D',w,r,hw,copy,now,first,ins,ordinary,cuts',corrSel⟩ := p.reselect_with_cuts chron primitive cuts sel hsel
  obtain ⟨B',H',rfl,free,read,clock⟩ := copy
  let E := HU.endpoint
  let D := H'.endpoint
  let sub' := sub ∘ sel ∘ w
  have freeEq : r.free = p.free := eq_of_heq ins.2.1
  have ordEq : r.ordinary = p.ordinary := eq_of_heq ordinary
  have project : r.project (𝕜 := ℝ) = p.project := by
    funext x j
    induction j using Fin.addCases with
    | left j =>
      simp only [Retention.project,Fin.append_left,ordEq]
      rfl
    | right j =>
      simp only [Retention.project,Fin.append_right,freeEq]
      rfl
  have exactHit (a : ℕ) : r.project (D.anchors.point a) = E.anchors.point (sub' a) := by
    rw [project]
    change p.project (B'.point a) = _
    rw [read]
    exact hit (sel (w a))
  have keep' : r.KeepsAddedAt J (t ∘ sel ∘ w) := by
    intro a
    refine ⟨?_,?_,?_⟩
    · change D.index a = J.index (t (sel (w a)))
      rw [clock]
      exact (keep (sel (w a))).1
    · intro i j eq fresh
      rw [ordEq] at fresh
      change B'.point a (Fin.castAdd KW i) = _
      rw [read]
      exact (keep (sel (w a))).2.1 i j eq fresh
    · intro i j eq fresh
      rw [freeEq] at fresh
      change B'.point a (Fin.natAdd (NW+1) i) = _
      rw [read]
      exact (keep (sel (w a))).2.2 i j eq fresh
  have points' : RegimeAt ((Move.section NW).slots YW new 0).core ((Move.section NW).sample KW B'.point) := by
    refine ⟨reindex regime.choose w hw,?_⟩
    funext a
    change regime.choose.point (w a) = (Move.section NW).sample KW B'.point a
    rw [regime.choose_spec,read]
    rfl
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
    change out.project (Move.remove NW KW (B'.point a)) = Move.remove NU KU (BU.point (sub' a))
    rw [out.project_select]
    have read := exactHit a
    change r.project (B'.point a) = BU.point (sub' a) at read
    rw [r.project_select,ord] at read
    rw [← read]
    change select sigma r.free (eraseGraphState (q := 1) (B'.point a)) =
      eraseGraphState (q := 1) (select (passiveSigma sigma 1) r.free (B'.point a))
    exact select_eraseGraphState sigma r.free (B'.point a)
  have stage : out.SameStage sub' := r.sameStage_moved now.1 (Eventually.of_forall hits) continuous map ordMap
  obtain ⟨g,u₀,prim,kept⟩ := primitive
  have root : ∃ g' : Retention E'.first V.first, g'.Primitive u₀ ∧ out.sameInsertion g' := by
    have oldFirst := (HU.move_earlier (Move.section NU) old points).first_eq
    have newFirst := (H'.move_earlier (Move.section NW) new points').first_eq
    rw [← oldFirst,← newFirst,first]
    exact ⟨g,prim,⟨kept.1.trans (ins.1.symm.trans insertion.1.symm),kept.2.1.trans (ins.2.1.symm.trans insertion.2.1.symm),
      kept.2.2.1,kept.2.2.2.trans (ins.2.2.2.symm.trans insertion.2.2.2.symm)⟩⟩
  obtain ⟨g',prim',kept'⟩ := root
  obtain ⟨skip,bound,selected,receipts⟩ := now.stageReceipts
  have receipt : out.StageReceipts skip := by
    let past := fun x : Position source (E.n+E.k) =>
      (⟨x.before,x.instruction,x.input ∘ Move.insert NU KU,x.index ∘ id⟩ : Position source (NU+KU))
    change List.Forall₂ _ (E.path.map past ++ [⟨E,.restrict NU,Move.insert NU KU,id⟩])
      ((Position.append D D.path (.restrict NW) (Move.insert NW KW) id).drop skip)
    have dropped := Position.drop_leading_selection_append (E := D)
      (instruction := .restrict NW) (f := Move.insert NW KW) (clock := id) bound selected
    rw [dropped]
    apply List.rel_append
    · apply List.forall₂_map_left_iff.mpr
      apply List.forall₂_map_right_iff.mpr
      apply receipts.imp
      rintro old new ⟨p,s,stage,keep,step⟩
      exact ⟨p,s,stage,⟨keep.1.trans insertion.1.symm,keep.2.1.trans insertion.2.1.symm,keep.2.2.1,
        keep.2.2.2.trans insertion.2.2.2.symm⟩,step⟩
    · apply List.Forall₂.cons _ (List.Forall₂.nil)
      exact ⟨r,sub',now.1,⟨insertion.1.symm,insertion.2.1.symm,now.2.1,insertion.2.2.2.symm⟩,action⟩
  have whole := receipt.chronological_of_primitive stage pass bound
    (fun h => Position.append_preserves_leading_selection (selected h)) prim' kept'
  refine V.reached _ ⟨(H'.move_earlier (Move.section NW) new points').first_eq.symm.trans first,
    out,sel ∘ w,hsel.comp hw,⟨ins.1.symm.trans insertion.1.symm,ins.2.1.symm.trans insertion.2.1.symm,chron.2.1,
      ins.2.2.2.symm.trans insertion.2.2.2.symm⟩,whole,hits,?_,?_,
    (corrSel corr).snoc_other (H'.move_earlier (Move.section NW) new points')
      (H'.move_instructions (Move.section NW) new points') (fun h => by cases h)
      (by show NW - NU = NW + 1 - (NU + 1); omega) rfl⟩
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

#print axioms Retention.replay_section

end Hilbert16.CleanRoom
