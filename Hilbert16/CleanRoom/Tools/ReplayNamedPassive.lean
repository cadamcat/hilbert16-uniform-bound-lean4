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
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedOrdinaryMove
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeMoves
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestMovedBackgrounds
import Hilbert16.CleanRoom.Tools.RetestReplayPassive
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # Replaying a passive coordinate with retained scalar names

Source: `05-elimination.tex:233–239,254–269,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D} {sub track : ℕ → ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The selected next passive values use the same clock as the
retained inputs. The new calculation keeps the added reference
values in their original positions. -/
theorem replay_named_passive [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    {q : ℕ} (r : Space q) (z : ℕ → Space q) (hz : Tendsto z atTop (𝓝 r))
    (old : ((Move.passive E.b r z hz).calculate E.slots).isSome)
    (points : RegimeAt ((Move.passive E.b r z hz).slots E.slots old 0).core
      ((Move.passive E.b r z hz).sample E.k E.anchors.point))
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    let E' := E.afterMove (Move.passive E.b r z hz) old points
    Reached source fun V => V.first = D.first ∧
      ∃ out : Retention E' V,
        out.sameInsertion p ∧ (∃ j, p.StepRecord out (Move.passive E.b r z hz).instruction j) ∧ out.Passive ∧ out.SameStage sub ∧ out.MatchesAlongFree ∧
        out.BackgroundSeries ∧ out.EmbeddedFreeSteps sub ∧
        (∀ a, out.project (V.anchors.point a) = E'.anchors.point (sub a)) ∧
        out.KeepsAddedAt J track ∧ V.history.chain.cutsAdmit
          (fun x : Space V.k => x ∘ out.free ∈ E'.field.core.freeDomain) ∧
        p.ClosesTo out sub sub ∧
        ∃ g : D.Earlier V, D.indexAt V g = id := by
  intro E'
  let M := Move.passive E.b r z hz
  let z' := z ∘ sub
  have hz' := hz.comp same.1.tendsto_atTop
  let N := Move.passive D.b r z' hz'
  obtain ⟨new,_,_,_⟩ := (calculus.1 D).2.1 N
  let points' := Move.passive_samples_all D r z' hz' new
  let D' := D.afterMove N new points'
  let sigma : Fin (E.n+q) ↪ Fin (D.n+q) := ⟨passiveSigma p.ordinary q,passiveSigma_injective p.ordinary.injective q⟩
  have base : ∀ i, (Fin.append D.b r) (sigma i) = (Fin.append E.b r) i := by
    intro i
    induction i using Fin.addCases with
    | left j => simpa only [sigma,Function.Embedding.coeFn_mk,passiveSigma,Fin.addCases_left,Fin.append_left] using p.base j
    | right j =>
      simp only [sigma,Function.Embedding.coeFn_mk,passiveSigma,Fin.addCases_right,Fin.append_right]
  let out := p.moved M N old new points points' sigma base
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have diff : D.n+q-(E.n+q) = D.n-E.n := by omega
  have shift : ∀ i, (p.ordinary i).val = (D.n-E.n)+i.val := passive.1
  have pass : out.Passive := by
    constructor
    · intro i
      change (sigma i).val = (D.n+q-(E.n+q)) + i.val
      induction i using Fin.addCases with
      | left j => simp only [sigma,Function.Embedding.coeFn_mk,passiveSigma,Fin.addCases_left,Fin.val_castAdd]; rw [shift,diff]
      | right j => simp only [sigma,Function.Embedding.coeFn_mk,passiveSigma,Fin.addCases_right,Fin.val_natAdd]; rw [diff]; change D.n + j.val = D.n - E.n + (E.n + j.val); omega
    · intro j fresh
      induction j using Fin.addCases with
      | left l =>
        have added : l ∉ range p.ordinary := by
          rintro ⟨i,rfl⟩
          exact fresh ⟨Fin.castAdd q i,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma]⟩
        change (Fin.append D.b r) (Fin.castAdd q l) = 0
        rw [Fin.append_left]
        exact passive.2 l added
      | right l => exact (fresh ⟨Fin.natAdd E.n l,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma]⟩).elim
  have kept : p.sameInsertion out := ⟨HEq.rfl,HEq.rfl,pass,by change D.n+q-(E.n+q)=D.n-E.n; omega⟩
  have step : p.step M.instruction N.instruction := Or.inr (Or.inr (Or.inl ⟨q,r,rfl,rfl⟩))
  have map : ∀ x, p.project (N.input D.k x) = M.input E.k (out.project x) :=
    p.moved_map M N old new points points' sigma base passive pass step
  have ordMap : ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) =
      M.ordinary (coordinateSelector (𝕜 := ℝ) sigma x) := by
    intro x
    funext i
    simp [M,N,Move.ordinary,sigma,passiveSigma,passiveOrdinaryProjection,coordinateSelector_apply]
  have point' (a : ℕ) : D'.anchors.point a = passiveInputInsert D.n q D.k (D.anchors.point a) (z' a) :=
    congrFun points'.choose_spec a
  have point (a : ℕ) : E'.anchors.point a = passiveInputInsert E.n q E.k (E.anchors.point a) (z a) :=
    congrFun points.choose_spec a
  have hits (a : ℕ) : out.project (D'.anchors.point a) = E'.anchors.point (sub a) := by
    rw [point',point,out.project_select]
    change select (passiveSigma p.ordinary q) p.free _ = _
    rw [select_passiveInsert,← p.project_select,hit a]
    rfl
  have continuous : Tendsto N.ordinary (𝓝 (Fin.append D.b r)) (𝓝 D.b) := by
    change Tendsto (passiveOrdinaryProjection D.n q) _ _
    have cont := (passiveOrdinaryProjection (𝕜 := ℝ) D.n q).continuous.continuousAt (x := Fin.append D.b r)
    have tend := cont.tendsto
    rw [passiveOrdinaryProjection_point D.b r] at tend
    exact tend
  have now : out.SameStage sub := p.sameStage_moved same (Eventually.of_forall hits) continuous map ordMap
  have comparison := MatchesAlongFree.moved p M N old new points points' sigma base before map
  have background := p.moved_backgroundSeries M N old new points points' sigma base bg continuous ordMap
  have path := EmbeddedFreeSteps.moved (p := p) (M := M) (N := N) (old := old) (new := new)
    (oldSamples := points) (newSamples := points') (ordinary := sigma) (base := base)
    embedded same passive kept step
  refine D'.reached _ ⟨D.first_afterMove N new points',out,
    ⟨HEq.rfl,HEq.rfl,passive,kept.2.2.2.symm⟩,
    ⟨N.instruction,StepRecord.of_slots step (ActualStep.move D N new points')
      ⟨HEq.rfl,HEq.rfl,passive,kept.2.2.2.symm⟩ pass rfl (fun _ => rfl) (by
        intro o n
        have inE : E.inputAt E' o = M.input E.k := E.history.move_inputAt M old points o
        have inD : D.inputAt D' n = N.input D.k := D.history.move_inputAt N new points' n
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => map x)⟩,pass,now,comparison,background,path,hits,?_,?_,?_,?_⟩
  · intro a
    refine ⟨(keep a).1,?_,?_⟩
    · intro i l eq fresh
      change i ∉ range sigma at fresh
      induction i using Fin.addCases with
      | right j => exact (fresh ⟨Fin.natAdd E.n j,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma]⟩).elim
      | left j =>
        have oldFresh : j ∉ range p.ordinary := by
          rintro ⟨i,rfl⟩
          exact fresh ⟨Fin.castAdd q i,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma]⟩
        change D'.anchors.point a (Fin.castAdd D.k (Fin.castAdd q j)) = _
        rw [point']
        exact (show passiveInputInsert D.n q D.k (D.anchors.point a) (z' a)
          (Fin.castAdd D.k (Fin.castAdd q j)) = D.anchors.point a (Fin.castAdd D.k j) by unfold passiveInputInsert; rw [Fin.append_left,Fin.append_left]).trans
          ((keep a).2.1 j l eq oldFresh)
    · intro i l eq fresh
      change D'.anchors.point a (Fin.natAdd (D.n+q) i) = _
      rw [point']
      exact (show passiveInputInsert D.n q D.k (D.anchors.point a) (z' a)
        (Fin.natAdd (D.n+q) i) = D.anchors.point a (Fin.natAdd D.n i) by unfold passiveInputInsert; exact Fin.append_right _ _ _).trans
        ((keep a).2.2 i l eq fresh)
  · change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E'.field.core.freeDomain)
    have domain : E'.field.core.freeDomain = E.field.core.freeDomain := ((M.calculate E.slots).get old).property.2 0 |>.1
    rwa [domain]

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · exact closed.advance (E.history.move_earlier M old points) (D.history.move_earlier N new points')
        ⟨HEq.rfl,HEq.rfl,passive,kept.2.2.2.symm⟩ now pass comparison
        (fun _ => FrontRoomAt.afterMove (E := E) (M := M) (old := old) (oldSamples := points) out)
        (fun pairs c r nm => ClosedPairs.moved (p := p) (M := M) (N := N) (old := old) (new := new)
          (oldSamples := points) (newSamples := points') (ordinary := sigma) (base := base)
          pairs c r nm same passive kept step (fun h => Bool.noConfusion h))
    · exact closed.advance (E.history.move_earlier M old points) (D.history.move_earlier N new points')
        ⟨HEq.rfl,HEq.rfl,passive,kept.2.2.2.symm⟩ now pass comparison
        (fun _ => FrontRoomAt.afterMove (E := E) (M := M) (old := old) (oldSamples := points) out)
        (fun pairs c r nm => ClosedPairsFront.moved (p := p) (M := M) (N := N) (old := old) (new := new)
          (oldSamples := points) (newSamples := points') (ordinary := sigma) (base := base)
          pairs c r nm same passive kept step (fun h => Bool.noConfusion h))
  · let g := D.history.move_earlier N new points'
    exact ⟨g,D.history.move_indexAt N new points' g⟩

#print axioms replay_named_passive

end Hilbert16.CleanRoom.Retention
