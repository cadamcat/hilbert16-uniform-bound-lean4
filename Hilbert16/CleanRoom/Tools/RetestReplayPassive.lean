import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The passive ordinary extension on a matched sequence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

/-- Appending a convergent ordinary coordinate preserves the actual
regime on its entire clock, because the projection reads the old points. -/
theorem Move.passive_samples_all (E : Endpoint source) {q : ℕ} (r : Space q)
    (u : ℕ → Space q) (hu : Tendsto u atTop (𝓝 r))
    (ok : ((Move.passive E.b r u hu).calculate E.slots).isSome) :
    RegimeAt ((Move.passive E.b r u hu).slots E.slots ok 0).core
      ((Move.passive E.b r u hu).sample E.k E.anchors.point) := by
  refine Move.regime_at_hits _ E.slots ok E.anchors _ (fun a => passiveInputProjection_insert _ _ _ _ _) ?_
  apply tendsto_pi_nhds.mpr
  intro i
  induction i using Fin.addCases with
  | left j => simpa only [Move.sample,passiveInputInsert,Fin.append_left] using tendsto_pi_nhds.mp E.anchors.ordinary_converges j
  | right j => simpa only [Move.sample,passiveInputInsert,Fin.append_left,Fin.append_right] using tendsto_pi_nhds.mp hu j

set_option backward.isDefEq.respectTransparency false in
/-- The extra ordinary variables remain in the first block; appended
passive values are read at the corresponding old index. -/
theorem replayAlong_passive (calculus : Packages.FormulaPacketClosure source)
    (replay : ReplayAlongHistory E) {q : ℕ} (r : Space q) (z : ℕ → Space q)
    (hz : Tendsto z atTop (𝓝 r)) (old : ((Move.passive E.b r z hz).calculate E.slots).isSome)
    (points : RegimeAt ((Move.passive E.b r z hz).slots E.slots old 0).core
      ((Move.passive E.b r z hz).sample E.k E.anchors.point)) :
    ReplayAlongHistory (E.afterMove (Move.passive E.b r z hz) old points) := by
  intro J g s u v prim hu hv tick corrected
  let M := Move.passive E.b r z hz
  let E' := E.afterMove M old points
  have h : E.Earlier E' := E.history.move_earlier M old points
  have clock : E.indexAt E' h = id := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag,M₀,K,N₀,d,G,c,Y,B,H,first,p,w,hw,ins,chron,hit,keep,cuts,corr⟩ :=
    replay.prefix h g s u v prim hu hv tick corrected
  rw [clock,Function.id_comp] at chron
  simp only [clock,id_eq] at hit
  let D := H.endpoint
  let sub := v ∘ w
  let z' := z ∘ sub
  have hz' := hz.comp (hv.comp hw).tendsto_atTop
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
      exact Fin.append_right D.b r j
  let out := p.moved M N old new points points' sigma base
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have diff : D.n+q-(E.n+q) = D.n-E.n := by omega
  have shift : ∀ i, (p.ordinary i).val = (D.n-E.n)+i.val := chron.2.1.1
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
          exact fresh ⟨Fin.castAdd q i,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma,D]⟩
        change (Fin.append D.b r) (Fin.castAdd q l) = 0
        rw [Fin.append_left]
        exact chron.2.1.2 l added
      | right l => exact (fresh ⟨Fin.natAdd E.n l,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma,D]⟩).elim
  have kept : p.sameInsertion out := ⟨HEq.rfl,HEq.rfl,pass,by change D.n+q-(E.n+q)=D.n-E.n; omega⟩
  have step : p.step M.instruction N.instruction := Or.inr (Or.inr (Or.inl ⟨q,r,rfl,rfl⟩))
  have map : ∀ x, p.project (N.input D.k x) = M.input E.k (out.project x) :=
    p.moved_map M N old new points points' sigma base chron.2.1 pass step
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
  have now : out.SameStage sub := p.sameStage_moved chron.1 (Eventually.of_forall hits) continuous map ordMap
  have exactOld : ∀ a, N.input D.k (D'.anchors.point a) = D.anchors.point a := by
    intro a
    rw [point']
    exact passiveInputProjection_insert _ _ _ _ _
  have whole : out.chronological sub := p.chronological_moved chron now kept step exactOld map
  refine D'.reached _ ⟨(D.first_afterMove N new points').trans first,out,w,hw,
    ⟨ins.1,ins.2.1,ins.2.2.1,ins.2.2.2.trans kept.2.2.2.symm⟩,whole,hits,?_,?_,
    corr.snoc_other (H.move_earlier N new points') (H.move_instructions N new points')
      (fun h => by cases h) (by show D.n + q - (E.n + q) = D.n - E.n; omega) rfl⟩
  · intro a
    refine ⟨(keep a).1,?_,?_⟩
    · intro i l eq fresh
      change i ∉ range sigma at fresh
      induction i using Fin.addCases with
      | right j => exact (fresh ⟨Fin.natAdd E.n j,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma,D]⟩).elim
      | left j =>
        have oldFresh : j ∉ range p.ordinary := by
          rintro ⟨i,rfl⟩
          exact fresh ⟨Fin.castAdd q i,by change passiveSigma p.ordinary q _ = _; simp [passiveSigma,D]⟩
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
  · change H.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E'.field.core.freeDomain)
    have domain : E'.field.core.freeDomain = E.field.core.freeDomain := ((M.calculate E.slots).get old).property.2 0 |>.1
    rwa [domain]

#print axioms Move.passive_samples_all
#print axioms replayAlong_passive

end Hilbert16.CleanRoom
