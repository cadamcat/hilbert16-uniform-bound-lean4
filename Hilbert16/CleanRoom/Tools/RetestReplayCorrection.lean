import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.RetestCorrectionChronology
import Hilbert16.CleanRoom.Tools.RetestCorrectionFreeRoom
import Hilbert16.CleanRoom.Tools.RetestReselectedRoom
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
/-! # Replaying actual corrected references on the matched clock -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The selected correction is made only on the retained inputs.  Any
further cofinal selection is absorbed into the primitive recipe. -/
theorem Retention.replay_corrected_selected (p : Retention E D) {sub t u₀ : ℕ → ℕ}
    (chron : p.chronological sub) (ht : StrictMono t)
    (primitive : ∃ (g : Retention E.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
    (offset : ℕ → Space (E.n+E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (regime : RegimeAt D.field.core (fun a => D.anchors.point (t a) + p.liftCorrection (offset (sub (t a)))))
    (keep : p.KeepsAddedAt J u₀) (corr : p.CorrectionsKeepAdded) :
    Reached source fun V => V.first = D.first ∧
      ∃ (q : Retention (E.adjustCoordinates offset small fixed ok) V) (w : ℕ → ℕ), StrictMono w ∧
        q.sameInsertion p ∧ q.chronological (sub ∘ t ∘ w) ∧
        (∀ a, q.project (V.anchors.point a) = (E.adjustCoordinates offset small fixed ok).anchors.point (sub (t (w a)))) ∧
        q.KeepsAddedAt J (u₀ ∘ t ∘ w) ∧
        V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ q.free ∈ E.field.core.freeDomain) ∧
        q.CorrectionsKeepAdded := by
  obtain ⟨D',w,q,hw,sel,now,first,ins,ord,cuts',corrSel⟩ := p.reselect_with_cuts chron primitive cuts t ht
  obtain ⟨B',H',rfl,free,point,index⟩ := sel
  have qe : q.free = p.free := eq_of_heq ins.2.1
  have oe : q.ordinary = p.ordinary := eq_of_heq ord
  have project : q.project (𝕜 := ℝ) = p.project := by
    funext x i
    induction i using Fin.addCases with
    | left j =>
      simp only [Retention.project,Fin.append_left,oe]
      rfl
    | right j =>
      simp only [Retention.project,Fin.append_right,qe]
      rfl
  let U := H'.endpoint
  let shift (a : ℕ) : Space (U.n+U.k) := p.liftCorrection (offset (sub (t (w a))))
  have shiftSmall : Tendsto shift atTop (𝓝 0) := p.liftCorrection_tendsto
    (small.comp (chron.1.1.comp (ht.comp hw)).tendsto_atTop)
  have shiftFixed : ∀ a i, shift a (Fin.natAdd U.n (U.oldFree i)) = 0 := by
    intro a i
    rw [show U.oldFree = D.oldFree from free]
    exact p.liftCorrection_fixedOriginal _ (fixed _) i
  have reg : RegimeAt U.field.core (fun a => U.anchors.point a + shift a) := by
    refine ⟨reindex regime.choose w hw,?_⟩
    funext a j
    have read := congrFun (congrFun regime.choose_spec (w a)) j
    have anchor := congrFun (congrFun point a) j
    change regime.choose.point (w a) j = D.anchors.point (t (w a)) j +
      p.liftCorrection (offset (sub (t (w a)))) j at read
    change B'.point a j = D.anchors.point (t (w a)) j at anchor
    change regime.choose.point (w a) j = B'.point a j + p.liftCorrection (offset (sub (t (w a)))) j
    rw [anchor]
    exact read
  have prim' : ∃ (g : Retention E.first U.first) (u : ℕ → ℕ), g.Primitive u ∧ q.sameInsertion g := by
    rw [first]
    obtain ⟨g,u,prim,kept⟩ := primitive
    exact ⟨g,u,prim,⟨kept.1.trans ins.1.symm,kept.2.1.trans ins.2.1.symm,kept.2.2.1,
      kept.2.2.2.trans ins.2.2.2.symm⟩⟩
  obtain ⟨g,u,prim,kept⟩ := prim'
  have hits (a : ℕ) : q.project (reg.choose.point a) = ok.choose.point (sub (t (w a))) := by
    rw [reg.choose_spec,ok.choose_spec,project,p.project_add]
    change p.project (B'.point a) + p.project (shift a) = _
    rw [point]
    simp only [Function.comp_apply,hit,p.project_liftCorrection,shift]
  let V := U.adjustCoordinates shift shiftSmall shiftFixed reg
  let out := q.adjustCoordinates small shiftSmall fixed shiftFixed ok reg
  have whole := Retention.chronological.adjusted_of_primitive (p := q) small shiftSmall fixed shiftFixed ok reg now prim kept
    (Eventually.of_forall hits)
  refine V.reached _ ⟨(U.first_adjustCoordinates shift shiftSmall shiftFixed reg).trans first,out,w,hw,
    ⟨ins.1.symm,ins.2.1.symm,chron.2.1,ins.2.2.2.symm⟩,whole.1,hits,?_,cuts',?_⟩
  rotate_left
  · have hU : U.Earlier V := U.history.adjust_earlier shift shiftSmall shiftFixed reg
    have len : V.path.length = U.path.length + 1 := by
      have e := congrArg List.length (U.history.adjust_instructions shift shiftSmall shiftFixed reg)
      simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at e
      exact e
    refine (corrSel corr).snoc hU len rfl rfl fun _ a => ⟨fun l l' hl small => ?_,fun j j' hj fr => ?_⟩
    · have e : l' = l := Fin.ext hl
      rw [e]
      have added : l ∉ range p.ordinary := chron.2.1.not_range_of_lt small
      have read := p.liftCorrection_addedOrdinary (offset (sub (t (w a)))) added
      change reg.choose.point a (Fin.castAdd D.k l) = U.anchors.point a (Fin.castAdd D.k l)
      rw [reg.choose_spec]
      change U.anchors.point a (Fin.castAdd D.k l) + shift a (Fin.castAdd D.k l) = _
      rw [show shift a (Fin.castAdd D.k l) = 0 from read,add_zero]
    · have e : j' = j := Fin.ext hj
      rw [e]
      have added : j ∉ range p.free := by
        have outside := Retention.not_range_of_freshFree fr
        rwa [qe] at outside
      have read := p.liftCorrection_addedFree (offset (sub (t (w a)))) added
      change reg.choose.point a (Fin.natAdd D.n j) = U.anchors.point a (Fin.natAdd D.n j)
      rw [reg.choose_spec]
      change U.anchors.point a (Fin.natAdd D.n j) + shift a (Fin.natAdd D.n j) = _
      rw [show shift a (Fin.natAdd D.n j) = 0 from read,add_zero]
  intro a
  refine ⟨?_,?_,?_⟩
  · change U.index a = J.index (u₀ (t (w a)))
    rw [index]
    exact (keep (t (w a))).1
  · intro i j eq fresh
    change i ∉ range q.ordinary at fresh
    rw [oe] at fresh
    have read := p.liftCorrection_addedOrdinary (offset (sub (t (w a)))) fresh
    change reg.choose.point a (Fin.castAdd D.k i) = _
    rw [reg.choose_spec]
    change U.anchors.point a (Fin.castAdd D.k i) + shift a (Fin.castAdd D.k i) = _
    rw [show shift a (Fin.castAdd D.k i) = 0 from read,add_zero]
    change B'.point a (Fin.castAdd D.k i) = _
    rw [point]
    exact (keep (t (w a))).2.1 i j eq fresh
  · intro i j eq fresh
    change i ∉ range q.free at fresh
    rw [qe] at fresh
    have read := p.liftCorrection_addedFree (offset (sub (t (w a)))) fresh
    change reg.choose.point a (Fin.natAdd D.n i) = _
    rw [reg.choose_spec]
    change U.anchors.point a (Fin.natAdd D.n i) + shift a (Fin.natAdd D.n i) = _
    rw [show shift a (Fin.natAdd D.n i) = 0 from read,add_zero]
    change B'.point a (Fin.natAdd D.n i) = _
    rw [point]
    exact (keep (t (w a))).2.2 i j eq fresh

#print axioms Retention.replay_corrected_selected

end Hilbert16.CleanRoom
