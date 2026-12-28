import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorFree
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ReplayInputs
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Transport
/-! # The added inputs of the anchors between two stages

From an earlier stage of a calculation to a later one, the first ordinary
inputs which no interchange moves pass unchanged through the input map, and
the free inputs always do. Stores, moves, solves, cuts and selections keep
these inputs of the anchors at the mapped indices; a correction keeps them
where a retested start says so. After the front of a retested start every
interchange is paired with an old one and fixes the added ordinary inputs,
so between two stages after the front the anchors keep their added inputs.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:233–262,383–401,1009–1012`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- From `D` to a later chart `E`, the first `e` ordinary inputs and all
free inputs pass unchanged through the input map, and the anchors of `E`
carry the first `e` ordinary inputs and the free inputs at the positions
`fresh` of the anchors of `D` at the mapped indices. -/
def Endpoint.PassesAdded (D E : Endpoint source) (h : D.Earlier E) (e : ℕ) (fresh : Set ℕ) : Prop :=
  (∀ (x : Space (E.n+E.k)) (l : Fin D.n) (l' : Fin E.n), l'.val = l.val → l.val < e →
    D.inputAt E h x (Fin.castAdd D.k l) = x (Fin.castAdd E.k l')) ∧
  (∀ (x : Space (E.n+E.k)) (j : Fin D.k) (j' : Fin E.k), j'.val = j.val →
    D.inputAt E h x (Fin.natAdd D.n j) = x (Fin.natAdd E.n j')) ∧
  (∀ (a : ℕ) (l : Fin D.n) (l' : Fin E.n), l'.val = l.val → l.val < e →
    E.anchors.point a (Fin.castAdd E.k l') = D.anchors.point (D.indexAt E h a) (Fin.castAdd D.k l)) ∧
  ∀ (a : ℕ) (j : Fin D.k) (j' : Fin E.k), j'.val = j.val → j.val ∈ fresh →
    E.anchors.point a (Fin.natAdd E.n j') = D.anchors.point (D.indexAt E h a) (Fin.natAdd D.n j)

/-- The input map of an earlier stage keeps every free input. -/
theorem Endpoint.inputAt_free_at {D E : Endpoint source} (h : D.Earlier E) (x : Space (E.n+E.k))
    (j : Fin D.k) (j' : Fin E.k) (hj : j'.val = j.val) :
    D.inputAt E h x (Fin.natAdd D.n j) = x (Fin.natAdd E.n j') := by
  obtain ⟨hk,free⟩ := Endpoint.inputAt_free h
  have e := free x j'
  rw [show Fin.cast hk.symm j' = j from Fin.ext (by simp [hj])] at e
  exact e

namespace Endpoint.PassesAdded

variable {D E Z : Endpoint source} {e : ℕ} {fresh : Set ℕ}

/-- Passing the added inputs is read on equal charts. -/
theorem congr {D' E' : Endpoint source} {h : D.Earlier E} (p : D.PassesAdded E h e fresh)
    (e₀ : D = D') (e₁ : E = E') (h' : D'.Earlier E') : D'.PassesAdded E' h' e fresh := by
  subst e₀ e₁
  exact p

/-- A chart passes its added inputs to itself. -/
theorem refl (h : D.Earlier D) : D.PassesAdded D h e fresh := by
  have hi : D.inputAt D h = id := Endpoint.inputAt_refl h
  have hx : D.indexAt D h = id := Endpoint.indexAt_refl h
  refine ⟨fun x l l' hl _ => ?_,fun x j j' hj => ?_,fun a l l' hl _ => ?_,fun a j j' hj _ => ?_⟩
  · rw [hi]
    exact congrArg x (Fin.ext (by simp [hl]))
  · rw [hi]
    exact congrArg x (Fin.ext (by simp [hj]))
  · rw [hx]
    exact congrArg (D.anchors.point a) (Fin.ext (by simp [hl]))
  · rw [hx]
    exact congrArg (D.anchors.point a) (Fin.ext (by simp [hj]))

/-- Without added inputs the passing is that of the free inputs. -/
theorem of_none (h : D.Earlier E) (none : ∀ j : Fin D.k, j.val ∉ fresh) : D.PassesAdded E h 0 fresh :=
  ⟨fun _ _ _ _ small => absurd small (Nat.not_lt_zero _),Endpoint.inputAt_free_at h,
    fun _ _ _ _ small => absurd small (Nat.not_lt_zero _),fun _ j _ _ f => absurd f (none j)⟩

/-- Passing the added inputs composes through an intermediate chart which
has the first `e` ordinary inputs. -/
theorem trans {h : D.Earlier E} {g : E.Earlier Z} (hp : D.PassesAdded E h e fresh)
    (gp : E.PassesAdded Z g e fresh) (size : e ≤ E.n) : D.PassesAdded Z (h.trans g) e fresh := by
  obtain ⟨hk,-⟩ := Endpoint.inputAt_free h
  refine ⟨fun x l l' hl small => ?_,fun x j j' hj => ?_,fun a l l' hl small => ?_,fun a j j' hj f => ?_⟩
  · let l₁ : Fin E.n := ⟨l.val,by omega⟩
    rw [Endpoint.inputAt_trans h g,Function.comp_apply,hp.1 _ l l₁ rfl small,gp.1 x l₁ l' hl small]
  · let j₁ : Fin E.k := ⟨j.val,hk ▸ j.isLt⟩
    rw [Endpoint.inputAt_trans h g,Function.comp_apply,hp.2.1 _ j j₁ rfl,gp.2.1 x j₁ j' hj]
  · let l₁ : Fin E.n := ⟨l.val,by omega⟩
    rw [gp.2.2.1 a l₁ l' hl small,hp.2.2.1 _ l l₁ rfl small,Endpoint.indexAt_trans h g,Function.comp_apply]
  · let j₁ : Fin E.k := ⟨j.val,hk ▸ j.isLt⟩
    rw [gp.2.2.2 a j₁ j' hj f,hp.2.2.2 _ j j₁ rfl f,Endpoint.indexAt_trans h g,Function.comp_apply]

/-- The added inputs of the anchors are kept: on the ordinary inputs
outside the retained ones, and on the free inputs outside the old ones. -/
theorem added {Y W W' : Endpoint source} {h : W.Earlier W'} (g : Retention Y W)
    (pass : W.PassesAdded W' h (W.n - Y.n) g.freshFree) (passive : g.Passive) (size : W.n - Y.n ≤ W'.n) :
    (∀ a, ∀ i, i ∉ range g.ordinary → W.inputAt W' h (W'.anchors.point a) (Fin.castAdd W.k i) =
      W.anchors.point (W.indexAt W' h a) (Fin.castAdd W.k i)) ∧
    ∀ a, ∀ i, i ∉ range g.free → W.inputAt W' h (W'.anchors.point a) (Fin.natAdd W.n i) =
      W.anchors.point (W.indexAt W' h a) (Fin.natAdd W.n i) := by
  obtain ⟨hk,-⟩ := Endpoint.inputAt_free h
  refine ⟨fun a i hi => ?_,fun a i hi => ?_⟩
  · have small : i.val < W.n - Y.n := (passive.ordinary_not_range i).mp hi
    let i' : Fin W'.n := ⟨i.val,by omega⟩
    rw [pass.1 _ i i' rfl small,pass.2.2.1 a i i' rfl small]
  · have fresh : i.val ∈ g.freshFree := fun j hj => hi ⟨j,Fin.ext hj⟩
    let i' : Fin W'.k := ⟨i.val,hk ▸ i.isLt⟩
    rw [pass.2.1 _ i i' rfl,pass.2.2.2 a i i' rfl fresh]

end Endpoint.PassesAdded

/-- The sample of a move keeps a first-block coordinate which the
interchange fixes; a section removes only the last ordinary coordinate. -/
theorem Move.sample_first_all {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c) {e : ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), M.instruction = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (x : ℕ → Space (n + k)) (a : ℕ) (j : Fin n) (i : Fin l) (hij : i.val = j.val) (small : j.val < e) :
    M.sample k x a (Fin.castAdd k i) = x a (Fin.castAdd k j) := by
  cases M with
  | affine b c L => exact Move.sample_first (.affine b c L) trivial fixes x a j i hij small
  | passive b r u conv => exact Move.sample_first (.passive b r u conv) trivial fixes x a j i hij small
  | «section» =>
    change Move.remove _ k (x a) (Fin.castAdd k i) = _
    simp only [Move.remove,Fin.append_left]
    exact congrArg (x a) (Fin.ext (by simp [hij]))

/-- An actual operation keeps the first-block coordinates of the anchors
which an interchange fixes, and the free coordinates; a correction keeps
those it is asked to keep. -/
theorem ActualStep.addedAnchors {U V : Endpoint source} {i₀ : Instruction} (act : ActualStep U V i₀)
    (h : U.Earlier V) {e : ℕ} {fresh : Set ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i₀ = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (corrected : i₀ = .adjust → ∀ a, U.KeepsInputsAt V e fresh a) :
    (∀ (a : ℕ) (l : Fin U.n) (l' : Fin V.n), l'.val = l.val → l.val < e →
      V.anchors.point a (Fin.castAdd V.k l') = U.anchors.point (U.indexAt V h a) (Fin.castAdd U.k l)) ∧
    ∀ (a : ℕ) (j : Fin U.k) (j' : Fin V.k), j'.val = j.val → j.val ∈ fresh →
      V.anchors.point a (Fin.natAdd V.n j') = U.anchors.point (U.indexAt V h a) (Fin.natAdd U.n j) := by
  have viaFree : i₀ ≠ .adjust → ∀ (a : ℕ) (j : Fin U.k) (j' : Fin V.k), j'.val = j.val →
      V.anchors.point a (Fin.natAdd V.n j') = U.anchors.point (U.indexAt V h a) (Fin.natAdd U.n j) := by
    intro adj a j j' hj
    obtain ⟨hk',eq⟩ := Endpoint.anchor_free_of h (by
      rw [act.instructions,List.drop_left]
      intro i hi
      rw [List.mem_singleton.mp hi]
      exact adj)
    have e' := eq a j'
    rw [show Fin.cast hk'.symm j' = j from Fin.ext (by simp [hj])] at e'
    exact e'.symm
  cases act with
  | absorb U f adm ok pos can =>
    exact ⟨fun a l l' hl small =>
      (ActualStep.absorb U f adm ok pos can).firstAnchors trivial fixes h a l l' hl small,
      fun a j j' hj _ => viaFree (by intro c; cases c) a j j' hj⟩
  | move U M ok points =>
    have ie : U.indexAt (U.afterMove M ok points) h = id := U.history.move_indexAt M ok points h
    have anchors : (U.afterMove M ok points).anchors.point = M.sample U.k U.anchors.point :=
      U.history.move_anchors M ok points
    refine ⟨fun a l l' hl small => ?_,fun a j j' hj _ => ?_⟩
    · rw [ie,anchors]
      exact M.sample_first_all fixes U.anchors.point a l l' hl small
    · rw [ie,anchors]
      exact (M.free_sample U.anchors.point a j').trans
        (congrArg (U.anchors.point a) (Fin.ext (show U.n + j'.val = U.n + j.val by rw [hj])))
  | solve H idx reg ok s strict along =>
    exact ⟨fun a l l' hl small =>
      (ActualStep.solve H idx reg ok s strict along).firstAnchors trivial fixes h a l l' hl small,
      fun a j j' hj _ => viaFree (by intro c; cases c) a j j' hj⟩
  | adjust U offset small' fixed ok =>
    have path : (U.adjustCoordinates offset small' fixed ok).path =
        Position.append U U.path .adjust id id := by
      cases U
      rfl
    have index : U.indexAt (U.adjustCoordinates offset small' fixed ok) h = id :=
      (Endpoint.at_last_step path).choose_spec.2
    rw [index]
    exact ⟨fun a l l' hl small => (corrected rfl a).1 l l' hl small,
      fun a j j' hj f => (corrected rfl a).2 j j' hj f⟩
  | narrow _ O S cut points =>
    have path : (U.narrowTo O S cut points).path = Position.append U U.path (.narrow O S) id id := by
      cases U
      rfl
    have index : U.indexAt (U.narrowTo O S cut points) h = id := (Endpoint.at_last_step path).choose_spec.2
    refine ⟨fun a l l' hl _ => ?_,fun a j j' hj _ => viaFree (by intro c; cases c) a j j' hj⟩
    rw [index]
    exact congrArg (U.anchors.point a) (Fin.ext (by simp [hl]))
  | select U s grows =>
    exact ⟨fun a l l' hl small =>
      (ActualStep.select U s grows).firstAnchors trivial fixes h a l l' hl small,
      fun a j j' hj _ => viaFree (by intro c; cases c) a j j' hj⟩

/-- An actual operation passes the added inputs whose interchange it
fixes, and at a correction those it is asked to keep. -/
theorem ActualStep.passesAdded {U V : Endpoint source} {i₀ : Instruction} (act : ActualStep U V i₀)
    (h : U.Earlier V) {e : ℕ} {fresh : Set ℕ}
    (fixes : ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i₀ = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j')
    (corrected : i₀ = .adjust → ∀ a, U.KeepsInputsAt V e fresh a) :
    U.PassesAdded V h e fresh :=
  ⟨fun x l l' hl small => act.firstInputs fixes h x l l' hl small,Endpoint.inputAt_free_at h,
    (act.addedAnchors h fixes corrected).1,(act.addedAnchors h fixes corrected).2⟩

/-- Through a run of stages whose interchanges fix the first `e` ordinary
coordinates and whose corrections keep the added inputs, the added inputs
pass from the first stage of the run to the last. -/
theorem Endpoint.passesAdded_steps (E : Endpoint source) {e : ℕ} {fresh : Set ℕ} {p : ℕ} :
    ∀ (d : ℕ) (hq : p + d ≤ E.path.length),
    (∀ c, p ≤ c → c ≤ p + d → e ≤ (E.atStep c).n) →
    (∀ c i, p ≤ c → c < p + d → E.instructions[c]? = some i →
      ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i = .affine b' c' L' →
        ∀ j' : Fin N, j'.val < e → b' j' = c' j' ∧ ∀ x, L' x j' = x j') →
    (∀ c, p ≤ c → c < p + d → E.instructions[c]? = some .adjust → ∀ a,
      (E.atStep c).KeepsInputsAt (E.atStep (c+1)) e fresh a) →
    (E.atStep p).PassesAdded (E.atStep (p+d)) (E.atStep_mono (Nat.le_add_right p d) hq) e fresh
  | 0, _, _, _, _ => Endpoint.PassesAdded.refl _
  | d+1, hq, size, fixes, corrected => by
    have prev := Endpoint.passesAdded_steps E d (by omega) (fun c h₁ h₂ => size c h₁ (by omega))
      (fun c i h₁ h₂ => fixes c i h₁ (by omega)) (fun c h₁ h₂ => corrected c h₁ (by omega))
    have lt : p + d < E.path.length := by omega
    have bound : p + d < E.instructions.length := by simpa [Endpoint.instructions] using lt
    have read : E.instructions[p+d]? = some (E.instructions[p+d]'bound) := List.getElem?_eq_getElem bound
    have act := E.each_actual (p+d) _ read
    have step := act.passesAdded (E.atStep_mono (Nat.le_succ (p+d)) lt) (e := e) (fresh := fresh)
      (fixes (p+d) _ (by omega) (by omega) read)
      (fun adj a => corrected (p+d) (by omega) (by omega) (adj ▸ read) a)
    exact prev.trans step (size (p+d) (by omega) (by omega))

/-- The interchange of a paired step fixes the added ordinary coordinates. -/
theorem Retention.step_fixes {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (st : g.step i j) (pass : g.Passive) :
    ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), j = .affine b' c' L' →
      ∀ j' : Fin N, j'.val < D.n - E.n → b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  intro N b' c' L' hj j' small
  rcases st with ⟨_,_,bad⟩ | ⟨c,L,c'',L'',_,hj',ret⟩ | ⟨_,_,_,bad⟩ |
    ⟨_,_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,_,bad,_⟩ |
    ⟨_,_,_,_,_,bad,_,_⟩ | ⟨_,bad⟩ | ⟨_,bad⟩
  all_goals try (rw [hj] at bad; cases bad)
  obtain ⟨hN,hb,hc,hL⟩ := Instruction.affine.inj (hj.symm.trans hj')
  subst hN
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hL
  have outside : j' ∉ range g.ordinary := (pass.ordinary_not_range j').mpr small
  exact ret.2.2 j' outside

/-- A stage of a retest after its front has the added ordinary inputs, and
its interchange fixes them. -/
theorem Retention.embedded_at {Z W : Endpoint source} (r : Retention Z W) {t : ℕ → ℕ} {skip : ℕ}
    (emb : List.Forall₂ (r.EmbeddedStepPlain t) Z.path (W.path.drop skip)) {c : ℕ} (hc : skip ≤ c)
    (lt : c < W.path.length) :
    W.n - Z.n ≤ (W.atStep c).n ∧ ∀ i, W.instructions[c]? = some i →
      ∀ {N : ℕ} (b' c' : Space N) (L' : Space N ≃L[ℝ] Space N), i = .affine b' c' L' →
        ∀ j' : Fin N, j'.val < W.n - Z.n → b' j' = c' j' ∧ ∀ x, L' x j' = x j' := by
  have lenEq : Z.path.length = W.path.length - skip := by rw [emb.length_eq,List.length_drop]
  have hz : c - skip < Z.path.length := by omega
  have hw : c - skip < (W.path.drop skip).length := by rw [List.length_drop]; omega
  obtain ⟨g,s,_,ins,st,_⟩ := emb.get hz hw
  have read : W.path[c]? = some ((W.path.drop skip).get ⟨c - skip,hw⟩) := by
    have h₁ : (W.path.drop skip)[c - skip]? = some ((W.path.drop skip).get ⟨c - skip,hw⟩) :=
      List.getElem?_eq_getElem hw
    rw [List.getElem?_drop,Nat.add_sub_cancel' hc] at h₁
    exact h₁
  have atC : W.atStep c = ((W.path.drop skip).get ⟨c - skip,hw⟩).before := by
    simp only [Endpoint.atStep,read,Option.map_some,Option.getD_some]
  have instr : W.instructions[c]? = some ((W.path.drop skip).get ⟨c - skip,hw⟩).instruction := by
    simp only [Endpoint.instructions,List.getElem?_map,read,Option.map_some]
  have size := ins.2.2.2
  refine ⟨?_,fun i hi => ?_⟩
  · rw [atC]
    omega
  · rw [instr] at hi
    obtain rfl := Option.some.inj hi
    intro N b' c' L' hj j' small
    exact Retention.step_fixes st ins.2.2.1 b' c' L' hj j' (by omega)

/-- A correction of an earlier stage of a retested start keeps the added
inputs of the anchors. -/
theorem Segment.CorrectionsKeepAdded.at_earlier {Z I V : Endpoint source} {B : Segment Z I V}
    (h : B.CorrectionsKeepAdded) {W : Endpoint source} (hW : W.Earlier I) {c : ℕ}
    (hc : W.instructions[c]? = some .adjust) (a : ℕ) :
    (W.atStep c).KeepsInputsAt (W.atStep (c+1)) (I.n - Z.n) B.retention.freshFree a := by
  have lenW : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
  have lt : c < W.path.length := by
    have := (List.getElem?_eq_some_iff.mp hc).1
    omega
  have hcI : I.instructions[c]? = some .adjust := by
    rw [← hc,← hW.instructions_eq,List.getElem?_take_of_lt lt]
  exact (h c hcI a).congr (hW.atStep_le lt.le) (hW.atStep_le lt)

/-- After the front of a retest at an earlier stage of a retested start,
the added inputs pass from every later stage to the end of that retest. -/
theorem Retention.passesAdded_of_embedded {Z I V U W' : Endpoint source} {B : Segment Z I V}
    (corrections : B.CorrectionsKeepAdded) (hW' : W'.Earlier I) (hU : U.Earlier Z) (r : Retention U W')
    {t : ℕ → ℕ} {skip : ℕ} (emb : List.Forall₂ (r.EmbeddedStepPlain t) U.path (W'.path.drop skip))
    (ins : B.retention.sameInsertion r) {p : ℕ} (hp : skip ≤ p) (hpW : p ≤ W'.path.length) :
    (W'.atStep p).PassesAdded W' (W'.atStep_earlier p) (W'.n - U.n) r.freshFree := by
  have fresh : r.freshFree = B.retention.freshFree := fresh_eq_of_heq hU.counts.2 hW'.counts.2 ins.2.1
  have size : W'.n - U.n = I.n - Z.n := ins.2.2.2
  have full := W'.passesAdded_steps (p := p) (e := W'.n - U.n) (fresh := r.freshFree)
    (W'.path.length - p) (by omega)
    (fun c _ h₂ => by
      rcases Nat.lt_or_ge c W'.path.length with lt | ge
      · exact (r.embedded_at emb (by omega) lt).1
      · have last : c = W'.path.length := by omega
        subst last
        rw [W'.atStep_length]
        omega)
    (fun c i _ h₂ read => (r.embedded_at emb (by omega) (by omega)).2 i read)
    (fun c _ _ read a => by
      rw [fresh,size]
      exact corrections.at_earlier hW' read a)
  exact full.congr rfl (by rw [Nat.add_sub_cancel' hpW,W'.atStep_length]) _

#print axioms Endpoint.inputAt_free_at
#print axioms Endpoint.PassesAdded.congr
#print axioms Endpoint.PassesAdded.refl
#print axioms Endpoint.PassesAdded.of_none
#print axioms Endpoint.PassesAdded.trans
#print axioms Endpoint.PassesAdded.added
#print axioms Move.sample_first_all
#print axioms ActualStep.addedAnchors
#print axioms ActualStep.passesAdded
#print axioms Endpoint.passesAdded_steps
#print axioms Retention.step_fixes
#print axioms Retention.embedded_at
#print axioms Segment.CorrectionsKeepAdded.at_earlier
#print axioms Retention.passesAdded_of_embedded

end Hilbert16.CleanRoom
