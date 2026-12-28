import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryIdentity
import Hilbert16.CleanRoom.Tools.CompletedHistoryMove
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.RegimeIndependentSolve
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.ShiftedHistoryReplay
import Hilbert16.CleanRoom.Transport
/-! # A calculation replayed with its first ordinary inputs and some free inputs moved

As the replay with the first ordinary inputs moved, the shift of every stage now
also moves free inputs: the free input at position `j` by the entry `e + j` of
the sequence of the stage. Moves, solves, stores, cuts and selections carry the
free part as they are, since they keep the free inputs. A correction is replayed
with its offset less the change, which must leave the original free inputs.
Source: `05-elimination.tex:35–58,84–98,138–155,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The first `e` ordinary inputs moved by the first entries of `ε`, and the free
input at position `j` by the entry `e + j`. -/
def placeShift {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) : Space (n + k) :=
  Fin.append (fun i : Fin n => if i.val < e then ε i.val else 0) (fun j : Fin k => ε (e + j.val))

@[simp] theorem placeShift_left {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (i : Fin n) :
    (placeShift (k := k) e ε) (Fin.castAdd k i) = if i.val < e then ε i.val else 0 := by
  simp [placeShift]

@[simp] theorem placeShift_right {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (j : Fin k) :
    (placeShift (n := n) e ε) (Fin.natAdd n j) = ε (e + j.val) := by
  simp [placeShift]

theorem placeShift_add {n k : ℕ} (e : ℕ) (ε κ : ℕ → ℝ) :
    placeShift (n := n) (k := k) e (fun l => ε l + κ l) = placeShift e ε + placeShift e κ := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [placeShift_left, Pi.add_apply]
    split_ifs <;> simp
  | right j => simp only [placeShift_right, Pi.add_apply]

/-- With no free part the shift is the shift of the first ordinary inputs. -/
theorem placeShift_eq_firstShift {n k : ℕ} (e : ℕ) (ε : ℕ → ℝ) (zero : ∀ j : Fin k, ε (e + j.val) = 0) :
    placeShift (n := n) (k := k) e ε = firstShift e ε := by
  funext i
  induction i using Fin.addCases with
  | left i => simp
  | right j => simp [zero j]

/-- Erasing the solved block commutes with moving the first inputs. -/
theorem eraseGraphState_placeShift {n k q : ℕ} (x : Space ((n + q) + k)) (e : ℕ) (ε : ℕ → ℝ) :
    eraseGraphState (x + placeShift e ε) = eraseGraphState x + placeShift e ε := by
  funext j
  induction j using Fin.addCases with
  | left j => simp [eraseGraphState]
  | right j => simp [eraseGraphState]

namespace Move

variable {N l K : ℕ} {c : Space N} {b' : Space l}

/-- With the passive entries taken from the moved new points, a move samples the
moved old points at the moved new points. -/
theorem atPoints_sample_placeShift (M : Move c b') (y : ℕ → Space (N + K)) (t : ℕ → ℕ) (e : ℕ)
    (ε : ℕ → ℕ → ℝ) (keep : M.instruction.ShiftsFirst e) (x : ℕ → Space (l + K))
    (hx : x = fun a => M.sample K y (t a) + placeShift e (ε a))
    (conv : Tendsto (fun a j => x a (Fin.castAdd K j)) atTop (𝓝 b')) :
    (M.atPoints x conv).sample K (fun a => y (t a) + placeShift e (ε a)) = x := by
  funext a
  cases M with
  | affine _ c₂ L =>
    have fix : ∀ v : Space _, (∀ j, e ≤ (j : Fin _).val → v j = 0) → L.symm v = v := by
      intro v hv
      have h := keep v hv
      calc L.symm v = L.symm (L v) := by rw [h]
        _ = v := L.symm_apply_apply v
    subst hx
    change affinePacketInput K c₂ c L.symm (y (t a) + placeShift e (ε a)) =
      affinePacketInput K c₂ c L.symm (y (t a)) + placeShift e (ε a)
    have lin : ordinaryBlockLinear K L.symm.toContinuousLinearMap (placeShift e (ε a)) =
        placeShift (n := _) (k := K) e (ε a) := by
      funext i
      induction i using Fin.addCases with
      | left i =>
        rw [ordinaryBlockLinear_left]
        have v := fix (fun j => placeShift (k := K) e (ε a) (Fin.castAdd K j)) (by
          intro j hj
          simp [Nat.not_lt.mpr hj])
        exact congrFun v i
      | right j => rw [ordinaryBlockLinear_right]
    simp only [affinePacketInput, map_add, lin, add_assoc]
  | passive b r u hu =>
    subst hx
    funext i
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => simp [atPoints, sample, passiveInputInsert]
      | right j => simp [atPoints, sample, passiveInputInsert]
    | right j => simp [atPoints, sample, passiveInputInsert]
  | «section» n =>
    subst hx
    funext i
    induction i using Fin.addCases with
    | left i => simp [atPoints, sample, remove]
    | right j => simp [atPoints, sample, remove]

end Move

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- A step replayed on a start whose anchors are the old ones with their first
`e` ordinary inputs moved by `ε`, along a regime of the old end moved the same
way. -/
def PlacedStep (e : ℕ) (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (ε : ℕ → ℕ → ℝ) (W : PacketRegimeWitness V.field.core)
    (U' : Endpoint source), StrictMono t → i.ShiftsFirst e →
    W.point = (fun a => V.anchors.point (t a) + placeShift e (ε a)) →
    FieldsAt U U' (fun a => U.anchors.point (U.indexAt V h (t a)) + placeShift e (ε a))
      (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      FieldsAt V V' (W.point ∘ v) (t ∘ v) ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v

/-- A step which reads the moved old anchors at the moved new anchors is
replayed at the readings. -/
theorem PlacedStep.of_completed {e : ℕ} {U V : Endpoint source} {i : Instruction}
    (c : CompletedStep U V i)
    (exact : ∀ (h : U.Earlier V) (a : ℕ) (v : ℕ → ℝ),
      U.inputAt V h (V.anchors.point a + placeShift e v) =
        U.anchors.point (U.indexAt V h a) + placeShift e v) :
    PlacedStep e U V i := by
  intro h t ε W U' _ _ pW start
  apply c h t W U'
  have read : U.inputAt V h ∘ W.point =
      fun a => U.anchors.point (U.indexAt V h (t a)) + placeShift e (ε a) := by
    rw [pW]
    funext a
    exact exact h (t a) (ε a)
  rw [read]
  exact start

/-- A step replayed on a start whose moved anchors carry, on top of the move
`ε` of the end, a vanishing part `κ` which a correction takes off its offset;
any other step carries no such part. -/
def PlacedStepK (e : ℕ) (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (ε κ : ℕ → ℕ → ℝ) (W : PacketRegimeWitness V.field.core)
    (U' : Endpoint source), StrictMono t → i.ShiftsFirst e →
    (i ≠ .adjust → ∀ a, κ a = 0) → (∀ a (j : Fin k), κ a (e + (U.oldFree j).val) = 0) →
    Tendsto (fun a => placeShift (n := U.n) (k := U.k) e (κ a)) atTop (𝓝 0) →
    W.point = (fun a => V.anchors.point (t a) + placeShift e (ε a)) →
    FieldsAt U U' (fun a => U.anchors.point (U.indexAt V h (t a)) + placeShift e (fun l => ε a l + κ a l))
      (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      FieldsAt V V' (W.point ∘ v) (t ∘ v) ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v ∧ (i = .adjust → v = id ∧ V.n = U.n)

/-- A step which is not a correction carries no extra part. -/
theorem PlacedStep.toK {e : ℕ} {U V : Endpoint source} {i : Instruction} (hs : PlacedStep e U V i)
    (hi : i ≠ .adjust) : PlacedStepK e U V i := by
  intro h t ε κ W U' ht keep hκ _ _ pW start
  have zero : (fun a => U.anchors.point (U.indexAt V h (t a)) + placeShift e (fun l => ε a l + κ a l)) =
      fun a => U.anchors.point (U.indexAt V h (t a)) + placeShift e (ε a) := by
    funext a
    rw [hκ hi a]
    simp only [Pi.zero_apply, add_zero]
  rw [zero] at start
  obtain ⟨V', g, v, hv, fields, instr, maps, tick⟩ := hs h t ε W U' ht keep pW start
  exact ⟨V', g, v, hv, fields, instr, maps, tick, fun h' => (hi h').elim⟩

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d l q : ℕ} {G : FlagSignature M K} {c : Space N} {b' : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- A store is replayed on moved anchors. -/
theorem placed_store (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.absorb f adm ok pos can).endpoint (.absorb f) :=
  Endpoint.PlacedStep.of_completed (H.completed_store calculus f adm ok pos can) fun h a v => by
    rw [H.absorb_inputAt f adm ok pos can h, H.absorb_indexAt f adm ok pos can h]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A product cut is replayed on moved anchors. -/
theorem placed_narrow (H : StageHistory source Y B) (U : Set (Space N)) (W : Set (Space K))
    (cut : Stage.cuttable Y U W) (inside : ∀ a, B.point a ∈ productSet U W) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.narrow U W cut inside).endpoint (.narrow U W) := by
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := (H.narrow U W cut inside).endpoint)
    (i := .narrow U W) (f := id) (s := id) rfl).choose_spec
  refine Endpoint.PlacedStep.of_completed (H.completed_narrow U W cut inside) fun h a v => ?_
  rw [maps.1, maps.2]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A selection is replayed on moved anchors. -/
theorem placed_subsequence (H : StageHistory source Y B) (s : ℕ → ℕ) (hs : StrictMono s) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.subsequence s hs).endpoint .select :=
  Endpoint.PlacedStep.of_completed (H.completed_subsequence s hs) fun h a v => by
    rw [H.subsequence_inputAt s hs h, H.subsequence_indexAt s hs h]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- A correction is replayed on moved anchors with its own offset. -/
theorem placed_adjust (H : StageHistory source Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.adjust offset small fixed ok).endpoint .adjust := by
  intro h t ε W U' ht _ pW replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.adjust offset small fixed ok
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = fun a => B.point (t a) + placeShift e (ε a) := by
    rw [points, maps.2]
    rfl
  let off : ℕ → Space (H.endpoint.n + H.endpoint.k) := fun a => offset (t a)
  have small' : Tendsto off atTop (𝓝 0) := small.comp ht.tendsto_atTop
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd N (H'.oldFree i)) = 0 := by
    rw [free]
    exact fixed (t a) i
  have anchorsE : E.endpoint.anchors.point = fun a => B.point a + offset a := ok.choose_spec
  have hW : W.point = fun a => B'.point a + off a := by
    rw [pW, pEq]
    funext a
    beta_reduce
    rw [congrFun anchorsE (t a)]
    exact add_right_comm _ _ _
  let ok' : RegimeAt (Y 0).core (fun a => B'.point a + off a) := ⟨W, hW⟩
  let E' := H'.adjust off small' fixed' ok'
  let g := H'.adjust_earlier off small' fixed' ok'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.adjust_instructions off small' fixed' ok',?_,maps'.2⟩
  · apply fieldsAt E E' rfl free (W.point ∘ id) (t ∘ id)
    · change ok'.choose.point = W.point ∘ id
      rw [ok'.choose_spec, ← hW]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

set_option backward.isDefEq.respectTransparency false in
/-- A correction is replayed on moved anchors with its offset less the extra
part of the move, which it takes off. -/
theorem placed_adjustK (H : StageHistory source Y B) (offset : ℕ → Space (N+K))
    (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd N (H.oldFree i)) = 0)
    (ok : RegimeAt (Y 0).core (fun a => B.point a + offset a)) (e : ℕ) :
    Endpoint.PlacedStepK e H.endpoint (H.adjust offset small fixed ok).endpoint .adjust := by
  intro h t ε κ W U' ht _ _ κfixed κsmall pW replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.adjust offset small fixed ok
  have maps := (Endpoint.at_last_step (D := H.endpoint) (E := E.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  have pEq : B'.point = fun a => B.point (t a) + placeShift e (fun l => ε a l + κ a l) := by
    rw [points, maps.2]
    rfl
  let off : ℕ → Space (H.endpoint.n + H.endpoint.k) := fun a => offset (t a) - placeShift e (κ a)
  have small' : Tendsto off atTop (𝓝 0) := by
    have lim := (small.comp ht.tendsto_atTop).sub κsmall
    rw [sub_zero] at lim
    exact lim
  have fixed' (a : ℕ) (i : Fin k) : off a (Fin.natAdd N (H'.oldFree i)) = 0 := by
    rw [free]
    show offset (t a) (Fin.natAdd N (H.oldFree i)) - placeShift e (κ a) (Fin.natAdd N (H.oldFree i)) = 0
    rw [fixed (t a) i, placeShift_right]
    have z : κ a (e + (H.oldFree i).val) = 0 := κfixed a i
    rw [z, sub_zero]
  have anchorsE : E.endpoint.anchors.point = fun a => B.point a + offset a := ok.choose_spec
  have hW : W.point = fun a => B'.point a + off a := by
    rw [pW, pEq]
    funext a
    beta_reduce
    rw [congrFun anchorsE (t a), placeShift_add]
    simp only [off]
    abel
  let ok' : RegimeAt (Y 0).core (fun a => B'.point a + off a) := ⟨W, hW⟩
  let E' := H'.adjust off small' fixed' ok'
  let g := H'.adjust_earlier off small' fixed' ok'
  have maps' := (Endpoint.at_last_step (D := H'.endpoint) (E := E'.endpoint) (i := .adjust)
    (f := id) (s := id) rfl).choose_spec
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.adjust_instructions off small' fixed' ok',?_,maps'.2,
    fun _ => ⟨rfl, rfl⟩⟩
  · apply fieldsAt E E' rfl free (W.point ∘ id) (t ∘ id)
    · change ok'.choose.point = W.point ∘ id
      rw [ok'.choose_spec, ← hW]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock maps'.2
  · rw [maps'.1,maps.1]

set_option backward.isDefEq.respectTransparency false in
/-- A move is replayed on moved anchors, with its passive entries read at the
moved new anchors. -/
theorem placed_move (H : StageHistory source Y B) (Mv : Move c b') (ok : (Mv.calculate Y).isSome)
    (points : RegimeAt (Mv.slots Y ok 0).core (Mv.sample K B.point)) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.move Mv ok points).endpoint Mv.instruction := by
  intro h t ε W U' _ keep pW replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.move Mv ok points
  let x : ℕ → Space (l+K) := W.point
  have conv : Tendsto (fun a j => x a (Fin.castAdd K j)) atTop (𝓝 b') := W.ordinary_converges
  have pEq : B'.point = fun a => B.point (t a) + placeShift e (ε a) := by
    rw [pointsEq, H.move_indexAt Mv ok points h]
    rfl
  let M' := Mv.atPoints x conv
  have ok' : (M'.calculate Y).isSome := (Mv.atPoints_calculate x conv Y).mpr ok
  have fields : M'.slots Y ok' = Mv.slots Y ok := Mv.atPoints_slots x conv Y ok ok'
  have hx : x = fun a => Mv.sample K B.point (t a) + placeShift e (ε a) := by
    change W.point = _
    rw [pW]
    funext a
    rw [show E.endpoint.anchors.point = Mv.sample K B.point from H.move_anchors Mv ok points]
  have sample : M'.sample K B'.point = x := by
    rw [pEq]
    exact Mv.atPoints_sample_placeShift B.point t e ε keep x hx conv
  have points' : RegimeAt (M'.slots Y ok' 0).core (M'.sample K B'.point) := by
    rw [fields, sample]
    exact ⟨W, rfl⟩
  let E' := H'.move M' ok' points'
  let g := H'.move_earlier M' ok' points'
  have gIdx := H'.move_indexAt M' ok' points' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,?_,?_,gIdx⟩
  · apply fieldsAt E E' fields free (x ∘ id) (t ∘ id)
    · change points'.choose.point = x ∘ id
      rw [points'.choose_spec, sample]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.move_instructions M' ok' points', Mv.atPoints_instruction x conv]
  · rw [H'.move_inputAt M' ok' points' g, H.move_inputAt Mv ok points h]
    change HEq (M'.input K) (Mv.input K)
    exact heq_of_eq (Mv.atPoints_input x conv)

end StageHistory

namespace StageHistory

variable {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

private theorem placedSolutionFields {idx : Fin q → Fin (d+1)}
    {ready : Stage.Ready Y} {reg : Stage.Regular Y idx}
    {J J' : Stage.Solution Y idx ready reg} (eq : J' = J)
    {BJ : PacketRegimeWitness (J.scalar 0).core} {BJ' : PacketRegimeWitness (J'.scalar 0).core}
    (H : StageHistory source J.scalar BJ) (H' : StageHistory source J'.scalar BJ')
    (free : H'.oldFree = H.oldFree) (x : ℕ → Space (N+K)) (t : ℕ → ℕ)
    (points : BJ'.point = x) (clock : H'.endpoint.index = H.endpoint.index ∘ t) :
    H.endpoint.FieldsAt H'.endpoint x t := by
  subst J'
  exact fieldsAt H H' rfl free x t points clock

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A solve is replayed on moved anchors with its identity selection: the moved
start erases to the moved end. -/
theorem placed_implicit (H : StageHistory source Y B) (idx : Fin q → Fin (d+1))
    (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) (e : ℕ) :
    Endpoint.PlacedStep e H.endpoint (H.implicit idx reg ok s hs along).endpoint (.solve c u idx) := by
  intro h t ε W U' _ _ pW replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.implicit idx reg ok s hs along
  have read : Stage.solveWithRaws Y B' idx H'.ready reg = Stage.solveWithRaws Y B idx H.ready reg :=
    Stage.solveWithRaws_regime_irrel Y B' B idx H.ready reg
  have ok' : (Stage.solveWithRaws Y B' idx H'.ready reg).isSome := by rwa [read]
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let J' := (Stage.solveWithRaws Y B' idx H'.ready reg).get ok'
  have eq : J' = J := Option.some.inj ((Option.some_get ok').trans (read.trans (Option.some_get ok).symm))
  have pEq : B'.point = fun a => B.point (s (t a)) + placeShift e (ε a) := by
    rw [pointsEq, H.implicit_indexAt idx reg ok s hs along h]
    rfl
  have erase : (fun a => eraseGraphState (B'.point a)) = W.point := by
    rw [pEq, pW]
    funext a
    rw [show E.endpoint.anchors.point (t a) = eraseGraphState (B.point (s (t a))) from
      congrFun (H.implicit_anchors idx reg ok s hs along) (t a)]
    exact eraseGraphState_placeShift _ e (ε a)
  have oldReg : RegimeAt (J.scalar 0).core (fun a => eraseGraphState (B'.point a)) := ⟨W, erase.symm⟩
  let along' : RegimeAt (J'.scalar 0).core (fun a => eraseGraphState (B'.point (id a))) := by
    rw [eq]
    exact oldReg
  let E' := H'.implicit idx reg ok' id strictMono_id along'
  let g := H'.implicit_earlier idx reg ok' id strictMono_id along'
  have gIdx := H'.implicit_indexAt idx reg ok' id strictMono_id along' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.implicit_instructions idx reg ok' id strictMono_id along',?_,gIdx⟩
  · apply placedSolutionFields (ready := H.ready) eq E E' free (W.point ∘ id) (t ∘ id)
    · change along'.choose.point = W.point ∘ id
      rw [along'.choose_spec]
      exact erase
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.implicit_inputAt idx reg ok' id strictMono_id along' g,H.implicit_inputAt idx reg ok s hs along h]
    change HEq J'.input J.input
    rw [eq]

end StageHistory

namespace Endpoint

/-- Every actual instruction is replayed on moved anchors. -/
theorem each_placed_step (calculus : Packages.FormulaPacketClosure source) (e : ℕ) (E : Endpoint source) :
    E.EachStep (PlacedStep e) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ => (StageHistory.mk free H).placed_store calculus f adm ok pos can e)
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl (fun _ => (StageHistory.mk free H).placed_move M ok points e)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ => (StageHistory.mk free H).placed_implicit idx reg ok s hs along e)
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ => (StageHistory.mk free H).placed_adjust offset small fixed ok e)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => (StageHistory.mk free H).placed_narrow U W cut inside e)
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl (fun _ => (StageHistory.mk free H).placed_subsequence s hs e)

private theorem move_ne_adjustP {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .adjust := by
  cases M <;> intro h <;> cases h

/-- Every actual instruction is replayed on moved anchors, a correction taking
off an extra part of the move. -/
theorem each_placed_stepK (calculus : Packages.FormulaPacketClosure source) (e : ℕ) (E : Endpoint source) :
    E.EachStep (PlacedStepK e) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    exact ih.append (.absorb f) id (fun a => a + (Stage.store_tail Y B f ok r can).choose) rfl
      (fun _ => ((StageHistory.mk free H).placed_store calculus f adm ok pos can e).toK (by
        intro h; cases h))
  | move H M ok points ih =>
    exact ih.append M.instruction (M.input _) id rfl
      (fun _ => ((StageHistory.mk free H).placed_move M ok points e).toK (move_ne_adjustP M))
  | @implicit _ _ _ _ b u Y B H idx r reg ok s hs along ih =>
    exact ih.append (.solve b u idx) ((Stage.solveWithRaws Y B idx r reg).get ok).input s rfl
      (fun _ => ((StageHistory.mk free H).placed_implicit idx reg ok s hs along e).toK (by
        intro h; cases h))
  | adjust H offset small fixed ok ih =>
    exact ih.append .adjust id id rfl (fun _ => (StageHistory.mk free H).placed_adjustK offset small fixed ok e)
  | narrow H U W cut inside ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => ((StageHistory.mk free H).placed_narrow U W cut inside e).toK
      (by intro h; cases h))
  | subsequence H s hs ih =>
    exact ih.append .select id s rfl (fun _ => ((StageHistory.mk free H).placed_subsequence s hs e).toK
      (by intro h; cases h))

variable {I I' E : Endpoint source}

private theorem read_anchors_congrP {U V : Endpoint source} (h : U = V) (a : ℕ) (i : InputPlace) :
    i.read (U.anchors.point a) = i.read (V.anchors.point a) := by
  subst h
  rfl

private theorem FieldsAt.read_anchorsP {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (h : U.FieldsAt V x t) (i : InputPlace) (a : ℕ) :
    i.read (V.anchors.point a) = i.read (x a) := by
  obtain ⟨B',H',rfl,_,rfl,_⟩ := h
  rfl

private theorem read_first_placeP {N K : ℕ} (x : Space (N+K)) (δ : ℕ → ℝ) {e l : ℕ} (hl : l < e) :
    (InputPlace.ordinary l).read (x + placeShift (n := N) (k := K) e δ) =
      (InputPlace.ordinary l).read x + if l < N then δ l else 0 := by
  by_cases h : l < N
  · simp only [InputPlace.read, dif_pos h, if_pos h, Pi.add_apply, add_right_inj]
    rw [placeShift_left]
    exact if_pos hl
  · simp [InputPlace.read, h]

private theorem read_free_placeP {N K : ℕ} (x : Space (N+K)) (δ : ℕ → ℝ) (e l : ℕ) :
    (InputPlace.free l).read (x + placeShift (n := N) (k := K) e δ) =
      (InputPlace.free l).read x + if l < K then δ (e + l) else 0 := by
  by_cases h : l < K
  · simp only [InputPlace.read, dif_pos h, if_pos h, Pi.add_apply, add_right_inj]
    rw [placeShift_right]
  · simp [InputPlace.read, h]

private theorem heq_compP {α β γ α' β' γ' : Type} {f : β → γ} {f' : β' → γ'}
    {g : α → β} {g' : α' → β'} (ha : α=α') (hb : β=β') (hc : γ=γ')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ∘ g) (f' ∘ g') := by
  subst α'; subst β'; subst γ'
  rw [eq_of_heq hf,eq_of_heq hg]

private theorem heq_idP {α β : Type} (eq : α=β) : HEq (@id α) (@id β) := by subst β; rfl

private theorem heq_inputAt_reflP {U V : Endpoint source} (eq : U = V) (hU : U.Earlier V) :
    HEq (U.inputAt V hU) (@id (Space (V.n + V.k))) := by
  subst eq
  rw [Endpoint.inputAt_refl]

private theorem heq_inputAt_bothP {U V U' V' : Endpoint source} (e : U = V) (e' : U' = V')
    (hU : U.Earlier V) (hU' : U'.Earlier V') (sp : Space (V.n + V.k) = Space (V'.n + V'.k)) :
    HEq (U.inputAt V hU) (U'.inputAt V' hU') :=
  (heq_inputAt_reflP e hU).trans ((heq_idP sp).trans (heq_inputAt_reflP e' hU').symm)

private theorem heq_inputAt_endP {U V V' : Endpoint source} (e : V = V') (h : U.Earlier V)
    (h' : U.Earlier V') : HEq (U.inputAt V h) (U.inputAt V' h') := by
  subst e
  rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replay the actual suffix with the first `e` ordinary inputs of every stage
moved by one sequence, along the clock `ρ` of the end. Each stage of the replay
has the literal fields of its stage at the moved anchors, and the replay has
the literal instructions and the input maps between every two stages. -/
theorem Earlier.replay_placed (h : I.Earlier E) (calculus : Packages.FormulaPacketClosure source)
    (e : ℕ) (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (σ : ℕ → ℕ → ℕ → ℝ)
    (keeps : ∀ i ∈ E.instructions.drop I.path.length, i.ShiftsFirst e)
    (still : ∀ j < (E.instructions.drop I.path.length).length,
      (E.instructions.drop I.path.length)[j]? ≠ some .adjust → σ j = σ (j+1))
    (moves : ∀ j < (E.instructions.drop I.path.length).length,
      Tendsto (fun a => placeShift (n := (E.atStep (I.path.length+j)).n) (k := (E.atStep (I.path.length+j)).k) e
        (fun l => σ j a l - σ (j+1) a l)) atTop (𝓝 0))
    (jumps : ∀ j < (E.instructions.drop I.path.length).length,
      (E.instructions.drop I.path.length)[j]? = some .adjust → ∀ a l, l < e →
        σ j a l - σ (j+1) a l =
          (InputPlace.ordinary l).read ((E.atStep (I.path.length+(j+1))).anchors.point
            ((E.atStep (I.path.length+(j+1))).indexAt E (E.atStep_earlier _) (ρ a))) -
          (InputPlace.ordinary l).read ((E.atStep (I.path.length+j)).anchors.point
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) (ρ a))))
    (F : ℕ → Prop)
    (jumpsFree : ∀ j < (E.instructions.drop I.path.length).length,
      (E.instructions.drop I.path.length)[j]? = some .adjust → ∀ a l, F l →
        σ j a (e + l) - σ (j+1) a (e + l) =
          (InputPlace.free l).read ((E.atStep (I.path.length+(j+1))).anchors.point
            ((E.atStep (I.path.length+(j+1))).indexAt E (E.atStep_earlier _) (ρ a))) -
          (InputPlace.free l).read ((E.atStep (I.path.length+j)).anchors.point
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) (ρ a))))
    (oldFixed : ∀ j ≤ (E.instructions.drop I.path.length).length, ∀ a (i : Fin k),
      σ j a (e + (E.oldFree i).val) = 0)
    (regimes : ∀ j ≤ (E.instructions.drop I.path.length).length,
      RegimeAt (E.atStep (I.path.length+j)).field.core
        (fun a => (E.atStep (I.path.length+j)).anchors.point
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) (ρ a)) + placeShift e (σ j a)))
    (start : I.FieldsAt I' (fun a => I.anchors.point (I.indexAt E h (ρ a)) + placeShift e (σ 0 a))
      (I.indexAt E h ∘ ρ)) :
    ∃ (E' : Endpoint source) (g : I'.Earlier E') (v : ℕ → ℕ), StrictMono v ∧
      E.FieldsAt E' (fun a => E.anchors.point (ρ (v a)) +
        placeShift e (σ (E.instructions.drop I.path.length).length (v a))) (ρ ∘ v) ∧
      E'.instructions = I'.instructions ++ E.instructions.drop I.path.length ∧
      HEq (I'.inputAt E' g) (I.inputAt E h) ∧ I'.indexAt E' g = v ∧
      (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          (fun a => (E.atStep (I.path.length+j)).anchors.point
            ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) (ρ (s a))) +
              placeShift e (σ j (s a)))
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ ρ ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j)))
            (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
      (∀ i j, i ≤ j → j ≤ (E.instructions.drop I.path.length).length →
        ∃ (old : (E.atStep (I.path.length+i)).Earlier (E.atStep (I.path.length+j)))
          (new : (E'.atStep (I'.path.length+i)).Earlier (E'.atStep (I'.path.length+j))),
          HEq ((E'.atStep (I'.path.length+i)).inputAt (E'.atStep (I'.path.length+j)) new)
            ((E.atStep (I.path.length+i)).inputAt (E.atStep (I.path.length+j)) old)) ∧
      (∀ c < (E.instructions.drop I.path.length).length,
        (E.instructions.drop I.path.length)[c]? = some .adjust → ∀ a l, l < e →
          (InputPlace.ordinary l).read ((E'.atStep (I'.path.length+(c+1))).anchors.point a) =
            (InputPlace.ordinary l).read ((E'.atStep (I'.path.length+c)).anchors.point a)) ∧
      ∀ c < (E.instructions.drop I.path.length).length,
        (E.instructions.drop I.path.length)[c]? = some .adjust → ∀ a l, F l →
          (InputPlace.free l).read ((E'.atStep (I'.path.length+(c+1))).anchors.point a) =
            (InputPlace.free l).read ((E'.atStep (I'.path.length+c)).anchors.point a) := by
  let tail := E.instructions.drop I.path.length
  have le : I.path.length ≤ E.path.length := by
    have read := congrArg List.length h.instructions_eq
    simp only [List.length_take,Endpoint.instructions,List.length_map] at read
    omega
  have length : E.path.length = I.path.length + tail.length := by
    simp [tail,Endpoint.instructions]
    omega
  let old (j : ℕ) := E.atStep (I.path.length+j)
  have prior (j : ℕ) (hj : j ≤ tail.length) : I.Earlier (old j) :=
    h.atStep_after (by simp [Endpoint.instructions]) (by omega)
  let after := fun j => E.atStep_earlier (I.path.length+j)
  have run (j : ℕ) (hj : j ≤ tail.length) :
      ∃ (V' : Endpoint source) (g : I'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
        (old j).FieldsAt V'
          (fun a => (old j).anchors.point ((old j).indexAt E (after j) (ρ (v a))) + placeShift e (σ j (v a)))
          ((old j).indexAt E (after j) ∘ ρ ∘ v) ∧
        V'.instructions = I'.instructions ++ tail.take j ∧
        HEq (I'.inputAt V' g) (I.inputAt (old j) (prior j hj)) ∧ I'.indexAt V' g = v ∧
        (∀ a ≤ j, ∃ s : ℕ → ℕ, StrictMono s ∧ (old a).FieldsAt (V'.atStep (I'.path.length+a))
           (fun b => (old a).anchors.point ((old a).indexAt E (after a) (ρ (s b))) + placeShift e (σ a (s b)))
           ((old a).indexAt E (after a) ∘ ρ ∘ s) ∧
          ∃ (p : I.Earlier (old a)) (q : I'.Earlier (V'.atStep (I'.path.length+a))),
            HEq (I'.inputAt _ q) (I.inputAt _ p)) ∧
        (∀ a c, a ≤ c → c ≤ j → ∃ (p : (old a).Earlier (old c))
          (q : (V'.atStep (I'.path.length+a)).Earlier (V'.atStep (I'.path.length+c))),
          HEq ((V'.atStep (I'.path.length+a)).inputAt (V'.atStep (I'.path.length+c)) q)
            ((old a).inputAt (old c) p)) ∧
        (∀ c < j, tail[c]? = some .adjust → ∀ a l, l < e →
          (InputPlace.ordinary l).read ((V'.atStep (I'.path.length+(c+1))).anchors.point a) =
            (InputPlace.ordinary l).read ((V'.atStep (I'.path.length+c)).anchors.point a)) ∧
        ∀ c < j, tail[c]? = some .adjust → ∀ a l, F l →
          (InputPlace.free l).read ((V'.atStep (I'.path.length+(c+1))).anchors.point a) =
            (InputPlace.free l).read ((V'.atStep (I'.path.length+c)).anchors.point a) := by
    induction j with
    | zero =>
      have eq : old 0 = I := by change E.atStep I.path.length = I; exact h.atStep_length
      have baseSel {U : Endpoint source} (eq : U=I) (hU : U.Earlier E) :
          U.FieldsAt I' (fun a => U.anchors.point (U.indexAt E hU (ρ (id a))) + placeShift e (σ 0 (id a)))
            (U.indexAt E hU ∘ ρ ∘ id) := by
        subst U
        exact start
      have selected := baseSel eq (after 0)
      let g : I'.Earlier I' := Or.inl rfl
      have maps₀ : HEq (I'.inputAt I' g) (I.inputAt (old 0) (prior 0 hj)) := by
        rw [Endpoint.inputAt_refl]
        have oldMap {U : Endpoint source} (eq : U=I) (hU : I.Earlier U) :
            HEq (I.inputAt U hU) (@id (Space (I.n+I.k))) := by
          subst U
          rw [Endpoint.inputAt_refl]
        exact (heq_idP start.space_eq.symm).trans (oldMap eq (prior 0 hj)).symm
      refine ⟨I',g,id,strictMono_id,selected,by simp,maps₀,I'.indexAt_refl _,?_,?_,
        fun c hc => absurd hc (Nat.not_lt_zero c), fun c hc => absurd hc (Nat.not_lt_zero c)⟩
      swap
      · intro a c hac hc
        obtain rfl : c=0 := by omega
        obtain rfl : a=0 := by omega
        have sp : Space ((I'.atStep (I'.path.length+0)).n+(I'.atStep (I'.path.length+0)).k) =
            Space ((old 0).n+(old 0).k) := by
          rw [show I'.atStep (I'.path.length+0) = I' from I'.atStep_length, eq]
          exact start.space_eq.symm
        exact ⟨Or.inl rfl, Or.inl rfl, heq_inputAt_bothP rfl rfl _ _ sp⟩
      intro a ha
      obtain rfl : a=0 := by omega
      change ∃ s, StrictMono s ∧ (old 0).FieldsAt (I'.atStep I'.path.length)
        (fun b => (old 0).anchors.point ((old 0).indexAt E (after 0) (ρ (s b))) + placeShift e (σ 0 (s b)))
        ((old 0).indexAt E (after 0) ∘ ρ ∘ s) ∧
        ∃ (p : I.Earlier (old 0)) (q : I'.Earlier (I'.atStep I'.path.length)),
          HEq (I'.inputAt _ q) (I.inputAt _ p)
      rw [I'.atStep_length]
      exact ⟨id,strictMono_id,selected,prior 0 hj,g,maps₀⟩
    | succ j ih =>
      have hj' : j < tail.length := by omega
      let i := tail[j]
      have readTail : tail[j]? = some i := List.getElem?_eq_getElem hj'
      have read : E.instructions[I.path.length+j]? = some i := by
        simpa only [tail,List.getElem?_drop,Nat.add_comm] using readTail
      have step : (old j).Earlier (old (j+1)) := Endpoint.EachStep.earlier E _ _ read
      have replay := E.each_placed_stepK calculus e _ _ read
      obtain ⟨V',g,v,hv,sel,list,maps,tick,stages,pairIH,stillIH,stillFreeIH⟩ := ih (by omega)
      obtain ⟨Q,pointQ⟩ := regimes (j+1) (by omega)
      let W := reindex Q v hv
      let t := (old (j+1)).indexAt E (after (j+1)) ∘ ρ ∘ v
      have ht : StrictMono t := (Endpoint.indexAt_strictMono (after (j+1))).comp (hρ.comp hv)
      have pointW : W.point = fun a => (old (j+1)).anchors.point (t a) + placeShift e ((σ (j+1) ∘ v) a) := by
        change Q.point ∘ v = _
        rw [pointQ]
        rfl
      let κ : ℕ → ℕ → ℝ := fun a l => σ j (v a) l - σ (j+1) (v a) l
      have rel : (old j).FieldsAt V'
          (fun a => (old j).anchors.point ((old j).indexAt (old (j+1)) step (t a)) +
            placeShift e (fun l => (σ (j+1) ∘ v) a l + κ a l))
          ((old j).indexAt (old (j+1)) step ∘ t) := by
        have eq : (old j).indexAt E (after j) = (old j).indexAt (old (j+1)) step ∘
            (old (j+1)).indexAt E (after (j+1)) := Endpoint.indexAt_trans step (after (j+1))
        rw [eq] at sel
        have hσ : ∀ a, σ j (v a) = fun l => (σ (j+1) ∘ v) a l + κ a l := fun a => funext fun l => by
          simp only [κ, Function.comp_apply]
          ring
        simp only [hσ] at sel
        exact sel
      have keep : i.ShiftsFirst e := keeps i (List.getElem_mem hj')
      have hκ0 : i ≠ .adjust → ∀ a, κ a = 0 := by
        intro hi a
        have hne : tail[j]? ≠ some .adjust := by
          rw [readTail]
          exact fun hh => hi (Option.some.inj hh)
        have hs := still j hj' hne
        funext l
        simp only [κ, hs, sub_self, Pi.zero_apply]
      have hκt : Tendsto (fun a => placeShift (n := (old j).n) (k := (old j).k) e (κ a)) atTop (𝓝 0) :=
        (moves j hj').comp hv.tendsto_atTop
      have hκf : ∀ a (i' : Fin k), κ a (e + ((old j).oldFree i').val) = 0 := by
        intro a i'
        obtain ⟨_, same⟩ := (after j).oldFree
        have val : ((old j).oldFree i').val = (E.oldFree i').val := by rw [← same i']; rfl
        simp only [κ, val, oldFixed j hj'.le (v a) i', oldFixed (j+1) hj' (v a) i', sub_self]
      obtain ⟨W',g',u,hu,sel',list',maps',tick',adjU⟩ :=
        replay step t (σ (j+1) ∘ v) κ W V' ht keep hκ0 hκf hκt pointW rel
      rw [pointW] at sel'
      let g'' := g.trans g'
      have totalMap : HEq (I'.inputAt W' g'') (I.inputAt (old (j+1)) (prior (j+1) hj)) := by
        rw [Endpoint.inputAt_trans g g',show I.inputAt (old (j+1)) (prior (j+1) hj) =
          I.inputAt (old j) (prior j (by omega)) ∘ (old j).inputAt (old (j+1)) step from
          Endpoint.inputAt_trans (prior j (by omega)) step]
        exact heq_compP sel'.space_eq.symm sel.space_eq.symm start.space_eq.symm maps maps'
      have sel'' : (old (j+1)).FieldsAt W'
          (fun a => (old (j+1)).anchors.point ((old (j+1)).indexAt E (after (j+1)) (ρ ((v ∘ u) a))) +
            placeShift e (σ (j+1) ((v ∘ u) a)))
          ((old (j+1)).indexAt E (after (j+1)) ∘ ρ ∘ (v ∘ u)) := sel'
      have len : V'.path.length = I'.path.length+j := by
        have eq := congrArg List.length list
        simpa [Endpoint.instructions,List.length_take, min_eq_left (show j ≤ tail.length by omega)] using eq
      have len' : W'.path.length = I'.path.length+(j+1) := by
        have eq := congrArg List.length list'
        simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at eq
        omega
      refine ⟨W',g'',v ∘ u,hv.comp hu,sel'',?_,totalMap,?_,?_,?_,?_,?_⟩
      · rw [list',list,List.take_succ,readTail,Option.toList_some,List.append_assoc]
      · rw [Endpoint.indexAt_trans g g',tick,tick']
      · intro a ha
        by_cases le : a ≤ j
        · obtain ⟨s,hs,receipt⟩ := stages a le
          rw [g'.atStep_le (by rw [len]; omega)]
          exact ⟨s,hs,receipt⟩
        · obtain rfl : a=j+1 := by omega
          rw [← len',W'.atStep_length]
          exact ⟨v ∘ u,hv.comp hu,sel'',prior (j+1) hj,g'',totalMap⟩
      · intro a c hac hc
        by_cases le : c ≤ j
        · obtain ⟨p,q,hpq⟩ := pairIH a c hac le
          rw [g'.atStep_le (show I'.path.length+a ≤ V'.path.length by rw [len]; omega),
            g'.atStep_le (show I'.path.length+c ≤ V'.path.length by rw [len]; omega)]
          exact ⟨p,q,hpq⟩
        · obtain rfl : c=j+1 := by omega
          have endW : W'.atStep (I'.path.length+(j+1)) = W' := by rw [← len',W'.atStep_length]
          have endV : V'.atStep (I'.path.length+j) = V' := by rw [← len,V'.atStep_length]
          by_cases top : a = j+1
          · subst top
            refine ⟨Or.inl rfl,Or.inl rfl,?_⟩
            exact heq_inputAt_bothP rfl rfl _ _
              (by rw [endW]; exact sel'.space_eq.symm)
          · obtain ⟨p,q,hpq⟩ := pairIH a j (by omega) le_rfl
            obtain ⟨s,hs,receipt,_⟩ := stages a (by omega)
            have stepW : V'.Earlier (W'.atStep (I'.path.length+(j+1))) := by rw [endW]; exact g'
            have qV : (V'.atStep (I'.path.length+a)).Earlier V' := V'.atStep_earlier _
            rw [g'.atStep_le (show I'.path.length+a ≤ V'.path.length by rw [len]; omega)]
            refine ⟨p.trans step,qV.trans stepW,?_⟩
            rw [Endpoint.inputAt_trans qV stepW,Endpoint.inputAt_trans p step]
            have hq : HEq ((V'.atStep (I'.path.length+a)).inputAt V' qV)
                ((old a).inputAt (old j) p) := (heq_inputAt_endP endV q qV).symm.trans hpq
            have hstep : HEq (V'.inputAt (W'.atStep (I'.path.length+(j+1))) stepW)
                ((old j).inputAt (old (j+1)) step) := (heq_inputAt_endP endW stepW g').trans maps'
            exact heq_compP (by rw [endW]; exact sel'.space_eq.symm) sel.space_eq.symm
              receipt.space_eq.symm hq hstep
      · intro c hc adj a l hl
        by_cases lt : c < j
        · have h1 : W'.atStep (I'.path.length+(c+1)) = V'.atStep (I'.path.length+(c+1)) :=
            g'.atStep_le (by omega)
          have h0 : W'.atStep (I'.path.length+c) = V'.atStep (I'.path.length+c) :=
            g'.atStep_le (by omega)
          rw [read_anchors_congrP h1 a, read_anchors_congrP h0 a]
          exact stillIH c lt adj a l hl
        · have hcj : c = j := by omega
          rw [hcj] at adj ⊢
          have hi : i = .adjust := by
            rw [readTail] at adj
            exact Option.some.inj adj
          obtain ⟨rfl, hn₀⟩ := adjU hi
          have hn : (old (j+1)).n = (old j).n := hn₀
          have endW : W'.atStep (I'.path.length+(j+1)) = W' := by rw [← len', W'.atStep_length]
          have endV : W'.atStep (I'.path.length+j) = V' := by
            rw [g'.atStep_le len.symm.le, ← len, V'.atStep_length]
          rw [read_anchors_congrP endW a, read_anchors_congrP endV a, FieldsAt.read_anchorsP sel'' _ a,
            FieldsAt.read_anchorsP sel _ a]
          have key : σ j (v a) l - σ (j+1) (v a) l =
              (InputPlace.ordinary l).read ((old (j+1)).anchors.point
                ((old (j+1)).indexAt E (after (j+1)) (ρ (v a)))) -
              (InputPlace.ordinary l).read ((old j).anchors.point
                ((old j).indexAt E (after j) (ρ (v a)))) := jumps j hj' adj (v a) l hl
          simp only [Function.comp_apply, id_eq]
          rw [read_first_placeP _ _ hl, read_first_placeP _ _ hl]
          by_cases hN : l < (old j).n
          · have hN1 : l < (old (j+1)).n := by rw [hn]; exact hN
            rw [if_pos hN1, if_pos hN]
            linarith
          · have hN1 : ¬ l < (old (j+1)).n := by rw [hn]; exact hN
            rw [if_neg hN1, if_neg hN]
            simp only [InputPlace.read, dif_neg hN1, dif_neg hN]
      · intro c hc adj a l hl
        by_cases lt : c < j
        · have h1 : W'.atStep (I'.path.length+(c+1)) = V'.atStep (I'.path.length+(c+1)) :=
            g'.atStep_le (by omega)
          have h0 : W'.atStep (I'.path.length+c) = V'.atStep (I'.path.length+c) :=
            g'.atStep_le (by omega)
          rw [read_anchors_congrP h1 a, read_anchors_congrP h0 a]
          exact stillFreeIH c lt adj a l hl
        · have hcj : c = j := by omega
          rw [hcj] at adj ⊢
          have hi : i = .adjust := by
            rw [readTail] at adj
            exact Option.some.inj adj
          obtain ⟨rfl, _⟩ := adjU hi
          obtain ⟨hk, _⟩ := step.free_subset
          have endW : W'.atStep (I'.path.length+(j+1)) = W' := by rw [← len', W'.atStep_length]
          have endV : W'.atStep (I'.path.length+j) = V' := by
            rw [g'.atStep_le len.symm.le, ← len, V'.atStep_length]
          rw [read_anchors_congrP endW a, read_anchors_congrP endV a, FieldsAt.read_anchorsP sel'' _ a,
            FieldsAt.read_anchorsP sel _ a]
          have key := jumpsFree j hj' adj (v a) l hl
          simp only [Function.comp_apply, id_eq]
          rw [read_free_placeP, read_free_placeP]
          by_cases hK : l < (old j).k
          · have hK1 : l < (old (j+1)).k := by rw [← hk]; exact hK
            rw [if_pos hK1, if_pos hK]
            linarith
          · have hK1 : ¬ l < (old (j+1)).k := by rw [← hk]; exact hK
            rw [if_neg hK1, if_neg hK]
            simp only [InputPlace.read, dif_neg hK1, dif_neg hK]
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages,pairR,stillR,stillFR⟩ := run tail.length le_rfl
  have eq : old tail.length = E := by
    change E.atStep (I.path.length+tail.length) = E
    rw [← length,E.atStep_length]
  refine ⟨E',g,v,hv,?_,?_,?_,tick,stages,pairR,stillR,stillFR⟩
  · have finalSel {U : Endpoint source} (eq : U=E) (hU : U.Earlier E)
        (receipt : U.FieldsAt E'
          (fun a => U.anchors.point (U.indexAt E hU (ρ (v a))) + placeShift e (σ tail.length (v a)))
          (U.indexAt E hU ∘ ρ ∘ v)) :
        E.FieldsAt E' (fun a => E.anchors.point (ρ (v a)) + placeShift e (σ tail.length (v a))) (ρ ∘ v) := by
      subst U
      simp only [Endpoint.indexAt_refl,Function.id_comp] at receipt
      exact receipt
    exact finalSel eq (after tail.length) sel
  · rwa [List.take_length] at list
  · have finalMap {U : Endpoint source} (eq : U=E) (hU : I.Earlier U)
        (read : HEq (I'.inputAt E' g) (I.inputAt U hU)) : HEq (I'.inputAt E' g) (I.inputAt E h) := by
      subst U
      exact read
    exact finalMap eq (prior tail.length le_rfl) maps

#print axioms eraseGraphState_placeShift
#print axioms Move.atPoints_sample_placeShift
#print axioms Endpoint.PlacedStep.of_completed
#print axioms StageHistory.placed_store
#print axioms StageHistory.placed_narrow
#print axioms StageHistory.placed_subsequence
#print axioms StageHistory.placed_adjust
#print axioms StageHistory.placed_move
#print axioms StageHistory.placed_implicit
#print axioms Endpoint.each_placed_step
#print axioms Endpoint.PlacedStep.toK
#print axioms StageHistory.placed_adjustK
#print axioms Endpoint.each_placed_stepK
#print axioms Endpoint.Earlier.replay_placed

end Endpoint

end Hilbert16.CleanRoom
