import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AnchorFreeNear
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.EndSlotCopy
import Hilbert16.CleanRoom.Tools.ExactSlotReplay
import Hilbert16.CleanRoom.Tools.OrdinaryShiftRegime
import Hilbert16.CleanRoom.Tools.PaddedQuietCopy
import Hilbert16.CleanRoom.Tools.PairwiseReplay
import Hilbert16.CleanRoom.Tools.PhysicalReplayGeometry
import Hilbert16.CleanRoom.Tools.QuietCopy
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.ShiftedClosedStart
import Hilbert16.CleanRoom.Tools.ShiftedHistoryReplay
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
import Hilbert16.CleanRoom.Transport
/-! # A copy of a calculation with the inserted inputs of its start at the readings

The inserted ordinary inputs of the start of a calculation on a closed start are
moved to the readings of the final anchors from the first chart on: one
selection and one correction directly after the first chart, then every
operation of the start with its own data at the moved anchors, except that a
later correction leaves the inserted inputs where they are, its part there being
taken over by the correction in front. The other inputs
of the start are already read exactly at its anchors along the hits, the
retained ones by the stage comparison and the free ones by hypothesis. The
closed start is carried to the copy with the correction in its front run. The
changes are replayed at the readings, so the copy reads the old maps along a
selection of the old hits and its start is anchored at the readings of its
final anchors.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:138–155,233–269,383–401,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology
open private Hilbert16.CleanRoom.Endpoint.selectAnchors_path from Hilbert16.CleanRoom.Calculus.RetestPairedSelection

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A moved block of vanishing displacements vanishes. -/
theorem firstShift_tendsto {N K : ℕ} (e : ℕ) {ε : ℕ → ℕ → ℝ}
    (small : ∀ i, Tendsto (fun a => ε a i) atTop (𝓝 0)) :
    Tendsto (fun a => firstShift (n := N) (k := K) e (ε a)) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun l => ?_
  induction l using Fin.addCases with
  | left i =>
    simp only [firstShift_left, Pi.zero_apply]
    split_ifs
    · exact small i.val
    · exact tendsto_const_nhds
  | right j =>
    simp only [firstShift_right, Pi.zero_apply]
    exact tendsto_const_nhds

/-- Vanishing displacements of the ordinary inputs of regimes on finitely many
endpoints are regimes along one common further selection. -/
theorem common_ordinary_shift_regimes (Z : ℕ → Endpoint source) (L : ℕ)
    (x δ : ∀ j, ℕ → Space ((Z j).n + (Z j).k)) (r : ∀ j ≤ L, RegimeAt (Z j).field.core (x j))
    (small : ∀ j ≤ L, Tendsto (δ j) atTop (𝓝 0))
    (free : ∀ j ≤ L, ∀ a (l : Fin (Z j).k), δ j a (Fin.natAdd (Z j).n l) = 0) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j ≤ L,
      RegimeAt (Z j).field.core (fun a => x j (s a) + δ j (s a)) := by
  have close : ∀ j ≤ L, Tendsto (fun a => (x j a + δ j a) - x j a) atTop (𝓝 0) := by
    intro j hj
    simpa only [add_sub_cancel_left] using small j hj
  obtain ⟨s, hs, reg⟩ := common_vanishing_regimes Z L x (fun j a => x j a + δ j a) r close
    (fun j hj => by
      obtain ⟨W, hW⟩ := r j hj
      refine eventually_realDomain_of_free ⟨W, hW⟩ _ (close j hj) (Eventually.of_forall fun a => ?_)
      simp only [Pi.add_apply, free j hj a, add_zero]
      rw [← hW]
      exact (((Z j).field.core.real_domain_product _).mp (W.admissible a)).2)
  exact ⟨s, hs, reg⟩

namespace Retention

/-- A paired operation keeps every vector of the inserted inputs, which come
first. -/
theorem step_shiftsFirst {E D : Endpoint source} (g : Retention E D) (passive : g.Passive)
    {i j : Instruction} (st : g.step i j) : j.ShiftsFirst (D.n - E.n) := by
  rcases st with ⟨f,rfl,rfl⟩ | ⟨c,L,c',L',rfl,rfl,ra⟩ | ⟨q,r,rfl,rfl⟩ | ⟨l,l',a,_,rfl,rfl,_⟩ |
    ⟨l,l',q,c,c',r,idx,a,a',rfl,rfl,_⟩ | ⟨U,W,U',W',rfl,rfl,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals try trivial
  intro v hv
  funext j
  by_cases hj : j ∈ range g.ordinary
  · obtain ⟨i, rfl⟩ := hj
    have zero : v ∘ g.ordinary = 0 := by
      funext i'
      apply hv
      rw [passive.1 i']
      omega
    rw [ra.2.1 v i, zero, map_zero, Pi.zero_apply, hv _ (by rw [passive.1 i]; omega)]
  · exact (ra.2.2 j hj).2 v

/-- Every new operation of a closed pairing keeps every vector of the inserted
inputs. -/
theorem ClosedPairs.shiftsFirst {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} :
    {xs : List (Position source (X.n+X.k))} → {ys : List (Position source (D.n+D.k))} →
    ClosedPairs p s front last xs ys strict → ∀ q ∈ ys, q.instruction.ShiftsFirst (D.n - X.n)
  | _, _, .nil => fun q hq => by cases hq
  | _, _, .pair g _ _ _ _ _ step _ rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · obtain ⟨_, ins, st, _⟩ := step
        have k := g.step_shiftsFirst ins.2.2.1 st
        rw [ins.2.2.2] at k
        exact k
      · exact ClosedPairs.shiftsFirst rest q tail
  | _, _, .quiet extra _ rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · have h := extra.1
        generalize q.instruction = i at h ⊢
        cases i <;> first | trivial | exact h.elim
      · exact ClosedPairs.shiftsFirst rest q tail
  | _, _, .frontAdjust correction rest => fun q hq => by
      rcases List.mem_cons.mp hq with rfl | tail
      · rw [correction]
        trivial
      · exact ClosedPairs.shiftsFirst rest q tail

/-- A closed start which inserts inputs is in the stage form. -/
theorem Closed.frontStage_of_pos {X D : Endpoint source} {g : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (c : g.Closed s strict) (h : 0 < D.n - X.n) : g.FrontStage s := by
  cases c with
  | unchanged => simp at h
  | stage here _ => exact here

/-- Every operation of the new chart of a closed start which inserts inputs
keeps every vector of the inserted inputs. -/
theorem Closed.shiftsFirst_of_pos {X D : Endpoint source} {g : Retention X D} {s : ℕ → ℕ}
    {strict : Bool} (c : g.Closed s strict) (h : 0 < D.n - X.n) :
    ∀ q ∈ D.path, q.instruction.ShiftsFirst (D.n - X.n) := by
  cases c with
  | unchanged => simp at h
  | stage _ pairs => exact pairs.shiftsFirst

end Retention

namespace Endpoint

private theorem adjust_path' (E : Endpoint source) {offset : ℕ → Space (E.n + E.k)}
    (small : Tendsto offset atTop (𝓝 0)) (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a)) :
    (E.adjustCoordinates offset small fixed ok).path = Position.append E E.path .adjust id id := by
  cases E
  rfl

private theorem move_ne_adjust'' {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    M.instruction ≠ .adjust := by
  cases M <;> intro h <;> cases h

/-- Across a correction the anchors move by a vanishing sequence at the same index. -/
theorem first_jump_small {U V : Endpoint source} {i : Instruction} (act : ActualStep U V i)
    (hi : i = .adjust) (g : U.Earlier V) {t : ℕ → ℕ} (ht : Tendsto t atTop atTop) (l : ℕ) :
    Tendsto (fun b => (if h : l < V.n then V.anchors.point (t b) (Fin.castAdd V.k ⟨l, h⟩) else 0) -
      (if h : l < U.n then U.anchors.point (U.indexAt V g (t b)) (Fin.castAdd U.k ⟨l, h⟩) else 0))
      atTop (𝓝 0) := by
  revert g
  cases act
  case adjust offset small fixed ok =>
    intro g
    obtain ⟨g', _, idx⟩ := Endpoint.at_last_step (adjust_path' U small fixed ok)
    have idx' : U.indexAt (U.adjustCoordinates offset small fixed ok) g = id := idx
    have anchorsE : (U.adjustCoordinates offset small fixed ok).anchors.point =
        fun a => U.anchors.point a + offset a := ok.choose_spec
    rw [idx', anchorsE]
    show Tendsto (fun b => (if h : l < U.n then (U.anchors.point (t b) + offset (t b)) (Fin.castAdd U.k ⟨l, h⟩)
      else 0) - (if h : l < U.n then U.anchors.point (id (t b)) (Fin.castAdd U.k ⟨l, h⟩) else 0)) atTop (𝓝 0)
    by_cases hl : l < U.n
    · simp only [dif_pos hl, Pi.add_apply, id, add_sub_cancel_left]
      exact (tendsto_pi_nhds.1 (small.comp ht)) _
    · simp only [dif_neg hl, sub_self]
      exact tendsto_const_nhds
  case move _ _ M _ _ => exact (move_ne_adjust'' M hi).elim
  all_goals cases hi

private theorem regime_at_eq' {U I E : Endpoint source} (eq : U = I) (hU : U.Earlier E)
    (h : I.Earlier E) {x : ℕ → Space (E.n + E.k)}
    (r : RegimeAt U.field.core (U.inputAt E hU ∘ x)) : RegimeAt I.field.core (I.inputAt E h ∘ x) := by
  subst eq
  exact r

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A chart whose operations keep every vector of the first `e` ordinary inputs
has a copy with these inputs moved by a vanishing sequence from its first chart
on, once the moved anchors of every stage are regimes. When the shift drops at
every correction by the move of the old anchors on these inputs, every later
correction of the copy leaves them. -/
theorem shift_copy (calculus : Packages.FormulaPacketClosure source) (I : Endpoint source) (e : ℕ)
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (σ : ℕ → ℕ → ℕ → ℝ)
    (small : ∀ i, Tendsto (fun a => σ 0 a i) atTop (𝓝 0))
    (keeps : ∀ q ∈ I.path, q.instruction.ShiftsFirst e)
    (still : ∀ j < I.instructions.length, I.instructions[j]? ≠ some .adjust → σ j = σ (j+1))
    (moves : ∀ j < I.instructions.length, Tendsto (fun a => firstShift (n := (I.atStep j).n)
      (k := (I.atStep j).k) e (fun l => σ j a l - σ (j+1) a l)) atTop (𝓝 0))
    (jumps : ∀ j < I.instructions.length, I.instructions[j]? = some .adjust → ∀ a l, l < e →
      σ j a l - σ (j+1) a l =
        (InputPlace.ordinary l).read ((I.atStep (j+1)).anchors.point
          ((I.atStep (j+1)).indexAt I (I.atStep_earlier (j+1)) (ρ a))) -
        (InputPlace.ordinary l).read ((I.atStep j).anchors.point
          ((I.atStep j).indexAt I (I.atStep_earlier j) (ρ a))))
    (regimes : ∀ j ≤ I.path.length, RegimeAt (I.atStep j).field.core
      (fun a => (I.atStep j).anchors.point ((I.atStep j).indexAt I (I.atStep_earlier j) (ρ a)) +
        firstShift e (σ j a))) :
    ∃ (I' : Endpoint source) (v : ℕ → ℕ), StrictMono v ∧ I.ShiftCopy e I' ∧
      I.FieldsAt I' (fun a => I.anchors.point (ρ (v a)) + firstShift e (σ I.path.length (v a))) (ρ ∘ v) ∧
      I'.StillAfter 2 (fun p : InputPlace => ∃ l < e, p = .ordinary l) := by
  have h : (I.atStep 0).Earlier I := I.atStep_earlier 0
  have len0 : (I.atStep 0).path.length = 0 := I.atStep_path_length (Nat.zero_le _)
  have root : (I.atStep 0).atStep 0 = I.atStep 0 := by
    have r := (I.atStep 0).atStep_length
    rwa [len0] at r
  have instr0 : (I.atStep 0).instructions = [] := by
    have l : (I.atStep 0).instructions.length = 0 := by
      simp only [Endpoint.instructions, List.length_map, len0]
    exact List.eq_nil_of_length_eq_zero l
  -- the first chart, selected and moved
  have hsel : StrictMono ((I.atStep 0).indexAt I h ∘ ρ) := (indexAt_strictMono h).comp hρ
  let sel0 := (I.atStep 0).indexAt I h ∘ ρ
  let R₁ := (I.atStep 0).selectAnchors sel0 hsel
  let offset : ℕ → Space (R₁.n + R₁.k) := fun a => firstShift e (σ 0 a)
  have osmall : Tendsto offset atTop (𝓝 0) := firstShift_tendsto e small
  have fixed : ∀ a i, offset a (Fin.natAdd R₁.n (R₁.oldFree i)) = 0 :=
    fun a i => firstShift_right _ _ _
  have ok : RegimeAt (R₁.slots 0).core (fun a => R₁.anchors.point a + offset a) :=
    regimes 0 (Nat.zero_le _)
  have points : ok.choose.point = fun a => (I.atStep 0).anchors.point (sel0 a) + firstShift e (σ 0 a) :=
    ok.choose_spec
  let R' := R₁.adjustCoordinates offset osmall fixed ok
  have start : (I.atStep 0).FieldsAt R'
      (fun a => (I.atStep 0).anchors.point ((I.atStep 0).indexAt I h (ρ a)) + firstShift e (σ 0 a))
      ((I.atStep 0).indexAt I h ∘ ρ) :=
    StageHistory.fieldsAt (I.atStep 0).history (R₁.history.adjust offset osmall fixed ok) rfl rfl _ _
      points rfl
  obtain ⟨h₁, in₁, _⟩ := Endpoint.at_last_step ((I.atStep 0).selectAnchors_path sel0 hsel)
  obtain ⟨h₂, in₂, _⟩ := Endpoint.at_last_step (adjust_path' R₁ osmall fixed ok)
  have instrR : R'.instructions = [.select, .adjust] := by
    rw [Endpoint.selectAdjust_instructions (I.atStep 0) sel0 hsel osmall fixed ok, instr0]
    rfl
  have lenR : R'.path.length = 2 := by
    have l := congrArg List.length instrR
    simpa [Endpoint.instructions] using l
  have keeps' : ∀ i ∈ I.instructions.drop (I.atStep 0).path.length, i.ShiftsFirst e := by
    intro i hi
    rw [len0, List.drop_zero] at hi
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
    exact keeps q hq
  have hdrop : I.instructions.drop (I.atStep 0).path.length = I.instructions := by
    rw [len0, List.drop_zero]
  have still' : ∀ j < (I.instructions.drop (I.atStep 0).path.length).length,
      (I.instructions.drop (I.atStep 0).path.length)[j]? ≠ some .adjust → σ j = σ (j+1) := by
    rw [hdrop]
    exact still
  have moves' : ∀ j < (I.instructions.drop (I.atStep 0).path.length).length,
      Tendsto (fun a => firstShift (n := (I.atStep ((I.atStep 0).path.length+j)).n)
        (k := (I.atStep ((I.atStep 0).path.length+j)).k) e (fun l => σ j a l - σ (j+1) a l)) atTop (𝓝 0) := by
    intro j hj
    rw [hdrop] at hj
    have hj0 : (I.atStep 0).path.length + j = j := by rw [len0, Nat.zero_add]
    rw [hj0]
    exact moves j hj
  have regimes' : ∀ j ≤ (I.instructions.drop (I.atStep 0).path.length).length,
      RegimeAt (I.atStep ((I.atStep 0).path.length+j)).field.core
        (fun a => (I.atStep ((I.atStep 0).path.length+j)).anchors.point
          ((I.atStep ((I.atStep 0).path.length+j)).indexAt I (I.atStep_earlier _) (ρ a)) +
            firstShift e (σ j a)) := by
    intro j hj
    rw [hdrop] at hj
    have hj0 : (I.atStep 0).path.length + j = j := by rw [len0, Nat.zero_add]
    rw [hj0]
    exact regimes j (by simpa only [Endpoint.instructions, List.length_map] using hj)
  have jumps' : ∀ j < (I.instructions.drop (I.atStep 0).path.length).length,
      (I.instructions.drop (I.atStep 0).path.length)[j]? = some .adjust → ∀ a l, l < e →
        σ j a l - σ (j+1) a l =
          (InputPlace.ordinary l).read ((I.atStep ((I.atStep 0).path.length+(j+1))).anchors.point
            ((I.atStep ((I.atStep 0).path.length+(j+1))).indexAt I (I.atStep_earlier _) (ρ a))) -
          (InputPlace.ordinary l).read ((I.atStep ((I.atStep 0).path.length+j)).anchors.point
            ((I.atStep ((I.atStep 0).path.length+j)).indexAt I (I.atStep_earlier _) (ρ a))) := by
    intro j hj adj
    rw [hdrop] at hj adj
    have hj0 : (I.atStep 0).path.length + j = j := by rw [len0, Nat.zero_add]
    have hj1 : (I.atStep 0).path.length + (j+1) = j+1 := by rw [len0, Nat.zero_add]
    rw [hj0, hj1]
    exact jumps j hj adj
  obtain ⟨I', g, v, hv, fields, list, _, _, stages, pairwise, stillR⟩ :=
    h.replay_shifted calculus e ρ hρ σ keeps' still' moves' jumps' regimes' start
  have lenT : (I.instructions.drop (I.atStep 0).path.length).length = I.path.length := by
    rw [hdrop]
    simp only [Endpoint.instructions, List.length_map]
  rw [lenT] at fields
  have instrI : I'.instructions = [.select, .adjust] ++ I.instructions := by
    rw [list, instrR, len0, List.drop_zero]
  have lenI : I'.path.length = I.path.length + 2 := by
    have l := congrArg List.length instrI
    simp only [Endpoint.instructions, List.length_map, List.length_append, List.length_cons,
      List.length_nil] at l
    omega
  have at0 : I'.atStep 0 = I.atStep 0 := by
    rw [g.atStep_le (Nat.zero_le _), (h₁.trans h₂).atStep_le (Nat.zero_le _), root]
  have at2 : I'.atStep 2 = R' := by
    have l := g.atStep_length
    rwa [lenR] at l
  have bound : ∀ j, j ≤ I.path.length → j ≤ (I.instructions.drop (I.atStep 0).path.length).length := by
    intro j hj
    rw [len0, List.drop_zero]
    simpa only [Endpoint.instructions, List.length_map] using hj
  refine ⟨I', v, hv, ⟨lenI, at0, instrI, ?_, ?_, ?_⟩, fields, ?_⟩
  · rw [at0, at2]
    refine ⟨h₁.trans h₂, ?_⟩
    rw [Endpoint.inputAt_trans h₁ h₂, in₁, in₂]
    rfl
  · intro j hj
    obtain ⟨s, hs, receipt, _⟩ := stages j (bound j hj)
    rw [len0, lenR, Nat.zero_add, Nat.add_comm 2 j] at receipt
    exact ⟨(I.atStep j).indexAt I (I.atStep_earlier j) ∘ ρ ∘ s, σ j ∘ s,
      ((indexAt_strictMono _).comp hρ).comp hs, receipt⟩
  · intro i j hij hj
    have p := pairwise i j hij (bound j hj)
    rw [len0, lenR, Nat.zero_add, Nat.zero_add, Nat.add_comm 2 i, Nat.add_comm 2 j] at p
    exact p
  · intro c hc read a p hp
    obtain ⟨l, hl, rfl⟩ := hp
    have hex : ∃ j, c = 2 + j := ⟨c - 2, by omega⟩
    obtain ⟨j, rfl⟩ := hex
    have readI : I.instructions[j]? = some .adjust := by
      rw [instrI, List.getElem?_append_right (by simp)] at read
      simpa using read
    have lt : j < I.instructions.length := by
      by_contra hge
      push_neg at hge
      rw [List.getElem?_eq_none hge] at readI
      cases readI
    have st := stillR j (by rw [hdrop]; exact lt) (by rw [hdrop]; exact readI) a l hl
    rw [lenR] at st
    have e := congrArg (fun U : Endpoint source => (InputPlace.ordinary l).read (U.anchors.point a))
      (show I'.atStep (2 + j + 1) = I'.atStep (2 + (j+1)) by rw [Nat.add_assoc])
    exact e.trans st

end Endpoint

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A calculation on a closed start which inserts inputs, whose free inputs
outside the retained ones are eventually read at the anchors of its start, has a
copy whose start is anchored at the readings of its final anchors: the first chart selected and corrected on the
inserted inputs, the start replayed on the moved anchors with the closed start
carried along, and the changes replayed at the readings. The copy reads the old
maps along a selection of the old hits, from the same physical start. Every
later correction of the start of the copy leaves the inserted ordinary inputs. -/
theorem Segment.front_slot_copy (calculus : Packages.FormulaPacketClosure source)
    {Z I E : Endpoint source} (S : Segment Z I E) (hits : S.Hits) (closed : S.retention.Closed S.clock)
    (he : 0 < I.n - Z.n)
    (freshKept : ∀ᶠ a in atTop, ∀ j : Fin I.k, (∀ i, S.retention.free i ≠ j) →
      I.inputAt E S.earlier (E.anchors.point a) (Fin.natAdd I.n j) =
        I.anchors.point (I.indexAt E S.earlier a) (Fin.natAdd I.n j)) :
    ∃ (I' E' : Endpoint source) (S' : Segment Z I' E') (τ : ℕ → ℕ),
      S.QuietCopy S' id τ ∧ I.ShiftCopy (I.n - Z.n) I' ∧
      I'.instructions = [.select, .adjust] ++ I.instructions ∧
      I'.StillAfter 2 (fun p : InputPlace => ∃ l < I.n - Z.n, p = .ordinary l) ∧
      S'.retention.Closed S'.clock ∧ S'.retention.FrontStage S'.clock ∧
      HEq S'.changes S.changes ∧ HEq S'.retention.free S.retention.free ∧
      (∃ (x : ℕ → Space (I.n+I.k)) (s : ℕ → ℕ), I.FieldsAt I' x s ∧
        s ∘ I'.indexAt E' S'.earlier = I.indexAt E S.earlier ∘ τ) ∧ S.ReplayGeometry S' ∧
      (∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j)))
            (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old)) ∧
      ∀ a, I'.inputAt E' S'.earlier (E'.anchors.point a) =
        I'.anchors.point (I'.indexAt E' S'.earlier a) := by
  have here : S.retention.FrontStage S.clock := closed.frontStage_of_pos he
  have passive := here.2.1
  have shifts : ∀ q ∈ I.path, q.instruction.ShiftsFirst (I.n - Z.n) := closed.shiftsFirst_of_pos he
  obtain ⟨t₀, ht₀, regimes₀⟩ := Endpoint.common_pullback_regimes E E.anchors
  have le : I.path.length ≤ E.path.length := S.earlier.length_le
  have regD : RegimeAt I.field.core (I.inputAt E S.earlier ∘ E.anchors.point ∘ t₀) :=
    Endpoint.regime_at_eq' S.earlier.atStep_length (E.atStep_earlier _) S.earlier (regimes₀ _ le)
  -- the retained inputs are read at the anchors along a tail of the hits
  have late : Tendsto (I.indexAt E S.earlier ∘ t₀) atTop atTop :=
    ((Endpoint.indexAt_strictMono S.earlier).comp ht₀).tendsto_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((late.eventually here.1.2.1).and (ht₀.tendsto_atTop.eventually freshKept))
  let u : ℕ → ℕ := fun b => b + N
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h _
  let t₁ := t₀ ∘ u
  have ht₁ : StrictMono t₁ := ht₀.comp hu
  have exactly : ∀ b, S.retention.project (I.inputAt E S.earlier (E.anchors.point (t₁ b))) =
      S.retention.project (I.anchors.point (I.indexAt E S.earlier (t₁ b))) := by
    intro b
    have e₁ := (hN (b + N) (Nat.le_add_left _ _)).1
    have e₂ := hits.exact_hit (t₁ b)
    exact e₂.trans e₁.symm
  have regD₁ : RegimeAt I.field.core (I.inputAt E S.earlier ∘ E.anchors.point ∘ t₁) := by
    obtain ⟨W, hW⟩ := regD
    exact ⟨reindex W u hu, congrArg (· ∘ u) hW⟩
  obtain ⟨drift, hdrift⟩ : ∃ d : ℕ → Space (I.n + I.k), d = fun b =>
      I.inputAt E S.earlier (E.anchors.point (t₁ b)) - I.anchors.point (I.indexAt E S.earlier (t₁ b)) :=
    ⟨_, rfl⟩
  have dsmall : Tendsto drift atTop (𝓝 0) := by
    rw [hdrift]
    exact Endpoint.readings_sub_anchors_tendsto S.earlier ht₁ regD₁
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℕ → ℝ, ∀ b i,
      ε b i = if h : i < I.n then drift b (Fin.castAdd I.k ⟨i, h⟩) else 0 :=
    ⟨fun b i => if h : i < I.n then drift b (Fin.castAdd I.k ⟨i, h⟩) else 0, fun _ _ => rfl⟩
  have εsmall : ∀ i, Tendsto (fun b => ε b i) atTop (𝓝 0) := by
    intro i
    by_cases h : i < I.n
    · simp only [hε, dif_pos h]
      exact (tendsto_pi_nhds.1 dsmall) _
    · simp only [hε, dif_neg h]
      exact tendsto_const_nhds
  -- the readings differ from the anchors only on the inserted inputs
  have support : ∀ b, firstShift (n := I.n) (k := I.k) (I.n - Z.n) (ε b) = drift b := by
    intro b
    funext l
    induction l using Fin.addCases with
    | left i =>
      rw [firstShift_left]
      split_ifs with hi
      · rw [hε, dif_pos i.isLt]
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin Z.n, S.retention.ordinary i' = i := by
          refine ⟨⟨i.val - (I.n - Z.n), by omega⟩, Fin.ext ?_⟩
          rw [passive.1]
          show I.n - Z.n + (i.val - (I.n - Z.n)) = i.val
          omega
        have c := congrFun (exactly b) (Fin.castAdd Z.k i')
        simp only [Retention.project, Fin.append_left, hi'] at c
        rw [hdrift]
        show 0 = I.inputAt E S.earlier (E.anchors.point (t₁ b)) (Fin.castAdd I.k i) -
          I.anchors.point (I.indexAt E S.earlier (t₁ b)) (Fin.castAdd I.k i)
        rw [c, sub_self]
    | right j =>
      rw [firstShift_right, hdrift]
      show 0 = I.inputAt E S.earlier (E.anchors.point (t₁ b)) (Fin.natAdd I.n j) -
        I.anchors.point (I.indexAt E S.earlier (t₁ b)) (Fin.natAdd I.n j)
      by_cases kept : ∃ i, S.retention.free i = j
      · obtain ⟨i, rfl⟩ := kept
        have c := congrFun (exactly b) (Fin.natAdd Z.n i)
        simp only [Retention.project, Fin.append_right] at c
        rw [c, sub_self]
      · push_neg at kept
        have h2 : I.inputAt E S.earlier (E.anchors.point (t₁ b)) (Fin.natAdd I.n j) =
            I.anchors.point (I.indexAt E S.earlier (t₁ b)) (Fin.natAdd I.n j) :=
          (hN (b + N) (Nat.le_add_left _ _)).2 j kept
        rw [h2, sub_self]
  -- the moved anchors of every stage of the start are regimes along one selection
  let ρ₁ := I.indexAt E S.earlier ∘ t₁
  have hρ₁ : StrictMono ρ₁ := (Endpoint.indexAt_strictMono S.earlier).comp ht₁
  -- the part of the move which each later correction of the start takes off
  classical
  let L := I.path.length
  let idx : ℕ → ℕ → ℕ := fun c b => (I.atStep c).indexAt I (I.atStep_earlier c) (ρ₁ b)
  let κ : ℕ → ℕ → ℕ → ℝ := fun c b l =>
    if I.instructions[c]? = some .adjust then
      (if h : l < (I.atStep (c+1)).n then (I.atStep (c+1)).anchors.point (idx (c+1) b)
        (Fin.castAdd _ ⟨l, h⟩) else 0) -
      (if h : l < (I.atStep c).n then (I.atStep c).anchors.point (idx c b) (Fin.castAdd _ ⟨l, h⟩) else 0)
    else 0
  let σ : ℕ → ℕ → ℕ → ℝ := fun j b l => ε b l + ∑ c ∈ Finset.Ico j L, κ c b l
  have κsmall : ∀ c < L, ∀ l, Tendsto (fun b => κ c b l) atTop (𝓝 0) := by
    intro c hc l
    by_cases adj : I.instructions[c]? = some .adjust
    · simp only [κ, if_pos adj]
      have act := I.each_actual c .adjust adj
      have g := Endpoint.EachStep.earlier I _ _ adj
      have tr : (I.atStep c).indexAt I (I.atStep_earlier c) =
          (I.atStep c).indexAt (I.atStep (c+1)) g ∘ (I.atStep (c+1)).indexAt I (I.atStep_earlier (c+1)) :=
        Endpoint.indexAt_trans g (I.atStep_earlier (c+1))
      have lim := Endpoint.first_jump_small act rfl g
        (((Endpoint.indexAt_strictMono (I.atStep_earlier (c+1))).comp hρ₁).tendsto_atTop) l
      simp only [idx, tr, Function.comp_apply]
      exact lim
    · simp only [κ, if_neg adj]
      exact tendsto_const_nhds
  have κzero : ∀ c, I.instructions[c]? ≠ some .adjust → κ c = 0 := by
    intro c hc
    funext b l
    simp only [κ, if_neg hc, Pi.zero_apply]
  have σstep : ∀ j < L, ∀ b l, σ j b l - σ (j+1) b l = κ j b l := by
    intro j hj b l
    simp only [σ]
    rw [Finset.sum_eq_sum_Ico_succ_bot hj]
    ring
  have σsmall : ∀ j l, Tendsto (fun b => σ j b l) atTop (𝓝 0) := by
    intro j l
    have sum : Tendsto (fun b => ∑ c ∈ Finset.Ico j L, κ c b l) atTop (𝓝 0) := by
      have t := tendsto_finset_sum (Finset.Ico j L) (fun c hc => κsmall c (Finset.mem_Ico.mp hc).2 l)
      simpa only [Finset.sum_const_zero] using t
    simpa only [zero_add] using (εsmall l).add sum
  have σlast : ∀ b, σ L b = ε b := by
    intro b
    funext l
    simp only [σ, Finset.Ico_self, Finset.sum_empty, add_zero]
  have lenI : I.instructions.length = L := by simp only [Endpoint.instructions, List.length_map, L]
  obtain ⟨s, hs, regimes⟩ := common_ordinary_shift_regimes (fun j => I.atStep j) I.path.length
    (fun j b => (I.atStep j).anchors.point ((I.atStep j).indexAt I (I.atStep_earlier j) (ρ₁ b)))
    (fun j b => firstShift (I.n - Z.n) (σ j b))
    (fun j _ => ⟨reindex (I.atStep j).anchors _ ((Endpoint.indexAt_strictMono _).comp hρ₁), rfl⟩)
    (fun j _ => firstShift_tendsto _ (σsmall j))
    (fun _ _ _ _ => firstShift_right _ _ _)
  obtain ⟨I', v, hv, sc, fieldsI₀, zeroI⟩ := Endpoint.shift_copy calculus I (I.n - Z.n) (ρ₁ ∘ s) (hρ₁.comp hs)
    (fun j b => σ j (s b)) (fun i => (σsmall 0 i).comp hs.tendsto_atTop) shifts
    (fun j hj hne => by
      funext b l
      have e := σstep j (by omega) (s b) l
      rw [κzero j hne] at e
      simp only [Pi.zero_apply] at e
      linarith)
    (fun j hj => by
      have lim : Tendsto (fun b => firstShift (n := (I.atStep j).n) (k := (I.atStep j).k) (I.n - Z.n)
          (κ j (s b))) atTop (𝓝 0) :=
        firstShift_tendsto _ (fun l => (κsmall j (by omega) l).comp hs.tendsto_atTop)
      refine lim.congr fun b => ?_
      congr 1
      funext l
      exact (σstep j (by omega) (s b) l).symm)
    (fun j hj adj b l _ => by
      rw [σstep j (by omega) (s b) l]
      simp only [κ, if_pos adj]
      rfl)
    regimes
  have fieldsI : I.FieldsAt I'
      (fun a => I.anchors.point ((ρ₁ ∘ s) (v a)) + firstShift (I.n - Z.n) ((ε ∘ s) (v a))) ((ρ₁ ∘ s) ∘ v) := by
    have eqσ : (fun a => I.anchors.point ((ρ₁ ∘ s) (v a)) + firstShift (I.n - Z.n) (σ I.path.length (s (v a)))) =
        (fun a => I.anchors.point ((ρ₁ ∘ s) (v a)) + firstShift (I.n - Z.n) ((ε ∘ s) (v a))) := by
      funext a
      rw [Function.comp_apply (f := ε), ← σlast]
    rw [← eqσ]
    exact fieldsI₀
  -- the start of the copy is anchored at the readings
  let t₂ := t₁ ∘ s ∘ v
  have ht₂ : StrictMono t₂ := ht₁.comp (hs.comp hv)
  have pointsEq : (fun a => I.anchors.point ((ρ₁ ∘ s) (v a)) + firstShift (I.n - Z.n) ((ε ∘ s) (v a))) =
      I.inputAt E S.earlier ∘ E.anchors.point ∘ t₂ := by
    funext a
    show I.anchors.point (I.indexAt E S.earlier (t₁ (s (v a)))) + firstShift (I.n - Z.n) (ε (s (v a))) =
      I.inputAt E S.earlier (E.anchors.point (t₁ (s (v a))))
    rw [support, hdrift]
    exact add_sub_cancel _ _
  have start₂ : I.FieldsAt I' (I.inputAt E S.earlier ∘ E.anchors.point ∘ t₂)
      (I.indexAt E S.earlier ∘ id ∘ t₂) := by
    rw [← pointsEq]
    exact fieldsI
  have regimes₂ : ∀ j ≤ E.path.length, RegimeAt (E.atStep j).field.core
      ((E.atStep j).inputAt E (E.atStep_earlier j) ∘ E.anchors.point ∘ t₂) := by
    intro j hj
    obtain ⟨W, hW⟩ := regimes₀ j hj
    exact ⟨reindex W (u ∘ s ∘ v) (hu.comp (hs.comp hv)), congrArg (· ∘ (u ∘ s ∘ v)) hW⟩
  obtain ⟨E', g, v', hv', sel, list, maps, tick, stages, pairwise⟩ :=
    S.earlier.replay_completed_on_regime_pairwise calculus E.anchors id t₂ ht₂ regimes₂ start₂
  -- the closed start carried to the copy
  have F₀I' : (I.atStep 0).Earlier I' := by
    rw [← sc.2.1]
    exact I'.atStep_earlier 0
  obtain ⟨g', hn, hf, ho, hsl⟩ := Retention.reanchor_right S.retention fieldsI.same (I.atStep_earlier 0) F₀I'
  have closed' : g'.Closed (S.clock ∘ ((ρ₁ ∘ s) ∘ v)) :=
    Retention.Closed.shift (τ := (ρ₁ ∘ s) ∘ v) (ε := (ε ∘ s) ∘ v) he closed rfl sc
      ((hρ₁.comp hs).comp hv) fieldsI hn hf ho hsl
  have front' : g'.FrontStage (S.clock ∘ ((ρ₁ ∘ s) ∘ v)) :=
    Retention.FrontStage.shift (τ := (ρ₁ ∘ s) ∘ v) (ε := (ε ∘ s) ∘ v) here sc rfl
      ((hρ₁.comp hs).comp hv) fieldsI hn hf ho hsl
  have instrI := sc.2.2.1
  obtain ⟨BI, HI, hI, _, _, _⟩ := fieldsI
  subst hI
  obtain ⟨BE, HE, hE, freeE, pointsE, indexE⟩ := sel
  subst hE
  have tail : E.instructions.drop I.path.length = S.changes.flatMap Change.instructions := by
    rw [← S.expands]
    have hl : I.path.length = I.instructions.length := by simp [Endpoint.instructions]
    rw [hl, List.drop_left]
  let S' : Segment Z HI.endpoint HE.endpoint :=
    { retention := g'
      clock := S.clock ∘ ((ρ₁ ∘ s) ∘ v)
      initial := closed'.starts
      earlier := g
      sameFlag := S.sameFlag
      sameFree := S.sameFree
      changes := S.changes
      expands := by
        rw [list, tail] }
  have mapEq := eq_of_heq maps
  have ho' : g'.ordinary = S.retention.ordinary := eq_of_heq ho
  have hf' : g'.free = S.retention.free := eq_of_heq hf
  have copy : S.QuietCopy S' id (t₂ ∘ v') := by
    refine ⟨Endpoint.selectedFields_self Z, ⟨BE, HE, rfl, freeE, pointsE, indexE⟩, ht₂.comp hv', rfl,
      rfl, rfl, rfl, HEq.rfl, ?_, ?_, maps, ?_, ?_, hn, hf, hsl⟩
    · funext a
      show S.clock (ρ₁ (s (v (HI.endpoint.indexAt HE.endpoint g a)))) =
        S.clock (I.indexAt E S.earlier (t₂ (v' a)))
      rw [tick]
      rfl
    · apply heq_of_eq
      funext x
      show g'.project (HI.endpoint.inputAt HE.endpoint g x) = S.retention.project (I.inputAt E S.earlier x)
      rw [mapEq]
      simp only [Retention.project, ho', hf']
      all_goals rfl
    · rw [Change.map_cast_rfl]
      exact Change.QuietlyExtends.refl _
    · apply heq_of_eq
      funext i
      change g'.position i = S.retention.position i
      unfold Retention.position
      rw [ho', hf']
      all_goals rfl
  have aligned : ∀ a, HI.endpoint.inputAt HE.endpoint g (HE.endpoint.anchors.point a) =
      HI.endpoint.anchors.point (HI.endpoint.indexAt HE.endpoint g a) :=
    fun a => (Endpoint.reading_of_fields S.earlier g start₂ ⟨BE, HE, rfl, freeE, pointsE, indexE⟩ maps a).symm
  have geo : S.ReplayGeometry S' :=
    ⟨fun a ha => by
      obtain ⟨s, _, receipt, _⟩ := stages a ha
      exact ⟨_, _, receipt⟩, pairwise⟩
  exact ⟨HI.endpoint, HE.endpoint, S', t₂ ∘ v', copy, sc, instrI, zeroI, closed', front', HEq.rfl, hf,
    ⟨_, _, start₂, by
      funext a
      show I.indexAt E S.earlier (t₂ (HI.endpoint.indexAt HE.endpoint g a)) =
        I.indexAt E S.earlier (t₂ (v' a))
      rw [tick]⟩, geo, stages, aligned⟩

/-- A selection and a correction in front store no name. -/
theorem Factors.named_front_select_adjust (M : ℕ) (ps : List Instruction) :
    Factors.named M ([.select, .adjust] ++ ps) = Factors.named M ps :=
  rfl

#print axioms firstShift_tendsto
#print axioms common_ordinary_shift_regimes
#print axioms Retention.ClosedPairs.shiftsFirst
#print axioms Endpoint.shift_copy
#print axioms Endpoint.first_jump_small
#print axioms Segment.front_slot_copy

end Hilbert16.CleanRoom
