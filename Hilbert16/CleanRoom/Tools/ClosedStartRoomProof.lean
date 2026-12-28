import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BoundedCoarseReduction
import Hilbert16.CleanRoom.Tools.ClosedBoundedRequest
import Hilbert16.CleanRoom.Tools.ClosedFrontCore
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStartCutPositions
import Hilbert16.CleanRoom.Tools.FrontRecordsCopyRoom
import Hilbert16.CleanRoom.Tools.FrontRecordsSlotCopy
import Hilbert16.CleanRoom.Tools.MovedAnchorsAdmitted
import Hilbert16.CleanRoom.Tools.MovedCutsKept
import Hilbert16.CleanRoom.Tools.PlaceShiftedReplay
import Hilbert16.CleanRoom.Tools.QuietAnchorReading
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The room of closed starts at moved anchors

Every closed start keeps, at every stage of its new chart and along every
selection of the anchors of the new chart read at the stage, the anchors moved
by a vanishing amount on the inserted ordinary inputs and on the free inputs
which it adds. The stages are walked along the pairing. Outside the front run the
retained free inputs of the moved anchors lie in the free room of the old stage
paired so far: they are those of the anchors, which only quiet selections, stores
and cuts separate from the next pair, whose stage comparison hits the old anchors.
A quiet cut keeps the moved anchors by its record, a paired cut by its record and
the old cut, and every other operation keeps them by itself.
Source: `04-calculus.tex:675–687,1107–1137`,
`05-elimination.tex:96–98,110–115,139–143,233–262,387–400,598–605,624–626`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Free inputs read across a cast of the free count. -/
theorem readFree_congr' {N K N' K' : ℕ} (hk : K = K') (x : Space (N + K)) (y : Space (N' + K'))
    (h : ∀ j : Fin K', x (Fin.natAdd N (Fin.cast hk.symm j)) = y (Fin.natAdd N' j)) :
    readFree x = readFree y := by
  subst hk
  exact readFree_congr x y h

namespace Endpoint

/-- Beyond the end of the history the stage is the chart. -/
theorem atStep_of_ge (E : Endpoint source) {j : ℕ} (h : E.path.length ≤ j) : E.atStep j = E := by
  unfold atStep
  rw [List.getElem?_eq_none h]
  rfl

/-- The free count of a stage. -/
theorem atStep_k (E : Endpoint source) (j : ℕ) : (E.atStep j).k = E.k := by
  obtain ⟨hk, _⟩ := (E.atStep_earlier j).oldFree
  exact hk

/-- The anchors at the end, read at the last stage. -/
theorem end_read (D : Endpoint source) (h : (D.atStep D.path.length).Earlier D) (a : ℕ) :
    readFree ((D.atStep D.path.length).anchors.point ((D.atStep D.path.length).indexAt D h a)) =
      readFree (D.anchors.point a) := by
  have e := D.atStep_length
  generalize D.atStep D.path.length = E at h e
  subst e
  rw [Endpoint.indexAt_self_RetestFreeCorrectionCase]
  rfl

/-- A quiet operation which moves no anchor keeps the free inputs of the tracked
anchors. -/
theorem quiet_step_read (D : Endpoint source) {j : ℕ} (hj : j < D.path.length)
    (keeps : D.path[j].instruction.keepsInputs) (noAdjust : D.path[j].instruction ≠ .adjust) (a : ℕ) :
    readFree ((D.atStep j).anchors.point ((D.atStep j).indexAt D (D.atStep_earlier j) a)) =
      readFree ((D.atStep (j+1)).anchors.point ((D.atStep (j+1)).indexAt D (D.atStep_earlier (j+1)) a)) := by
  have h : (D.atStep j).Earlier (D.atStep (j+1)) := D.atStep_mono (Nat.le_succ j) hj
  have tr := indexAt_trans h (D.atStep_earlier (j+1))
  have e : (D.atStep j).indexAt D (D.atStep_earlier j) a =
      (D.atStep j).indexAt (D.atStep (j+1)) h ((D.atStep (j+1)).indexAt D (D.atStep_earlier (j+1)) a) :=
    congrFun tr a
  rw [e]
  have drop : (D.atStep (j+1)).instructions.drop (D.atStep j).instructions.length =
      [D.path[j].instruction] := by
    have hjI : j < D.instructions.length := by
      simp only [instructions, List.length_map]
      exact hj
    rw [D.atStep_instructions (Nat.succ_le_of_lt hj), D.atStep_instructions hj.le,
      List.take_succ_eq_append_getElem hjI, List.drop_left]
    simp [instructions]
  have quiet : ∀ i ∈ (D.atStep (j+1)).instructions.drop (D.atStep j).instructions.length, i.keepsInputs := by
    rw [drop]
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact keeps
  have noAdj : Instruction.adjust ∉ (D.atStep (j+1)).instructions.drop (D.atStep j).instructions.length := by
    rw [drop]
    intro hi
    exact noAdjust (List.mem_singleton.mp hi).symm
  rw [← Earlier.anchors_of_quiet h quiet noAdj]
  obtain ⟨hk, free⟩ := inputAt_free h
  exact readFree_congr' hk _ _ fun j' => free _ j'

end Endpoint

/-- After a cut, the free inputs of the new chart lie in the cut room. -/
private theorem narrow_free_room' {V₀ V₁ : Endpoint source} {i : Instruction} (step : ActualStep V₀ V₁ i)
    {U : Set (Space V₀.n)} {W : Set (Space V₀.k)} (eq : i = .narrow U W) :
    ∃ hk : V₁.k = V₀.k, ∀ z ∈ V₁.field.core.realDomain,
      (fun j => z (Fin.natAdd V₁.n (Fin.cast hk.symm j))) ∈ W := by
  cases step with
  | narrow E U' W' cut points =>
    obtain ⟨_, _, _, w⟩ := Instruction.narrow.inj eq
    rw [← eq_of_heq w]
    exact ⟨rfl, fun z hz => hz.2⟩
  | move _ M ok points =>
    rcases V₀ with ⟨Tag, M₀, K, N, d, G, c, Y, B, H⟩
    cases M <;> simp [Move.instruction] at eq
  | absorb | solve | adjust | select => contradiction

/-- After a cut, the free room of the new chart lies in the cut. -/
theorem narrow_free_subset {V₀ V₁ : Endpoint source} {i : Instruction} (step : ActualStep V₀ V₁ i)
    {U : Set (Space V₀.n)} {W : Set (Space V₀.k)} (eq : i = .narrow U W) :
    ∃ hk : V₁.k = V₀.k, ∀ v ∈ V₁.field.core.freeDomain, (fun j => v (Fin.cast hk.symm j)) ∈ W := by
  obtain ⟨hk, room⟩ := narrow_free_room' step eq
  refine ⟨hk, fun v hv => ?_⟩
  have hz : (Fin.append V₁.b v : Space (V₁.n + V₁.k)) ∈ V₁.field.core.realDomain :=
    (V₁.field.core.real_domain_product _).mpr
      ⟨by simpa [RealPacketField.ordinaryInput] using V₁.field.core.ordinary_contains,
        by simpa [RealPacketField.freeInput] using hv⟩
  have h := room _ hz
  simpa only [Fin.append_right] using h


namespace Retention

variable {X D : Endpoint source}

/-- The position in the new chart of a retained free input of the old chart. -/
def freePos (p : Retention X D) (l : ℕ) : ℕ := if h : l < X.k then (p.free ⟨l, h⟩).val else 0

/-- The retained free inputs of a reading, at the free inputs of a chart. -/
def oldRead (p : Retention X D) (E : Endpoint source) (f : ℕ → ℝ) : Space E.k :=
  fun l => f (p.freePos l.val)

/-- The retained free inputs of a reading lie in the free room of the chart. -/
def OldRoom (p : Retention X D) (E : Endpoint source) (f : ℕ → ℝ) : Prop :=
  p.oldRead E f ∈ E.field.core.freeDomain

/-- A comparison retaining the same positions reads the retained free inputs. -/
theorem freeInput_project_eq_oldRead (p : Retention X D) {E Y : Endpoint source} (g : Retention E Y)
    (hEk : E.k = X.k) (hYk : Y.k = D.k) (hf : HEq g.free p.free) (z : Space (Y.n + Y.k)) :
    E.field.freeInput (g.project z) = p.oldRead E (readFree z) := by
  funext l
  rw [freeInput_project]
  have hl : l.val < X.k := hEk ▸ l.isLt
  have e : (p.free ⟨l.val, hl⟩).val = (g.free l).val :=
    node_val_of_heq' hEk.symm hYk.symm hf l
  show Y.field.freeInput z (g.free l) = readFree z (p.freePos l.val)
  unfold freePos
  rw [dif_pos hl, e]
  show z (Fin.natAdd Y.n (g.free l)) =
    (if h : (g.free l).val < Y.k then z (Fin.natAdd Y.n ⟨(g.free l).val, h⟩) else 0)
  rw [dif_pos (g.free l).isLt]

/-- The retained free inputs lie in a free room once they lie in the next one. -/
theorem oldRoom_step (p : Retention X D) (f : ℕ → ℝ) (i : ℕ)
    (h : p.OldRoom (X.atStep (i+1)) f) : p.OldRoom (X.atStep i) f := by
  by_cases hi : i + 1 ≤ X.path.length
  · obtain ⟨_, sub⟩ := (X.atStep_mono (Nat.le_succ i) hi).free_subset
    exact sub _ h
  · have e1 : X.atStep (i+1) = X := X.atStep_of_ge (by omega)
    have e0 : X.atStep i = X := X.atStep_of_ge (by omega)
    rw [e1] at h
    rw [e0]
    exact h

/-- After the first `j` new operations, `i` old ones are paired, and the rest of
the pairing goes on, in front while none is. -/
def Cons (p : Retention X D) (s : ℕ → ℕ) (i j : ℕ) : Prop :=
  i ≤ X.path.length ∧ ClosedPairs p s (decide (i = 0)) true (X.path.drop i) (D.path.drop j)

set_option backward.isDefEq.respectTransparency false in
/-- One new operation of the pairing: quiet, a correction in front, or paired
with the next old one. -/
theorem Cons.walk {p : Retention X D} {s : ℕ → ℕ} {i j : ℕ} (h : p.Cons s i j) (hj : j < D.path.length) :
    (QuietCut D.path[j] ∧ p.quietWithNames D.path[j].instruction ∧ p.Cons s i (j+1)) ∨
    (i = 0 ∧ D.path[j].instruction = .adjust ∧ p.Cons s 0 (j+1)) ∨
    (∃ (hi : i < X.path.length) (g : Retention X.path[i].before D.path[j].before) (t : ℕ → ℕ),
      g.Closed t ∧ p.StepVia s X.path[i] D.path[j] g t ∧ p.Cons s (i+1) (j+1)) := by
  obtain ⟨hle, pairs⟩ := h
  rw [List.drop_eq_getElem_cons hj] at pairs
  generalize hxs : X.path.drop i = xs at pairs
  generalize hf : decide (i = 0) = f at pairs
  cases pairs with
  | @quiet _ _ _ _ _ _ _ _ _ _ r _ extra placed rest =>
    refine .inl ⟨r, extra, hle, ?_⟩
    rw [hxs, hf]
    exact rest
  | frontAdjust correction rest =>
    have i0 : i = 0 := by simpa using hf
    subst i0
    exact .inr (.inl ⟨rfl, correction, Nat.zero_le _, by rw [hxs]; exact rest⟩)
  | @pair _ _ _ _ _ _ _ x y xs' ys' g t cl rm o nw st nm rest =>
    have hi : i < X.path.length := by
      by_contra hh
      rw [List.drop_eq_nil_of_le (by omega)] at hxs
      cases hxs
    rw [List.drop_eq_getElem_cons hi] at hxs
    obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
    have e : decide (i + 1 = 0) = false := by simp
    exact .inr (.inr ⟨hi, g, t, cl, st, hi, by rw [e]; exact rest⟩)

/-- Every stage of the new chart is reached by the pairing. -/
theorem Cons.exists {p : Retention X D} {s : ℕ → ℕ} (pairs : ClosedPairs p s true true X.path D.path) :
    ∀ j ≤ D.path.length, ∃ i, p.Cons s i j := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨0, Nat.zero_le _, by simpa using pairs⟩
  | succ j ih =>
    intro hj
    obtain ⟨i, hi⟩ := ih (by omega)
    rcases hi.walk (by omega) with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, h⟩
    · exact ⟨i, h⟩
    · exact ⟨0, h⟩
    · exact ⟨i+1, h⟩

/-- The condition on the moved anchors at a stage: outside the front run their
retained free inputs lie in the free room of the old stage paired so far. -/
def stageRet (p : Retention X D) (s : ℕ → ℕ) (j : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i, p.Cons s i j → 0 < i → p.OldRoom (X.atStep i) f

theorem stageRet_shrink {p : Retention X D} {s : ℕ → ℕ} (j : ℕ) (f : ℕ → ℝ)
    (h : p.stageRet s (j+1) f) : p.stageRet s j f := by
  intro i hi hpos
  by_cases hj : j < D.path.length
  · rcases hi.walk hj with ⟨_, _, h'⟩ | ⟨h0, _, _⟩ | ⟨_, _, _, _, _, h'⟩
    · exact h i h' hpos
    · omega
    · exact p.oldRoom_step f i (h (i+1) h' (Nat.succ_pos i))
  · have e : D.path.drop (j+1) = D.path.drop j := by
      rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega)]
    refine h i ⟨hi.1, ?_⟩ hpos
    rw [e]
    exact hi.2

/-- The anchors of the stage at the tracked index, compared at an old stage:
their retained free inputs lie in its free room. -/
theorem hits_room (p : Retention X D) {N₁ N₂ : ℕ} {x : Position source N₁} {y : Position source N₂}
    {E Y : Endpoint source} (xb : x.before = E) (yb : y.before = Y) {g : Retention x.before y.before}
    {t : ℕ → ℕ} (same : g.SameStage t) (hEk : E.k = X.k) (hYk : Y.k = D.k) (hf : HEq g.free p.free) :
    ∀ᶠ a in atTop, p.OldRoom E (readFree (Y.anchors.point a)) := by
  obtain ⟨xbf, xi, xin, xidx⟩ := x
  obtain ⟨ybf, yi, yin, yidx⟩ := y
  change xbf = E at xb
  change ybf = Y at yb
  subst xb yb
  filter_upwards [same.2.1] with a ha
  unfold OldRoom
  rw [← p.freeInput_project_eq_oldRead g hEk hYk hf, ha]
  exact ((xbf.field.core.real_domain_product _).mp (xbf.anchors.admissible _)).2

/-- Outside the front run the tracked anchors of every stage have their retained
free inputs in the free room of the old stage paired so far. -/
theorem Cons.retained {p : Retention X D} {s : ℕ → ℕ} (here : p.SameStage s) (L : ℕ) :
    ∀ j, D.path.length - j ≤ L → j ≤ D.path.length → ∀ i, p.Cons s i j → 0 < i →
      ∀ c : ℕ → ℕ, StrictMono c → ∀ᶠ a in atTop,
        p.OldRoom (X.atStep i) (readFree ((D.atStep j).anchors.point
          ((D.atStep j).indexAt D (D.atStep_earlier j) (c a)))) := by
  induction L with
  | zero =>
    intro j hL hj i hi hpos c hc
    have hjl : j = D.path.length := by omega
    subst hjl
    have hX : X.path.drop i = [] := by
      have h2 := hi.2
      rw [List.drop_eq_nil_of_le le_rfl] at h2
      exact h2.source_nil rfl
    have hiX : i = X.path.length := by
      have h1 := List.drop_eq_nil_iff.mp hX
      have h2 := hi.1
      omega
    have e : X.atStep i = X := X.atStep_of_ge (by omega)
    rw [e]
    have hitsD := hits_room p (x := ⟨X, .select, id, id⟩) (y := ⟨D, .select, id, id⟩) rfl rfl here
      rfl rfl HEq.rfl
    filter_upwards [hc.tendsto_atTop.eventually hitsD] with a ha
    rw [D.end_read]
    exact ha
  | succ L ih =>
    intro j hL hj i hi hpos c hc
    by_cases hjl : j < D.path.length
    · rcases hi.walk hjl with ⟨_, extra, hnext⟩ | ⟨h0, _, _⟩ | ⟨hiX, g, t, _, st, _⟩
      · have rest := ih (j+1) (by omega) hjl i hnext hpos c hc
        have q := extra.1
        have keeps : D.path[j].instruction.keepsInputs := by
          revert q
          cases D.path[j].instruction <;> simp [Retention.quiet, Instruction.keepsInputs]
        have noAdj : D.path[j].instruction ≠ .adjust := by
          intro e
          rw [e] at q
          exact q
        filter_upwards [rest] with a ha
        rw [D.quiet_step_read hjl keeps noAdj]
        exact ha
      · omega
      · have hitsJ := hits_room p (X.path_before hiX) (D.path_before hjl) st.1 (X.atStep_k i)
          (D.atStep_k j) st.2.1.2.1
        exact ((Endpoint.indexAt_strictMono (D.atStep_earlier j)).comp hc).tendsto_atTop.eventually hitsJ
    · have hjl' : j = D.path.length := by omega
      exact ih j (by omega) hj i hi hpos c hc

/-- A move vanishing on the retained free inputs leaves their reading. -/
theorem oldRead_moved (p : Retention X D) (E : Endpoint source) (hE : E.k = X.k) {N K : ℕ} (hK : K = D.k)
    (x : Space (N + K)) (e : ℕ) (ε : ℕ → ℝ) (zero : ∀ l, l ∉ p.freshFree → ε (e + l) = 0) :
    p.oldRead E (readFree (x + placeShift e ε)) = p.oldRead E (readFree x) := by
  funext l
  have hl : l.val < X.k := hE ▸ l.isLt
  have hv : (p.free ⟨l.val, hl⟩).val < K := hK ▸ (p.free ⟨l.val, hl⟩).isLt
  have z : ε (e + (p.free ⟨l.val, hl⟩).val) = 0 :=
    zero _ fun h => (show ∀ i, (p.free i).val ≠ (p.free ⟨l.val, hl⟩).val from h) ⟨l.val, hl⟩ rfl
  show readFree (x + placeShift e ε) (p.freePos l.val) = readFree x (p.freePos l.val)
  unfold freePos
  rw [dif_pos hl]
  show (if h : (p.free ⟨l.val, hl⟩).val < K then (x + placeShift e ε : Space (N + K)) (Fin.natAdd N ⟨_, h⟩) else 0) =
    (if h : (p.free ⟨l.val, hl⟩).val < K then x (Fin.natAdd N ⟨_, h⟩) else 0)
  rw [dif_pos hv, dif_pos hv]
  simp only [Pi.add_apply, placeShift_right, Fin.val_mk, z, add_zero]

/-- A cut keeps the moved anchors at the chart before its position, so at the
stage there. -/
theorem cutKeeps_before {N : ℕ} (y : Position source N) {E : Endpoint source} (hb : y.before = E)
    {ret : (ℕ → ℝ) → Prop}
    (h : ∀ (Uc : Set (Space y.before.n)) (Wc : Set (Space y.before.k)),
      y.instruction = .narrow Uc Wc → y.before.CutKeeps Wc ret)
    (Uc : Set (Space E.n)) (Wc : Set (Space E.k)) (hy : y.instruction = .narrow Uc Wc) :
    E.CutKeeps Wc ret := by
  subst hb
  exact h Uc Wc hy

set_option backward.isDefEq.respectTransparency false in
/-- A paired cut keeps the moved anchors whose retained free inputs lie in the
free room of the old chart after the old cut. -/
theorem pair_keeps (p : Retention X D) {N₁ N₂ : ℕ} {x : Position source N₁} {y : Position source N₂}
    {V₀ V₁ : Endpoint source} (xb : x.before = V₀) (step : ActualStep V₀ V₁ x.instruction)
    {g : Retention x.before y.before} (hEk : V₀.k = X.k) (hYk : y.before.k = D.k) (hf : HEq g.free p.free)
    (gstep : g.step x.instruction y.instruction) (cut : g.CutTube x.instruction y.instruction)
    (ret : (ℕ → ℝ) → Prop) (reads : ∀ f, ret f → p.OldRoom V₁ f)
    (sub : ∀ f, p.OldRoom V₁ f → p.OldRoom V₀ f)
    (Uy : Set (Space y.before.n)) (Wy : Set (Space y.before.k)) (hy : y.instruction = .narrow Uy Wy) :
    y.before.CutKeeps Wy ret := by
  obtain ⟨Ux, Wx, hx⟩ := step_narrow_left gstep hy
  rw [hx, hy] at cut
  have hEk' : x.before.k = X.k := by rw [xb]; exact hEk
  refine Endpoint.cutTube_keeps cut ret fun z hz => ?_
  rw [p.freeInput_project_eq_oldRead g hEk' hYk hf z]
  obtain ⟨xbf, xi, xin, xidx⟩ := x
  change xbf = V₀ at xb
  subst xb
  have r1 := reads _ hz
  obtain ⟨hk, room⟩ := narrow_free_subset step hx
  exact ⟨sub _ r1, room _ r1⟩

/-- Every cut of the new chart of a closed pairing keeps the moved anchors which
satisfy the condition after it. -/
theorem stage_cuts {p : Retention X D} {s : ℕ → ℕ} (pairs : ClosedPairs p s true true X.path D.path) :
    ∀ j < D.path.length, ∀ (Uc : Set (Space (D.atStep j).n)) (Wc : Set (Space (D.atStep j).k)),
      D.instructions[j]? = some (.narrow Uc Wc) → (D.atStep j).CutKeeps Wc (p.stageRet s (j+1)) := by
  intro j hj Uc Wc hi
  have hy : D.path[j].instruction = .narrow Uc Wc := by
    rw [D.instructions_get hj] at hi
    exact Option.some.inj hi
  obtain ⟨i, hc⟩ := Cons.exists pairs j hj.le
  rcases hc.walk hj with ⟨record, _, _⟩ | ⟨_, hadj, _⟩ | ⟨hiX, g, t, _, st, hnext⟩
  · exact cutKeeps_before D.path[j] (D.path_before hj)
      (fun Uc' Wc' hy' => Endpoint.quietCut_keeps record hy' _) Uc Wc hy
  · rw [hadj] at hy
    cases hy
  · have act := X.each_actual i X.path[i].instruction (X.instructions_get hiX)
    have hYk : D.path[j].before.k = D.k := by rw [D.path_before hj]; exact D.atStep_k j
    exact cutKeeps_before D.path[j] (D.path_before hj)
      (fun Uc' Wc' hy' => pair_keeps p (X.path_before hiX) act (X.atStep_k i) hYk st.2.1.2.1 st.2.2.1
        st.2.2.2.2.2.2.2 (p.stageRet s (j+1)) (fun f h => h (i+1) hnext (Nat.succ_pos i))
        (fun f h => p.oldRoom_step f i h) Uc' Wc' hy') Uc Wc hy

end Retention

namespace InductionCases

/-- Every closed start keeps, at every stage of its new chart and along every
selection of the anchors there, the anchors moved by a vanishing amount on the
inserted ordinary inputs and on the free inputs which it adds. -/
theorem closedStartRoom : ClosedStartRoom source := by
  intro X D p s closed
  cases closed with
  | unchanged X =>
    intro j _ c _ ε _ zero
    have hz : ∀ a, placeShift (n := (X.atStep j).n) (k := (X.atStep j).k) (X.n - X.n) (ε a) = 0 := by
      intro a
      funext l
      induction l using Fin.addCases with
      | left i => simp
      | right l =>
        rw [placeShift_right, Pi.zero_apply]
        apply zero
        intro h
        have hl : l.val < X.k := lt_of_lt_of_eq l.isLt (X.atStep_k j)
        exact (show ∀ i, ((Retention.identity X).free i).val ≠ l.val from h) ⟨l.val, hl⟩ rfl
    refine Eventually.of_forall fun a => ?_
    rw [hz a, add_zero]
    exact (X.atStep j).anchors.admissible _
  | stage here pairs =>
    intro j hj c hc ε small zero
    have adm := Endpoint.AdmitsMoves.atStep D (fun j => p.stageRet s j)
      (fun j f h => Retention.stageRet_shrink j f h) (Retention.stage_cuts pairs) j hj
    have hc' : StrictMono ((D.atStep j).indexAt D (D.atStep_earlier j) ∘ c) :=
      (Endpoint.indexAt_strictMono (D.atStep_earlier j)).comp hc
    refine adm _ hc' (fun a => placeShift (D.n - X.n) (ε a)) (placeShift_tendsto _ small) (fun a i => ?_) ?_
    · rw [placeShift_right]
      apply zero
      obtain ⟨hk, same⟩ := (D.atStep_earlier j).oldFree
      intro h
      exact (show ∀ i', (p.free i').val ≠ ((D.atStep j).oldFree i).val from h) (X.oldFree i)
        (by rw [p.oldFree i, ← same i, Fin.coe_cast])
    · have all : ∀ᶠ a in atTop, ∀ i : Fin (X.path.length + 1), p.Cons s i.val j → 0 < i.val →
          p.OldRoom (X.atStep i.val) (readFree ((D.atStep j).anchors.point
            ((D.atStep j).indexAt D (D.atStep_earlier j) (c a)))) := by
        refine eventually_all.2 fun i => ?_
        by_cases h : p.Cons s i.val j ∧ 0 < i.val
        · filter_upwards [Retention.Cons.retained here.1 D.path.length j (by omega) hj i.val h.1 h.2 c hc]
            with a ha _ _
          exact ha
        · exact Eventually.of_forall fun a h1 h2 => absurd ⟨h1, h2⟩ h
      filter_upwards [all] with a ha
      intro i hi hpos
      have r := ha ⟨i, Nat.lt_succ_of_le hi.1⟩ hi hpos
      show p.oldRead (X.atStep i) (readFree ((D.atStep j).anchors.point
        ((D.atStep j).indexAt D (D.atStep_earlier j) (c a)) + placeShift (D.n - X.n) (ε a))) ∈
          (X.atStep i).field.core.freeDomain
      rw [p.oldRead_moved (X.atStep i) (X.atStep_k i) (D.atStep_k j) _ _ _ (zero a)]
      exact r

/-- The front copy which moves all records of a bounded lift. -/
theorem frontRecordsCopy {origin : RootCertificate P A} (fixed : ClosedResidualsFixed origin.prepared) :
    FrontRecordsCopy origin :=
  frontRecordsCopy_of_room fixed closedStartRoom

end InductionCases

#print axioms Retention.Cons.retained
#print axioms Retention.stage_cuts
#print axioms InductionCases.closedStartRoom
#print axioms InductionCases.frontRecordsCopy

end Hilbert16.CleanRoom
