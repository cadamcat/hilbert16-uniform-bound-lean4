import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.BlockRoom
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CoarseBlockClauses
import Hilbert16.CleanRoom.Tools.CutThicknessList
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.LateAddedAlong
import Hilbert16.CleanRoom.Tools.LateBefore
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestsStagesFull
import Hilbert16.CleanRoom.Tools.RetestsStagesPrefix
import Hilbert16.CleanRoom.Tools.ShiftedClosedStart
import Hilbert16.CleanRoom.Tools.StageAddedInputs
/-! # Inputs held still by the old chart, read along a closed start

Let the old chart of a closed start open with a selection and a correction,
and hold some of its inputs still from its third stage on. Along the end
indices of the new chart, these inputs are held at their values at every stage
of the new chart after which every correction is late. Nothing late stands
before the partner of the correction in front, so such a stage lies after it;
up to the next pair only quiet selections and cuts follow, which carry every
input; the stage comparison of that pair, its clock read along the end indices,
and the first comparison carry the inputs to the old chart, where they are held
still to its end.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:41–44,84–98,383–401,636–656`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An operation of a front run is not late. -/
theorem Instruction.Front.not_late {i : Instruction} (h : i.Front) : ¬ i.Late := fun l => l.1 h

/-- A step maps a late operation only from a late operation. -/
theorem Retention.step.late_left {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (h : g.step i j) (hj : j.Late) : i.Late := by
  rcases h with ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun h => h, fun h => Instruction.noConfusion h⟩
    | exact hj
    | exact absurd trivial hj.1

/-- The projection read at a retained ordinary input. -/
theorem Retention.project_castAdd {E D : Endpoint source} (p : Retention E D) (z : Space (D.n+D.k))
    (i : Fin E.n) : p.project z (Fin.castAdd E.k i) = z (Fin.castAdd D.k (p.ordinary i)) := by
  simp [Retention.project]

/-- The projection read at a retained free input. -/
theorem Retention.project_natAdd {E D : Endpoint source} (p : Retention E D) (z : Space (D.n+D.k))
    (i : Fin E.k) : p.project z (Fin.natAdd E.n i) = z (Fin.natAdd D.n (p.free i)) := by
  simp [Retention.project]

/-- A closed pairing pairs its first old operation after a run of quiet
operations and front corrections. -/
theorem Retention.ClosedPairs.head_split {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last strict : Bool} :
    ∀ {front : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    Retention.ClosedPairs p s front last xs ys strict →
    ∀ {x : Position source (X.n+X.k)} {rest : List (Position source (X.n+X.k))}, xs = x :: rest →
    ∃ (ys₀ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (ys' : List (Position source (D.n+D.k))) (g : Retention x.before y.before) (t : ℕ → ℕ),
      ys = ys₀ ++ y :: ys' ∧ (∀ z ∈ ys₀, p.quietWithNames z.instruction ∨ z.instruction = .adjust) ∧
      p.StepVia s x y g t ∧ Retention.ClosedPairs p s false last rest ys' strict
  | _, _, _, .nil, _, _, h => by cases h
  | _, _, _, .pair g t _ _ _ _ step _ rest, _, _, h => by
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact ⟨[], _, _, g, t, rfl, by simp, step, rest⟩
  | _, _, _, .quiet extra _ rest, _, _, h => by
    obtain ⟨ys₀, y, ys', g, t, eq, q, step, r⟩ := rest.head_split h
    refine ⟨_ :: ys₀, y, ys', g, t, by rw [eq]; rfl, fun z hz => ?_, step, r⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl extra
    · exact q z hz
  | _, _, _, .frontAdjust correction rest, _, _, h => by
    obtain ⟨ys₀, y, ys', g, t, eq, q, step, r⟩ := rest.head_split h
    refine ⟨_ :: ys₀, y, ys', g, t, by rw [eq]; rfl, fun z hz => ?_, step, r⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr correction
    · exact q z hz

/-- After the first pair, from any position of the new path on, either every
operation is quiet, or a run of quiet operations leads to a pair. -/
theorem Retention.ClosedPairs.next_pair {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last strict : Bool} :
    ∀ {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))},
    Retention.ClosedPairs p s false last xs ys strict → ∀ c : ℕ,
    (∀ z ∈ ys.drop c, p.quietWithNames z.instruction) ∨
    ∃ (ys₁ : List (Position source (D.n+D.k))) (y : Position source (D.n+D.k))
      (ys₂ : List (Position source (D.n+D.k))) (x : Position source (X.n+X.k))
      (g : Retention x.before y.before) (t : ℕ → ℕ),
      ys.drop c = ys₁ ++ y :: ys₂ ∧ (∀ z ∈ ys₁, p.quietWithNames z.instruction) ∧ x ∈ xs ∧
        p.StepVia s x y g t
  | _, _, .nil, _ => Or.inl (by simp)
  | _, _, .pair g t _ _ _ _ step _ _, 0 =>
    Or.inr ⟨[], _, _, _, g, t, rfl, by simp, List.mem_cons_self .., step⟩
  | _, _, .pair _ _ _ _ _ _ _ _ rest, c+1 => by
    rcases rest.next_pair c with h | ⟨ys₁, y, ys₂, x, g, t, eq, q, hx, st⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨ys₁, y, ys₂, x, g, t, by simpa using eq, q, List.mem_cons_of_mem _ hx, st⟩
  | _, _, .quiet (y := y') extra _ rest, 0 => by
    rcases rest.next_pair 0 with h | ⟨ys₁, y, ys₂, x, g, t, eq, q, hx, st⟩
    · refine Or.inl fun z hz => ?_
      simp only [List.drop_zero, List.mem_cons] at hz h
      rcases hz with rfl | hz
      · exact extra
      · exact h z hz
    · refine Or.inr ⟨y' :: ys₁, y, ys₂, x, g, t, ?_, fun z hz => ?_, hx, st⟩
      · simp only [List.drop_zero] at eq ⊢
        rw [eq]
        rfl
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact extra
        · exact q z hz
  | _, _, .quiet _ _ rest, c+1 => by
    rcases rest.next_pair c with h | ⟨ys₁, y, ys₂, x, g, t, eq, q, hx, st⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨ys₁, y, ys₂, x, g, t, by simpa using eq, q, hx, st⟩

/-- Through a run of selections and product cuts every input passes. -/
theorem Endpoint.passesAll_front (E : Endpoint source) {c₀ : ℕ} :
    ∀ (d : ℕ) (hq : c₀ + d ≤ E.path.length),
    (∀ c, c₀ ≤ c → c < c₀ + d → ∃ i, E.instructions[c]? = some i ∧ i.Front) →
    (E.atStep (c₀+d)).n = (E.atStep c₀).n ∧
      (E.atStep c₀).PassesAdded (E.atStep (c₀+d)) (E.atStep_mono (Nat.le_add_right c₀ d) hq)
        (E.atStep c₀).n Set.univ
  | 0, _, _ => ⟨rfl, Endpoint.PassesAdded.refl _⟩
  | d+1, hq, front => by
    obtain ⟨hn, prev⟩ := Endpoint.passesAll_front E d (by omega) (fun c h₁ h₂ => front c h₁ (by omega))
    obtain ⟨i, hi, fi⟩ := front (c₀+d) (by omega) (by omega)
    have lt : c₀ + d < E.path.length := by omega
    have act := E.each_actual (c₀+d) i hi
    have step := act.passesAdded (E.atStep_mono (Nat.le_succ (c₀+d)) lt) (e := (E.atStep c₀).n)
      (fresh := Set.univ)
      (fun b' c' L' h => by subst h; exact absurd fi (by simp [Instruction.Front]))
      (fun h => by subst h; exact absurd fi (by simp [Instruction.Front]))
    have whole := prev.trans step (by rw [hn])
    exact ⟨(act.front_n fi).symm.trans hn, whole⟩

/-- Along the end indices of a closed start whose old chart opens with a
selection and a correction, the inputs which the old chart holds still from its
third stage on are held at their values at every stage of the new chart after
which every correction is late. -/
theorem Retention.Closed.still_along {X' J : Endpoint source} {q : Retention X' J} {t : ℕ → ℕ}
    (closed : q.Closed t) (quiet : q.NoQuietStores)
    (sel : X'.instructions[0]? = some .select) (adj : X'.instructions[1]? = some .adjust)
    {e : ℕ} {fresh : Set ℕ}
    (pass : ∀ c, 2 ≤ c → c ≤ X'.path.length → ∀ e', e' ≤ e → e' ≤ (X'.atStep c).n →
      (X'.atStep c).PassesAdded X' (X'.atStep_earlier c) e' fresh)
    {W₀ : Endpoint source} (h₀ : W₀.Earlier J)
    (late : ∀ c, W₀.path.length ≤ c → J.instructions[c]? = some .adjust → J.LateAt c) :
    ∀ᶠ c in atTop,
      (∀ (l : Fin W₀.n) (i : Fin X'.n), l.val = (q.ordinary i).val → i.val < e →
        J.anchors.point c (Fin.castAdd J.k (q.ordinary i)) =
          W₀.anchors.point (W₀.indexAt J h₀ c) (Fin.castAdd W₀.k l)) ∧
      (∀ (j : Fin W₀.k) (i : Fin X'.k), j.val = (q.free i).val → i.val ∈ fresh →
        J.anchors.point c (Fin.natAdd J.n (q.free i)) =
          W₀.anchors.point (W₀.indexAt J h₀ c) (Fin.natAdd W₀.n j)) := by
  obtain ⟨here, pairs⟩ := closed.frontStage_pairs
  have frontJ : ∀ y ∈ J.path, q.quietWithNames y.instruction → y.instruction.Front :=
    fun y hy hq => Retention.front_of_quiet hq (quiet y hy hq)
  -- the first two old operations
  have len2 : 2 ≤ X'.path.length := by
    have := (List.getElem?_eq_some_iff.mp adj).1
    simp only [Endpoint.instructions, List.length_map] at this
    omega
  obtain ⟨x₀, x₁, xs, hX⟩ : ∃ x₀ x₁ xs, X'.path = x₀ :: x₁ :: xs := by
    rcases hp : X'.path with _ | ⟨x₀, _ | ⟨x₁, xs⟩⟩
    · rw [hp] at len2
      simp at len2
    · rw [hp] at len2
      simp at len2
    · exact ⟨x₀, x₁, xs, rfl⟩
  have i₀ : x₀.instruction = .select := by
    simpa [Endpoint.instructions, hX] using sel
  have i₁ : x₁.instruction = .adjust := by
    simpa [Endpoint.instructions, hX] using adj
  rw [hX] at pairs
  obtain ⟨ys₀, y₀, ys', g₀, t₀, eqJ, q₀, st₀, rest₀⟩ := pairs.head_split rfl
  obtain ⟨ys₁, y₁, ys₂, g₁, t₁, eq', q₁, st₁, rest₁⟩ := rest₀.head_split rfl
  have hJ : J.path = (ys₀ ++ y₀ :: ys₁) ++ y₁ :: ys₂ := by
    rw [eqJ, eq']
    simp
  obtain ⟨P₁, hP₁⟩ : ∃ P, P = ys₀.length + 1 + ys₁.length := ⟨_, rfl⟩
  have lenPre : (ys₀ ++ y₀ :: ys₁).length = P₁ := by
    simp [hP₁]
    omega
  have yadj : y₁.instruction = .adjust := st₁.2.2.1.adjust_of_adjust i₁
  have atY₁ : J.path[P₁]? = some y₁ := by
    rw [hJ, ← lenPre, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have atP : J.instructions[P₁]? = some .adjust := by
    simp [Endpoint.instructions, List.getElem?_map, atY₁, yadj]
  -- nothing late stands before the partner of the correction in front
  have noLate : ∀ c' < P₁, ∀ i, J.instructions[c']? = some i → ¬ i.Late := by
    intro c' hc' i hi
    rw [Endpoint.instructions, List.getElem?_map, hJ, List.getElem?_append_left (by omega)] at hi
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hzm : z ∈ ys₀ ++ y₀ :: ys₁ := List.mem_of_getElem? hz
    have zJ : z ∈ J.path := by
      rw [hJ]
      exact List.mem_append_left _ hzm
    rcases List.mem_append.mp hzm with h0 | h1
    · rcases q₀ z h0 with qz | az
      · exact (frontJ z zJ qz).not_late
      · rw [az]
        exact fun l => l.2 rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · intro l
        have lx := st₀.2.2.1.late_left l
        rw [i₀] at lx
        exact lx.1 trivial
      · rcases q₁ z h2 with qz | az
        · exact (frontJ z zJ qz).not_late
        · rw [az]
          exact fun l => l.2 rfl
  have deep : P₁ < W₀.path.length := by
    by_contra hle
    push Not at hle
    obtain ⟨c', hc', i, hi, li⟩ := late P₁ hle atP
    exact noLate c' hc' i hi li
  have hJ₂ : J.path.drop (P₁ + 1) = ys₂ := by
    rw [hJ, ← lenPre, List.drop_append]
    simp
  have hW₀ : J.atStep W₀.path.length = W₀ := h₀.atStep_length
  have lenJ : W₀.path.length ≤ J.path.length := (Endpoint.Earlier.length_le h₀)
  -- a quiet run of the new path from the stage on
  have quietRun : ∀ (d : ℕ) (hd : W₀.path.length + d ≤ J.path.length),
      (∀ z ∈ (J.path.drop W₀.path.length).take d, q.quietWithNames z.instruction) →
      (J.atStep (W₀.path.length + d)).n = (J.atStep W₀.path.length).n ∧
        (J.atStep W₀.path.length).PassesAdded (J.atStep (W₀.path.length + d))
          (J.atStep_mono (Nat.le_add_right _ d) hd) (J.atStep W₀.path.length).n Set.univ := by
    intro d hd qd
    exact J.passesAll_front (c₀ := W₀.path.length) d hd (fun c h₁ h₂ => by
      have hc : c < J.path.length := by omega
      have get : J.path[c]? = some J.path[c] := List.getElem?_eq_getElem hc
      have mem : J.path[c] ∈ (J.path.drop W₀.path.length).take d := by
        apply List.mem_of_getElem? (i := c - W₀.path.length)
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h₁, get]
      refine ⟨J.path[c].instruction, ?_, frontJ _ (List.getElem_mem hc) (qd _ mem)⟩
      simp [Endpoint.instructions, List.getElem?_map, get])
  rcases rest₁.next_pair (W₀.path.length - (P₁ + 1)) with allQuiet | ⟨ys₃, y, ys₄, x, g, s, eq, q₃, hx, st⟩
  · -- only quiet operations follow the stage
    have dropEq : J.path.drop W₀.path.length = ys₂.drop (W₀.path.length - (P₁ + 1)) := by
      rw [← hJ₂, List.drop_drop]
      congr 1
      omega
    obtain ⟨_, pa⟩ := quietRun (J.path.length - W₀.path.length) (by omega) (fun z hz => by
      rw [dropEq] at hz
      exact allQuiet z (List.mem_of_mem_take hz))
    have pa' := pa.congr hW₀ (by rw [Nat.add_sub_cancel' lenJ, J.atStep_length]) h₀
    refine Eventually.of_forall fun c => ⟨fun l i hl _ => ?_, fun j i hj _ => ?_⟩
    · exact pa'.2.2.1 c l (q.ordinary i) hl.symm (by rw [hW₀]; exact l.isLt)
    · exact pa'.2.2.2 c j (q.free i) hj.symm (Set.mem_univ _)
  · -- the next pair after the stage
    have dropEq : J.path.drop W₀.path.length = ys₃ ++ y :: ys₄ := by
      rw [← eq, ← hJ₂, List.drop_drop]
      congr 1
      omega
    have hy : y ∈ J.path := by
      have : y ∈ J.path.drop W₀.path.length := by rw [dropEq]; simp
      exact List.mem_of_mem_drop this
    have atY : J.path[W₀.path.length + ys₃.length]? = some y := by
      have h := congrArg (fun l : List _ => l[ys₃.length]?) dropEq
      simp only [List.getElem?_drop] at h
      rw [h]
      simp
    have lenY : y.before.path.length = W₀.path.length + ys₃.length := J.ordered _ _ atY
    have hYJ : y.before.Earlier J := Endpoint.before_earlier hy
    have atYst : J.atStep (W₀.path.length + ys₃.length) = y.before := by
      rw [← lenY]
      exact hYJ.atStep_length
    have lenYJ : W₀.path.length + ys₃.length ≤ J.path.length := by
      have := (Endpoint.Earlier.length_le hYJ)
      omega
    obtain ⟨hnY, paY⟩ := quietRun ys₃.length lenYJ (fun z hz => by
      rw [dropEq, List.take_left] at hz
      exact q₃ z hz)
    have h₀Y : W₀.Earlier y.before := by
      have := J.atStep_mono (Nat.le_add_right W₀.path.length ys₃.length) lenYJ
      rw [hW₀, atYst] at this
      exact this
    have paY' := paY.congr hW₀ atYst h₀Y
    have hnY' : y.before.n = W₀.n := by
      rw [← atYst, hnY, hW₀]
    -- the old operation of the pair lies after the front of the old chart
    have hxX : x ∈ X'.path := by
      rw [hX]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have deepX : 2 ≤ x.before.path.length := by
      obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.mp hx
      have at' : X'.path[k' + 2]? = some x := by rw [hX]; simpa using hk'
      rw [X'.ordered _ _ at']
      omega
    have hxE : x.before.Earlier X' := Endpoint.before_earlier hxX
    obtain ⟨same, ins, stp, -, -, clk, -, -⟩ := st
    have passive : q.Passive := here.2.1
    have gpass : g.Passive := ins.2.2.1
    have cntG : y.before.n - x.before.n = J.n - X'.n := ins.2.2.2
    have leG : x.before.n ≤ y.before.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
    have leQ : X'.n ≤ J.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
    have idxY : ∀ c, W₀.indexAt y.before h₀Y (y.index c) = W₀.indexAt J h₀ c := by
      intro c
      have e := congrFun (Endpoint.indexAt_trans h₀Y hYJ) c
      rw [Function.comp_apply, Endpoint.indexAt_before hy] at e
      exact e.symm
    have tendY : Tendsto y.index atTop atTop := by
      rw [← Endpoint.indexAt_before hy]
      exact (Endpoint.indexAt_strictMono hYJ).tendsto_atTop
    have kx : x.before.k = X'.k := hxE.counts.2
    have ky : y.before.k = J.k := hYJ.counts.2
    filter_upwards [here.1.2.1, clk, tendY.eventually same.2.1] with c top hc hs
    have xidx : x.index (t c) = x.before.indexAt X' hxE (t c) := by
      rw [Endpoint.indexAt_before hxX]
    refine ⟨fun l i hl small => ?_, fun j i hj fr => ?_⟩
    · have qo : (q.ordinary i).val = (J.n - X'.n) + i.val := passive.1 i
      have ix : i.val < x.before.n := by
        have := l.isLt
        omega
      let ixx : Fin x.before.n := ⟨i.val, ix⟩
      have pX := pass x.before.path.length deepX (Endpoint.Earlier.length_le hxE) (min e x.before.n) (min_le_left _ _)
        (by rw [hxE.atStep_length]; exact min_le_right _ _)
      have pX' : x.before.PassesAdded X' hxE (min e x.before.n) fresh := pX.congr hxE.atStep_length rfl hxE
      have e₁ : J.anchors.point c (Fin.castAdd J.k (q.ordinary i)) = X'.anchors.point (t c) (Fin.castAdd X'.k i) := by
        rw [← top, q.project_castAdd]
      have e₂ : X'.anchors.point (t c) (Fin.castAdd X'.k i) =
          x.before.anchors.point (x.before.indexAt X' hxE (t c)) (Fin.castAdd x.before.k ixx) :=
        pX'.2.2.1 (t c) ixx i rfl (lt_min small ix)
      have go : (g.ordinary ixx).val = l.val := by
        rw [gpass.1 ixx, hl, qo, cntG]
      have e₃ : x.before.anchors.point (s (y.index c)) (Fin.castAdd x.before.k ixx) =
          y.before.anchors.point (y.index c) (Fin.castAdd y.before.k (g.ordinary ixx)) := by
        rw [← hs, g.project_castAdd]
      have e₄ := paY'.2.2.1 (y.index c) l (g.ordinary ixx) go (by rw [hW₀]; exact l.isLt)
      rw [e₁, e₂, ← xidx, ← hc, e₃, e₄, idxY]
    · have ik : i.val < x.before.k := by
        have := i.isLt
        omega
      let ixx : Fin x.before.k := ⟨i.val, ik⟩
      have pX := pass x.before.path.length deepX (Endpoint.Earlier.length_le hxE) 0 (Nat.zero_le _) (Nat.zero_le _)
      have pX' : x.before.PassesAdded X' hxE 0 fresh := pX.congr hxE.atStep_length rfl hxE
      have e₁ : J.anchors.point c (Fin.natAdd J.n (q.free i)) = X'.anchors.point (t c) (Fin.natAdd X'.n i) := by
        rw [← top, q.project_natAdd]
      have e₂ : X'.anchors.point (t c) (Fin.natAdd X'.n i) =
          x.before.anchors.point (x.before.indexAt X' hxE (t c)) (Fin.natAdd x.before.n ixx) :=
        pX'.2.2.2 (t c) ixx i rfl fr
      have gf : (g.free ixx).val = j.val := by
        rw [hj]
        exact (free_val_of_heq kx ky ins.2.1 ixx).symm
      have e₃ : x.before.anchors.point (s (y.index c)) (Fin.natAdd x.before.n ixx) =
          y.before.anchors.point (y.index c) (Fin.natAdd y.before.n (g.free ixx)) := by
        rw [← hs, g.project_natAdd]
      have e₄ := paY'.2.2.2 (y.index c) j (g.free ixx) gf (Set.mem_univ _)
      rw [e₁, e₂, ← xidx, ← hc, e₃, e₄, idxY]

#print axioms Retention.ClosedPairs.head_split
#print axioms Retention.ClosedPairs.next_pair
#print axioms Endpoint.passesAll_front
#print axioms Retention.Closed.still_along

end Hilbert16.CleanRoom
