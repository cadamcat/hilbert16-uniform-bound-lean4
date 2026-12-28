import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.MoveSamples
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRootLimit
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SolvedRows
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! The added dependent rows through a whole history. The added ordinary block comes first and no step moves it, so a row
that depends on it alone stays the same function, read along the regimes of each chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The background of node `i` is `f` of the first `e` ordinary inputs, eventually along every regime. -/
def RowAlong (K : PacketCore Tag F n b) (e : ℕ) (f : Space e → ℝ) (i : Fin m) : Prop :=
  ∃ h : e ≤ n, ∀ W : PacketRegimeWitness K, ∀ᶠ a in atTop,
    K.realBackgroundFunction (W.point a) i = f fun j => W.point a (Fin.castAdd k (Fin.castLE h j))

/-- A property of the anchors of a regime holds eventually if every subsequence has one along which it does. -/
theorem eventually_of_subseq {p : ℕ → Prop}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ s : ℕ → ℕ, ∀ᶠ a in atTop, p (φ (s a))) : ∀ᶠ a in atTop, p a := by
  by_contra no
  obtain ⟨φ, mono, bad⟩ := extraction_of_frequently_atTop (not_eventually.mp no)
  obtain ⟨s, good⟩ := h φ mono
  obtain ⟨a, ha⟩ := good.exists
  exact bad (s a) ha

/-- Transport along a step that keeps the free inputs, the background and the first block. -/
theorem RowAlong.step {Tag' : Type} {l : ℕ} {c : Space l} {K : PacketCore Tag F n b} {D : PacketCore Tag' F l c} {e : ℕ}
    {f : Space e → ℝ} {i : Fin m} (row : RowAlong K e f i) (he : e ≤ l) (π : Space (l + k) → Space (n + k))
    (inside : ∀ x ∈ D.realDomain, π x ∈ K.realDomain)
    (bg : ∀ x ∈ D.realDomain, D.realBackgroundFunction x i = K.realBackgroundFunction (π x) i)
    (free : ∀ x j, π x (Fin.natAdd n j) = x (Fin.natAdd l j))
    (first : ∀ x (j : Fin e), π x (Fin.castAdd k (Fin.castLE row.choose j)) = x (Fin.castAdd k (Fin.castLE he j)))
    (ord : ∀ W : PacketRegimeWitness D, ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun a j => π (W.point (s a)) (Fin.castAdd k j)) atTop (𝓝 b)) : RowAlong D e f i := by
  refine ⟨he, fun W => eventually_of_subseq fun φ hφ => ?_⟩
  obtain ⟨s, hs, lim⟩ := ord (reindex W φ hφ)
  obtain ⟨t, ht, V, hV⟩ := regimeAt_of_free (reindex (reindex W φ hφ) s hs) K (fun a => π (W.point (φ (s a))))
    (fun a => inside _ (W.admissible _)) lim (fun a j => free _ j)
  refine ⟨s ∘ t, (row.choose_spec V).mono fun a ha => ?_⟩
  rw [hV] at ha
  refine (bg _ (W.admissible _)).trans (ha.trans (congrArg f (funext fun j => ?_)))
  exact first _ j

theorem RowAlong.recut {K : PacketCore Tag F n b} {e : ℕ} {f : Space e → ℝ} {i : Fin m} (row : RowAlong K e f i)
    {U : Set (Space n)} {V : Set (Space k)} (h : Inside K U V) : RowAlong (recut K U V h) e f i :=
  row.step row.choose id (fun _ hx => h.2.2.2 hx) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun W => ⟨id, strictMono_id, W.ordinary_converges⟩

theorem move_continuous {l : ℕ} {c : Space l} (M : Move b c) :
    Tendsto (fun x : Space (l + k) => fun j => M.input k x (Fin.castAdd k j)) (comap (fun x j => x (Fin.castAdd k j)) (𝓝 c)) (𝓝 b) := by
  have cont : ∀ {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c), Continuous M.ordinary ∧ M.ordinary c = b := by
    intro n l b c M
    cases M with
    | affine b c L => exact ⟨by unfold Move.ordinary affineOrdinaryMap; fun_prop, affineOrdinaryMap_base _ _ _⟩
    | passive b r u h =>
      refine ⟨(passiveOrdinaryProjection n _).continuous, funext fun j => ?_⟩
      simp [Move.ordinary, passiveOrdinaryProjection, coordinateSelector_apply]
    | «section» n =>
      refine ⟨continuous_pi fun j => ?_, funext fun j => ?_⟩
      · induction j using Fin.lastCases with
        | last => simpa [Move.ordinary] using continuous_const
        | cast j => simpa [Move.ordinary] using continuous_apply j
      · induction j using Fin.lastCases <;> simp [Move.ordinary]
  have read : (fun x : Space (l + k) => fun j => M.input k x (Fin.castAdd k j)) =
      fun x => M.ordinary fun j => x (Fin.castAdd k j) := by
    funext x
    cases M with
    | affine b c L => exact funext (affinePacketInput_ordinary b c L x)
    | passive =>
      funext j
      simp [Move.input, Move.ordinary, passiveInputProjection, passiveInputIndex, passiveOrdinaryProjection,
        coordinateSelector_apply]
    | «section» =>
      funext j
      simp [Move.input, Move.ordinary, Move.insert]
  rw [read]
  have at_c := (cont M).1.tendsto c
  rw [(cont M).2] at at_c
  exact at_c.comp tendsto_comap

theorem move_free {l : ℕ} {c : Space l} (M : Move b c) (x : Space (l + k)) (j : Fin k) :
    M.input k x (Fin.natAdd n j) = x (Fin.natAdd l j) := by
  cases M with
  | affine b c L => exact affinePacketInput_free b c L x j
  | passive => simp [Move.input, passiveInputProjection, passiveInputIndex, coordinateSelector_apply]
  | «section» => simp [Move.input, Move.insert]

theorem RowAlong.move {Y : Fin (d + 1) → RealPacketField Tag F n b} {l : ℕ} {c : Space l} (M : Move b c)
    (ok : (M.calculate Y).isSome) {e : ℕ} {f : Space e → ℝ} {i : Fin m} (row : RowAlong (Y 0).core e f i) (he : e ≤ l)
    (first : ∀ x (j : Fin e), M.input k x (Fin.castAdd k (Fin.castLE row.choose j)) = x (Fin.castAdd k (Fin.castLE he j))) :
    RowAlong (M.slots Y ok 0).core e f i :=
  row.step he (M.input k) (fun _ hx => (M.actual Y ok 0 hx).1) (fun x hx => M.real_background Y ok x hx i) (move_free M) first
    fun W => ⟨id, strictMono_id, (move_continuous M).comp (tendsto_comap_iff.mpr W.ordinary_converges)⟩

/-- The solve step. The root tends to its base along every regime of the solved chart. -/
theorem RowAlong.solve {q : ℕ} {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B) (idx : Fin q → Fin (d + 1))
    (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) {e : ℕ} {f : Space e → ℝ} {i : Fin m}
    (dep : i ∉ range F.freeNode) (row : RowAlong (Y 0).core e f i) (he : e ≤ n) :
    RowAlong (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core e f i := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  refine row.step he J.input (fun x hx => (J.actual 0 hx).1) (fun x hx => solved_background J i dep hx (J.actual 0 hx).1)
    (fun x j => by simp [J, Stage.Solution.input, realOrdinaryGraphInput, packetFreeInput])
    (fun x j => ?_) fun W => ?_
  · have pos : (Fin.castLE row.choose j : Fin (n + q)) = Fin.castAdd q (Fin.castLE he j) := Fin.ext rfl
    simp [pos, J, Stage.Solution.input, realOrdinaryGraphInput, packetOrdinaryInput]
  · have dom (a : ℕ) : W.point a ∈ J.1.problem.sourceDomain := J.source_of_scalar (W.admissible a)
    have center : u ∈ Metric.closedBall u J.1.problem.radius := Metric.mem_closedBall_self J.1.problem.radius_positive.le
    have join {v : ℕ → Space q} (hv : Tendsto v atTop (𝓝 u)) {w : ℕ → Space (n + k)}
        (hw : Tendsto (fun a j => w a (Fin.castAdd k j)) atTop (𝓝 b)) :
        Tendsto (fun a j => realOrdinaryGraphInput (w a) (v a) (Fin.castAdd k j)) atTop (𝓝 (Fin.append b u)) := by
      refine tendsto_pi_nhds.mpr fun j => ?_
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa [realOrdinaryGraphInput, packetOrdinaryInput] using tendsto_pi_nhds.mp hw j
      · simpa [realOrdinaryGraphInput] using tendsto_pi_nhds.mp hv j
    obtain ⟨s, hs, V, hV⟩ := regimeAt_of_free W (Y 0).core (fun a => realOrdinaryGraphInput (W.point a) u)
      (fun a => J.1.context_room _ (dom a) u center) (join tendsto_const_nhds W.ordinary_converges)
      (fun a j => by simp [realOrdinaryGraphInput, packetFreeInput])
    have small : Tendsto (fun a j => W.point (s a) (Fin.castAdd k j)) atTop (𝓝 b) :=
      W.ordinary_converges.comp hs.tendsto_atTop
    have root := H.selected_root_tendsto idx reg ok V (y := W.point ∘ s) (Eventually.of_forall fun a => dom _) small
      (fun a => by rw [hV]; funext j; simp [realOrdinaryGraphInput, packetFreeInput])
    exact ⟨s, hs, join root small⟩

/-- The instruction leaves the first `e` ordinary inputs in place. -/
def KeepsFirst (e : ℕ) : Instruction → Prop
  | .affine b c L => ∀ x j, j.val < e → affineOrdinaryMap b c L x j = x j
  | .restrict l => e ≤ l
  | .solve (n := l) _ _ _ => e ≤ l
  | _ => True

theorem move_first {l : ℕ} {c : Space l} (M : Move b c) {e : ℕ} (he : e ≤ n) (keep : KeepsFirst e M.instruction) :
    ∃ he' : e ≤ l, ∀ (x : Space (l + k)) (j : Fin e),
      M.input k x (Fin.castAdd k (Fin.castLE he j)) = x (Fin.castAdd k (Fin.castLE he' j)) := by
  cases M with
  | affine b c L =>
    exact ⟨he, fun x j => (affinePacketInput_ordinary b c L x _).trans (keep (fun i => x (Fin.castAdd k i)) _ j.isLt)⟩
  | passive =>
    refine ⟨Nat.le_add_right_of_le he, fun x j => ?_⟩
    simp only [Move.input, passiveInputProjection, coordinateSelector_apply]
    refine congrArg x (Fin.ext ?_)
    simp [passiveInputIndex]
  | «section» n =>
    refine ⟨keep, fun x j => ?_⟩
    have pos : Fin.castLE he j = Fin.castSucc (Fin.castLE keep j) := Fin.ext rfl
    simp [pos, Move.input, Move.insert]

/-- The row of node `i`, read at an endpoint. -/
def EndRow (E : Endpoint source) (e : ℕ) (f : Space e → ℝ) (i : ℕ) : Prop :=
  ∀ l : Fin E.m, l.val = i → l ∉ range E.F.freeNode → RowAlong E.field.core e f l

theorem first_append {E D : Endpoint source} {i : Instruction} {g : Space (D.n + D.k) → Space (E.n + E.k)} {s : ℕ → ℕ}
    (h : D.path = Position.append E E.path i g s) : D.first = E.first := by
  unfold Endpoint.first
  rw [h]
  cases E.path <;> rfl

theorem keep_append {E : Endpoint source} {N e : ℕ} {i : Instruction} {g : Space N → Space (E.n + E.k)} {s : ℕ → ℕ}
    (h : ∀ q ∈ Position.append E E.path i g s, KeepsFirst e q.instruction) :
    (∀ q ∈ E.path, KeepsFirst e q.instruction) ∧ KeepsFirst e i := by
  refine ⟨fun q hq => h ⟨q.before, q.instruction, q.input ∘ g, q.index ∘ s⟩ ?_, h ⟨E, i, g, s⟩ ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- INDUCTION. A history whose steps keep the first block keeps the row. -/
theorem StageChain.rows_kept {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) {e : ℕ} {f : Space e → ℝ} {i : ℕ}
    (keep : ∀ q ∈ H.endpoint.path, KeepsFirst e q.instruction) (start : EndRow H.endpoint.first e f i) :
    EndRow H.endpoint e f i := by
  induction H with
  | start => exact start
  | @absorb _ _ _ _ Y B H ready g adm ok pos can ih =>
    obtain ⟨before, _⟩ := keep_append (E := H.endpoint) keep
    have row := ih before (first_append (E := H.endpoint) (D := (H.absorb ready g adm ok pos can).endpoint) rfl ▸ start)
    intro l hl dep
    have same : Stage.stored Y B g ok 0 = Y 0 := Fin.snoc_castSucc (α := fun _ => RealPacketField _ F _ _) _ _ 0
    have old : RowAlong (Stage.stored Y B g ok 0).core e f l := by
      rw [same]
      exact row l hl dep
    have inside : Stage.cuttable (Stage.stored Y B g ok) ((g.interpret Y B).get ok).core.ordinaryDomain
        ((g.interpret Y B).get ok).core.freeDomain := can
    exact old.recut (inside.choose 0)
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    obtain ⟨before, last⟩ := keep_append (E := H.endpoint) keep
    have row := ih before (first_append (E := H.endpoint) (D := (H.move M ok points).endpoint) rfl ▸ start)
    intro l hl dep
    obtain ⟨he, first⟩ := move_first (k := k) M (row l hl dep).choose last
    exact (row l hl dep).move M ok he first
  | @implicit _ _ _ _ _ _ Y B H idx ready reg ok s strict along ih =>
    obtain ⟨before, last⟩ := keep_append (E := H.endpoint) keep
    have row := ih before (first_append (E := H.endpoint) (D := (H.implicit idx ready reg ok s strict along).endpoint) rfl ▸ start)
    intro l hl dep
    exact RowAlong.solve ⟨free, H⟩ idx reg ok dep (row l hl dep) last
  | adjust H offset small fixed ok ih =>
    exact ih (keep_append (E := H.endpoint) keep).1
      (first_append (E := H.endpoint) (D := (H.adjust offset small fixed ok).endpoint) rfl ▸ start)
  | narrow H U W h points ih =>
    have row := ih (keep_append (E := H.endpoint) keep).1
      (first_append (E := H.endpoint) (D := (H.narrow U W h points).endpoint) rfl ▸ start)
    exact fun l hl dep => (row l hl dep).recut (h.choose 0)
  | subsequence H s strict ih =>
    exact ih (keep_append (E := H.endpoint) keep).1
      (first_append (E := H.endpoint) (D := (H.subsequence s strict).endpoint) rfl ▸ start)

/-- One matched step keeps the added block, which comes first. -/
theorem Retention.step_keeps {E D : Endpoint source} (g : Retention E D) (passive : g.Passive) {i j : Instruction}
    (h : g.step i j) : KeepsFirst (D.n - E.n) j := by
  have pos := passive.1
  rcases h with ⟨_, _, rfl⟩ | ⟨c, L, c', L', _, rfl, ret⟩ | ⟨_, _, _, rfl⟩ | ⟨l, l', a, a', _, rfl, last⟩ |
    ⟨l, l', q, c, c', r, idx, a, a', _, rfl, block⟩ | ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · trivial
  · intro x j small
    refine ret.fixed x j ?_
    rintro ⟨i, rfl⟩
    have := pos i
    omega
  · trivial
  · have := pos (Fin.cast a.symm (Fin.last l))
    change D.n - E.n ≤ l'
    omega
  · change D.n - E.n ≤ l'
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · omega
    · have one := pos (Fin.cast a.symm (Fin.natAdd l ⟨0, hq⟩))
      have two := congrArg Fin.val (block ⟨0, hq⟩)
      simp at one two
      omega
  all_goals trivial

theorem Retention.chronological.keeps {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ} (h : p.chronological sub) :
    ∀ q ∈ D.path, KeepsFirst (D.n - E.n) q.instruction := by
  obtain ⟨_, _, skip, bound, select, steps⟩ := h
  have rest : ∀ q ∈ D.path.drop skip, KeepsFirst (D.n - E.n) q.instruction := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hq
    have rel := List.forall₂_iff_get.mp steps
    obtain ⟨g, _, _, ins, st, _⟩ := rel.2 t (rel.1 ▸ ht) ht
    have k := g.step_keeps ins.2.2.1 st
    rw [ins.2.2.2] at k
    exact k
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
  · exact rest
  · have sel := select rfl
    unfold Endpoint.instructions at sel
    revert rest sel
    cases D.path with
    | nil => exact fun _ _ _ h => by cases h
    | cons a l =>
      intro rest sel q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · have : q.instruction = .select := by simpa using sel
        rw [this]
        trivial
      · exact rest q hq

/-- Unmatched quiet positions keep the added ordinary rows too. -/
theorem Retention.Chronological.keeps {E D : Endpoint source} {p : Retention E D} {sub : ℕ → ℕ}
    (h : p.Chronological sub) : ∀ q ∈ D.path, KeepsFirst (D.n-E.n) q.instruction := by
  rcases h.2.2 with plain | embedded
  · exact (show p.chronological sub from ⟨h.1,h.2.1,plain⟩).keeps
  intro q hq
  rcases embedded.target_mem q hq with quiet | ⟨old,oldMem,g,t,same,ins,st,_,_,_,_⟩
  · rcases quiet with quiet | adj
    · have hq := quiet.1
      cases e : q.instruction <;> simp [e,Retention.quiet,KeepsFirst] at hq ⊢
    · rw [adj]
      trivial
  · have k := g.step_keeps ins.2.2.1 st
    rw [ins.2.2.2] at k
    exact k

#print axioms Retention.Chronological.keeps

/-- ADDEDROWSKEPT. Every retest that keeps the insertion and the stages keeps the added rows. -/
theorem FloorPlan.addedRowsKept {I : Endpoint source} (R : FloorPlan I) : R.AddedRowsKept := by
  intro U₀ N₀ d₀ c₀ Z₀ D₀ H₀ g s₀ size prim rows U Z D H p anchors t first ins chron ht added i fresh dep
  obtain ⟨f, an, values, g', an', agree, real, _⟩ := rows i fresh dep
  have start : EndRow H₀.endpoint (R.extension.ordinaryCount - I.n) f i.val := by
    intro l hl _
    obtain rfl : l = i := Fin.ext hl
    refine ⟨size ▸ Nat.sub_le N₀ I.first.n, fun W => ?_⟩
    filter_upwards [W.ordinary_converges.eventually agree] with a ha
    exact (real _ (W.admissible a)).trans ha
  have keep := chron.keeps
  have row := StageChain.rows_kept H.chain (f := f) (i := i.val) keep (by
    have eq : H.chain.endpoint.first = H₀.endpoint := first
    rw [eq]
    exact start) i rfl dep
  obtain ⟨V, inside, op, base⟩ := mem_nhds_iff.mp values
  have lin : AnalyticAt ℝ (f ∘ additions R.extension) R.extension.flag.ordinaryLimit := by
    refine AnalyticAt.comp ?_ ((additions R.extension).analyticAt _)
    rw [R.additions_zero]
    exact an
  refine ⟨f ∘ additions R.extension, lin, V, op, base, ?_, row.choose_spec⟩
  intro y hy hu
  have eq := inside hu (packetFreeInput y)
  have joined : Fin.append (packetOrdinaryInput (n := R.extension.ordinaryCount)
      (k := R.extension.scaleCount) y) (packetFreeInput y) = y := Fin.append_castAdd_natAdd
  rw [joined] at eq
  exact eq hy
/-- The actual primitive row receipt and the retained chronology
give the prescribed row identities on the active chart. In the
unchanged case there are no inserted nodes. Source:
`04-calculus.tex:1121–1133,05-elimination.tex:593–605`. -/
theorem FloorPlan.addedRows_of_primitive_start {I : Endpoint source} (R : FloorPlan I)
    {U : Type} {d : ℕ} {Y : Fin (d+1) → RealPacketField U R.extension.signature
      R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
    {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
    (p : Retention I H.endpoint) {s : ℕ → ℕ} (node : p.node = R.extension.oldNode)
    (starts : p.Starts s) (receipt : R.PrimitiveRowsAtStart H.endpoint) :
    R.addedRows (Y 0).core := by
  intro i fresh dep
  rcases starts with ⟨eq,_,_⟩ | ⟨chron,_,_,_⟩
  · have size : I.m = R.extension.scaleCount := congrArg Endpoint.m eq
    have surj := Finite.surjective_of_injective
      (p.node.injective.comp (Fin.cast_injective size.symm))
    obtain ⟨j,hj⟩ := surj i
    exact (fresh ⟨Fin.cast size.symm j,by rw [← node]; exact hj⟩).elim
  · obtain ⟨U₀,N,d₀,c,Z,D,H₀,first,size,rows⟩ := receipt
    obtain ⟨f,an,values,g,ag,agree,actual,_⟩ := rows i fresh dep
    have initial : EndRow H₀.endpoint (R.extension.ordinaryCount-I.n) f i.val := by
      intro j hj _
      obtain rfl : j = i := Fin.ext hj
      refine ⟨size ▸ Nat.sub_le N I.first.n,fun W => ?_⟩
      filter_upwards [W.ordinary_converges.eventually agree] with a ha
      exact (actual _ (W.admissible a)).trans ha
    have row : RowAlong (Y 0).core (R.extension.ordinaryCount-I.n) f i :=
      StageChain.rows_kept H.chain chron.keeps (by
        have eq : H.chain.endpoint.first = H₀.endpoint := first
        rw [eq]
        exact initial) i rfl dep
    obtain ⟨V,inside,op,base⟩ := mem_nhds_iff.mp values
    have analytic : AnalyticAt ℝ (f ∘ FloorPlan.additions R.extension) R.extension.flag.ordinaryLimit := by
      refine AnalyticAt.comp ?_ ((FloorPlan.additions R.extension).analyticAt _)
      rw [R.additions_zero]
      exact an
    refine ⟨f ∘ FloorPlan.additions R.extension,analytic,V,op,base,?_,row.choose_spec⟩
    intro y hy hu
    have eq := inside hu (packetFreeInput y)
    have joined : Fin.append (packetOrdinaryInput (n := R.extension.ordinaryCount) (k := R.extension.scaleCount) y)
        (packetFreeInput y) = y := Fin.append_castAdd_natAdd
    rw [joined] at eq
    exact eq hy

end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.RowAlong.solve
#print axioms Hilbert16.CleanRoom.RowAlong.move
#print axioms Hilbert16.CleanRoom.RowAlong.recut
#print axioms Hilbert16.CleanRoom.FloorPlan.addedRowsKept
#print axioms Hilbert16.CleanRoom.FloorPlan.addedRows_of_primitive_start
