import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedBackgroundPartial
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
import Hilbert16.CleanRoom.Transport
/-! # Rows read from a front chart onward

A row of an added dependent node at a stage of a history stays the same row at
every later stage whose operations keep the added block, which comes first.
This is the form read from the front chart of a closed start, which is a stage
of the new history after its first chart.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A stage of a chart one operation later is that chart or a stage of the
chart before the operation. -/
theorem earlier_of_append {D E Q : Endpoint source} {i : Instruction}
    {g : Space (D.n + D.k) → Space (E.n + E.k)} {s : ℕ → ℕ}
    (h : D.path = Position.append E E.path i g s) (hQ : Q.Earlier D) : Q = D ∨ Q.Earlier E := by
  rcases hQ with eq | ⟨p, hp, hb⟩
  · exact Or.inl eq
  · right
    rw [h] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Or.inr ⟨q, hq, hb⟩
    · rw [List.mem_singleton.mp hp] at hb
      exact Or.inl hb.symm

/-- INDUCTION. A history whose steps keep the first block keeps a row read at
any of its stages. -/
theorem StageChain.rows_kept_from {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) {e : ℕ} {f : Space e → ℝ} {i : ℕ}
    {Q : Endpoint source} (hQ : Q.Earlier H.endpoint)
    (keep : ∀ q ∈ H.endpoint.path, KeepsFirst e q.instruction) (start : EndRow Q e f i) :
    EndRow H.endpoint e f i := by
  induction H with
  | start =>
    rcases hQ with eq | ⟨p, hp, _⟩
    · exact eq ▸ start
    · cases hp
  | @absorb _ _ _ _ Y B H ready g adm ok pos can ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.absorb ready g adm ok pos can).endpoint) rfl hQ
      with eq | earlier
    · exact eq ▸ start
    obtain ⟨before, _⟩ := keep_append (E := H.endpoint) keep
    have row := ih earlier before
    intro l hl dep
    have same : Stage.stored Y B g ok 0 = Y 0 := Fin.snoc_castSucc (α := fun _ => RealPacketField _ F _ _) _ _ 0
    have old : RowAlong (Stage.stored Y B g ok 0).core e f l := by
      rw [same]
      exact row l hl dep
    have inside : Stage.cuttable (Stage.stored Y B g ok) ((g.interpret Y B).get ok).core.ordinaryDomain
        ((g.interpret Y B).get ok).core.freeDomain := can
    exact old.recut (inside.choose 0)
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.move M ok points).endpoint) rfl hQ with eq | earlier
    · exact eq ▸ start
    obtain ⟨before, last⟩ := keep_append (E := H.endpoint) keep
    have row := ih earlier before
    intro l hl dep
    obtain ⟨he, first⟩ := move_first (k := k) M (row l hl dep).choose last
    exact (row l hl dep).move M ok he first
  | @implicit _ _ _ _ _ _ Y B H idx ready reg ok s strict along ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.implicit idx ready reg ok s strict along).endpoint) rfl hQ
      with eq | earlier
    · exact eq ▸ start
    obtain ⟨before, last⟩ := keep_append (E := H.endpoint) keep
    have row := ih earlier before
    intro l hl dep
    exact RowAlong.solve ⟨free, H⟩ idx reg ok dep (row l hl dep) last
  | adjust H offset small fixed ok ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.adjust offset small fixed ok).endpoint) rfl hQ
      with eq | earlier
    · exact eq ▸ start
    exact ih earlier (keep_append (E := H.endpoint) keep).1
  | narrow H U W h points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.narrow U W h points).endpoint) rfl hQ with eq | earlier
    · exact eq ▸ start
    have row := ih earlier (keep_append (E := H.endpoint) keep).1
    exact fun l hl dep => (row l hl dep).recut (h.choose 0)
  | subsequence H s strict ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.subsequence s strict).endpoint) rfl hQ with eq | earlier
    · exact eq ▸ start
    exact ih earlier (keep_append (E := H.endpoint) keep).1

/-- A row read in the first `e` ordinary inputs is a row in any longer first
block. -/
theorem RowAlong.widen {K : PacketCore Tag F n b} {e e' : ℕ} {f : Space e → ℝ} {i : Fin m}
    (row : RowAlong K e f i) (le : e ≤ e') (he' : e' ≤ n) :
    RowAlong K e' (fun y => f fun t => y (Fin.castLE le t)) i := by
  refine ⟨he', fun W => (row.choose_spec W).mono fun a ha => ha.trans (congrArg f (funext fun t => ?_))⟩
  rfl

/-- The first block of a row may be renamed along an equation of its length. -/
theorem RowAlong.exists_cast {K : PacketCore Tag F n b} {e e' : ℕ} (h : e = e') {f : Space e → ℝ}
    {i : Fin m} (an : AnalyticAt ℝ f 0) (row : RowAlong K e f i) :
    ∃ f' : Space e' → ℝ, AnalyticAt ℝ f' 0 ∧ RowAlong K e' f' i := by
  subst h
  exact ⟨f, an, row⟩

/-- A function of a sub-block of the coordinates is analytic at the origin. -/
theorem analyticAt_restrict {e e' : ℕ} (φ : Fin e → Fin e') {f : Space e → ℝ} (an : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (fun y : Space e' => f fun t => y (φ t)) 0 := by
  let L : Space e' →L[ℝ] Space e := ContinuousLinearMap.pi fun t => ContinuousLinearMap.proj (φ t)
  have hL : AnalyticAt ℝ L 0 := L.analyticAt 0
  have h0 : L 0 = 0 := map_zero L
  have an' : AnalyticAt ℝ f (L 0) := by rw [h0]; exact an
  exact an'.comp hL

/-- The operations of a chart one operation later are those of the chart
before it and the new one. -/
theorem forall_append {E : Endpoint source} {N : ℕ} {i : Instruction} {g : Space N → Space (E.n + E.k)}
    {s : ℕ → ℕ} {Pr : Instruction → Prop} (h : ∀ q ∈ Position.append E E.path i g s, Pr q.instruction) :
    (∀ q ∈ E.path, Pr q.instruction) ∧ Pr i := by
  refine ⟨fun q hq => h ⟨q.before, q.instruction, q.input ∘ g, q.index ∘ s⟩ ?_, h ⟨E, i, g, s⟩ ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- INDUCTION. A front run of selections, cuts and corrections keeps the number
of ordinary inputs. -/
theorem StageChain.n_eq_of_front {free : Fin k₀ ↪o Fin k} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} (H : StageChain source free Y B) {Q : Endpoint source}
    (hQ : Q.Earlier H.endpoint)
    (front : ∀ q ∈ H.endpoint.path, q.instruction.Front ∨ q.instruction = .adjust) :
    Q.n = H.endpoint.n := by
  induction H with
  | start =>
    rcases hQ with eq | ⟨p, hp, _⟩
    · rw [eq]
    · cases hp
  | @absorb _ _ _ _ Y B H ready g adm ok pos can ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.absorb ready g adm ok pos can).endpoint) rfl hQ
      with eq | _
    · rw [eq]
    · have last := (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).2
      simp [Instruction.Front] at last
  | @move _ _ _ _ _ _ Y B H M ok points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.move M ok points).endpoint) rfl hQ with eq | _
    · rw [eq]
    · have last := (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).2
      cases M <;> simp [Instruction.Front, Move.instruction] at last
  | @implicit _ _ _ _ _ _ Y B H idx ready reg ok s strict along ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.implicit idx ready reg ok s strict along).endpoint) rfl hQ
      with eq | _
    · rw [eq]
    · have last := (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).2
      simp [Instruction.Front] at last
  | adjust H offset small fixed ok ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.adjust offset small fixed ok).endpoint) rfl hQ
      with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).1
  | narrow H U W h points ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.narrow U W h points).endpoint) rfl hQ with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).1
  | subsequence H s strict ih =>
    rcases earlier_of_append (E := H.endpoint) (D := (H.subsequence s strict).endpoint) rfl hQ with eq | earlier
    · rw [eq]
    · exact ih earlier (forall_append (E := H.endpoint) (Pr := fun i => i.Front ∨ i = .adjust) front).1

/-- A selection, a cut or a correction keeps every first block. -/
theorem keepsFirst_of_front {e : ℕ} {i : Instruction} (h : i.Front ∨ i = .adjust) : KeepsFirst e i := by
  rcases h with h | rfl
  · cases i <;> simp_all [Instruction.Front, KeepsFirst]
  · trivial

/-- A row read at a stage of a front run stays a row at every later stage of
the run. -/
theorem EndRow.forward {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.Front ∨ i = .adjust) {e : ℕ} {f : Space e → ℝ} {i : ℕ}
    (row : EndRow Q e f i) : EndRow R e f i :=
  StageChain.rows_kept_from R.history.chain hQR
    (fun q hq => keepsFirst_of_front (front _ (List.mem_map.mpr ⟨q, hq, rfl⟩))) row

/-- Two front charts of one chart hold the same number of ordinary inputs. -/
theorem Endpoint.n_eq_of_front {Q R : Endpoint source} (hQR : Q.Earlier R)
    (front : ∀ i ∈ R.instructions, i.Front ∨ i = .adjust) : Q.n = R.n :=
  StageChain.n_eq_of_front R.history.chain hQR
    (fun q hq => front _ (List.mem_map.mpr ⟨q, hq, rfl⟩))

/-- A row in a longer first block. -/
theorem EndRow.widen {R : Endpoint source} {e e' : ℕ} {f : Space e → ℝ} {i : ℕ}
    (row : EndRow R e f i) (le : e ≤ e') (he' : e' ≤ R.n) :
    EndRow R e' (fun y => f fun t => y (Fin.castLE le t)) i :=
  fun l hl dep => (row l hl dep).widen le he'

/-- The first block of a row at a chart may be renamed along an equation of
its length. -/
theorem EndRow.exists_cast {R : Endpoint source} {e e' : ℕ} (h : e = e') {f : Space e → ℝ} {i : ℕ}
    (an : AnalyticAt ℝ f 0) (row : EndRow R e f i) :
    ∃ f' : Space e' → ℝ, AnalyticAt ℝ f' 0 ∧ EndRow R e' f' i := by
  subst h
  exact ⟨f, an, row⟩

/-- A row of a retained dependent node passes through a passive comparison
which matches along the free inputs and maps the real room into the old one.
The old first block sits after the inserted ordinary inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269`. -/
theorem RowAlong.through {E D : Endpoint source} (g : Retention E D) (pass : g.Passive)
    (matching : g.MatchesAlongFree)
    (maps : MapsTo g.project D.field.core.realDomain E.field.core.realDomain)
    {e : ℕ} {f : Space e → ℝ} {j : Fin E.m} (dep : j ∉ range E.F.freeNode)
    (row : RowAlong E.field.core e f j) :
    RowAlong D.field.core (D.n - E.n + e)
      (fun y => f fun t => y ⟨D.n - E.n + t.val, Nat.add_lt_add_left t.isLt _⟩) (g.node j) := by
  have hE : e ≤ E.n := row.choose
  have hn : E.n ≤ D.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  refine ⟨by omega, fun W => eventually_of_subseq fun φ hφ => ?_⟩
  let W' := reindex W φ hφ
  have near : ∀ᶠ a in atTop, g.project (W'.point a) ∈ E.field.core.realDomain ∧
      ∀ᶠ x in 𝓝 (W'.point a), x ∈ D.field.core.realDomain ∧
        g.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (g.project x) ∧ g.matchesAt x := by
    filter_upwards [matching W'] with a h
    have inE := maps (W'.admissible a)
    exact ⟨inE, h ((E.field.core.real_domain_product _).mp inE).2⟩
  obtain ⟨s, hs, V, hV⟩ := Retention.projected_regime_of W' near
  refine ⟨s, ?_⟩
  filter_upwards [row.choose_spec V, hs.tendsto_atTop.eventually near] with a ha hn
  rw [hV] at ha
  have same := Retention.matched_background_value g (W'.admissible (s a)) hn.1
    hn.2.self_of_nhds.2.2.2 j dep
  refine same.trans (ha.trans (congrArg f (funext fun t => ?_)))
  show g.project (W'.point (s a)) (Fin.castAdd E.k (Fin.castLE row.choose t)) = _
  rw [Retention.project, Fin.append_left]
  refine congrArg (W'.point (s a)) (Fin.ext ?_)
  simp only [Fin.coe_castAdd, Fin.coe_castLE, pass.1]

#print axioms StageChain.n_eq_of_front
#print axioms EndRow.forward
#print axioms earlier_of_append
#print axioms RowAlong.through
#print axioms StageChain.rows_kept_from

end Hilbert16.CleanRoom
