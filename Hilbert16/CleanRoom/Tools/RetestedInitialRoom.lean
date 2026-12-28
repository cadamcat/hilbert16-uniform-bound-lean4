import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEmbedding
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FloorSamples
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.MatchedStart
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! InitialRoom from `Permitted` with the unit slice, the retest along ONE matching, and the added rows.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:84–98,593–605,636–673`. -/
set_option autoImplicit false
noncomputable section
namespace Hilbert16.CleanRoom
open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A history never changes its flag signature. -/
def Endpoint.frame (E : Endpoint source) : Σ (m : ℕ) (k : ℕ), FlagSignature m k := ⟨E.m, E.k, E.F⟩

theorem StageChain.path_frame {M K : ℕ} {G : FlagSignature M K} {free : Fin k ↪o Fin K} {Tag : Type} {N d : ℕ} {c : Space N}
    {Y : Fin (d + 1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    (H : StageChain source free Y B) : ∀ q ∈ H.path, q.before.frame = ⟨M, K, G⟩ := by
  induction H with
  | start O _ => intro q hq; simp [StageChain.path] at hq
  | absorb H _ _ _ _ _ _ ih | move H _ _ _ ih | adjust H _ _ _ _ ih | narrow H _ _ _ _ ih
  | implicit H _ _ _ _ _ _ _ ih | subsequence H _ _ ih =>
    intro q hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact ih p hp
    · rw [List.mem_singleton.mp h]
      rfl

theorem Endpoint.first_frame (E : Endpoint source) : E.first.frame = E.frame := by
  unfold Endpoint.first
  split
  · rfl
  · rename_i p ps h
    exact E.history.chain.path_frame p (by
      change p ∈ E.path
      rw [h]; exact List.mem_cons_self)

/-- The added inputs of the retest are those of the primitive chart, on the clock `t`. -/
def Retention.KeepsAddedAt {E D : Endpoint source} (p : Retention E D) (J : Endpoint source) (t : ℕ → ℕ) : Prop :=
  ∀ a, D.index a = J.index (t a) ∧
    (∀ (i : Fin D.n) (l : Fin J.n), i.val = l.val → i ∉ range p.ordinary →
      D.field.ordinaryInput (D.anchors.point a) i = J.field.ordinaryInput (J.anchors.point (t a)) l) ∧
    ∀ (i : Fin D.k) (l : Fin J.k), i.val = l.val → i ∉ range p.free →
      D.field.freeInput (D.anchors.point a) i = J.field.freeInput (J.anchors.point (t a)) l

def Retention.AddedPowerRoom {E D : Endpoint source} (p : Retention E D) (r : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ pw : ℕ, 1 ≤ pw ∧ ∀ᶠ a in atTop, ∀ x : Space D.k,
    dist x (D.field.freeInput (D.anchors.point a)) < c * r (D.index a) ^ pw →
    (∀ i, x (p.free i) = D.field.freeInput (D.anchors.point a) (p.free i)) → x ∈ D.field.core.freeDomain

/-- The primitive chart has a power room in the added free inputs, at the present old free inputs of `E`, along one matching.
Source: `05-elimination.tex:495–530,636–673`. -/
def AddedRoomAlong (E J : Endpoint source) (g : Retention E.first J) (u v : ℕ → ℕ) (r : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ pw : ℕ, 1 ≤ pw ∧ ∀ᶠ a in atTop, ∀ x : Space J.k,
    (∀ (i : Fin E.first.k) (l : Fin E.k), i.val = l.val → x (g.free i) = E.field.freeInput (E.anchors.point (v a)) l) →
    (∀ i, i ∉ range g.free → |x i - J.field.freeInput (J.anchors.point (u a)) i| < c * r (J.index (u a)) ^ pw) →
    x ∈ J.field.core.freeDomain

/-- THE RETEST CLAUSE ALONG ONE MATCHING. `Permitted` tests the corrected inputs and the room on ONE clock, so the retest may
ask for them only there; the retested chart then runs along a part of that clock. -/
def RetestAlong (E J : Endpoint source) (g : Retention E.first J) : Prop :=
  ∀ (s u v : ℕ → ℕ), g.Primitive s → StrictMono u → StrictMono v → (∀ a, J.index (u a) = E.index (v a)) →
    FloorPlan.correctedAt (V := E) g v u →
    ∀ r : ℕ → ℝ, (∀ a, 0 < r a) → Tendsto r atTop (𝓝 0) → AddedRoomAlong E J g u v r →
      g.PrimitiveRetestReceipt ∧ Reached source fun D => D.first = J ∧
        ∃ (p : Retention E D) (anchors w : ℕ → ℕ), StrictMono w ∧ p.sameInsertion g ∧ p.chronological anchors ∧
          p.KeepsAddedAt J (u ∘ w) ∧ p.AddedPowerRoom r

theorem heq_apply {a a' c : ℕ} (h : a = a') {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c} (e : HEq f g) (i : Fin a) (l : Fin a')
    (val : i.val = l.val) : f i = g l := by
  subst h
  rw [eq_of_heq e, Fin.ext val]
theorem heq_range {a a' c : ℕ} (h : a = a') {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c} (e : HEq f g) : range f = range g := by
  subst h
  rw [eq_of_heq e]
theorem Endpoint.first_k (E : Endpoint source) : E.first.k = E.k :=
  congrArg (fun q : Σ (m : ℕ) (k : ℕ), FlagSignature m k => q.2.1) E.first_frame

namespace FloorPlan
variable {I : Endpoint source}

/-- At the added chart the old free inputs are those of the active chart, after its corrections. -/
theorem old_free (R : FloorPlan I) (q : ℕ) (j : Fin I.k) :
    R.extension.flag.sequence.scale q (R.extension.signature.freeNode (R.free j)) =
      I.field.freeInput (I.anchors.point (R.extension.subsequence q)) j := by
  erw [← R.preserves, R.extension.old_scale]
  change I.anchors.flag.scale _ _ = _
  rw [I.anchors.flag_scale, packet_real_free_scale]
  rfl

/-- UNIVERSAL: every retest that keeps the insertion, the stages and the added inputs keeps the added dependent rows. -/
def AddedRowsKept (R : FloorPlan I) : Prop :=
  ∀ {U₀ : Type} {N₀ d₀ : ℕ} {c₀ : Space N₀} {Z₀ : Fin (d₀ + 1) → RealPacketField U₀ R.extension.signature N₀ c₀}
    {D₀ : PacketRegimeWitness (Z₀ 0).core} (H₀ : StageHistory source Z₀ D₀) (g : Retention I.first H₀.endpoint) (s₀ : ℕ → ℕ)
    (size : N₀ - I.first.n = R.extension.ordinaryCount - I.n), g.Primitive s₀ →
    R.primitiveRows (Z₀ 0).core (size ▸ Nat.sub_le N₀ I.first.n) →
    ∀ {U : Type} {Z : Fin (I.d + 1) → RealPacketField U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
      {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D) (p : Retention I H.endpoint) (anchors t : ℕ → ℕ),
      H.endpoint.first = H₀.endpoint → p.sameInsertion g → p.chronological anchors → StrictMono t →
      p.KeepsAddedAt H₀.endpoint t → R.addedRows (Z 0).core

theorem width_on_clock (e : ℕ → ℕ) (he : StrictMono e) (v : ℕ → ℝ) (pos : ∀ a, 0 < v a) (limit : Tendsto v atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, (∀ a, 0 < r a) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ a, r (e a) = v a := by
  classical
  refine ⟨fun n => if h : ∃ a, e a = n then v h.choose else 1 / ((n : ℝ) + 1), ?_, ?_, ?_⟩
  · intro n
    dsimp only
    split
    · exact pos _
    · positivity
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp limit ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
    refine ⟨max (e N) M, fun n hn => ?_⟩
    split
    · rename_i h
      refine hN _ (he.le_iff_le.mp ?_)
      rw [h.choose_spec]
      exact (le_max_left _ _).trans hn
    · exact hM n ((le_max_right _ _).trans hn)
  · intro a
    have h : ∃ a', e a' = e a := ⟨a, rfl⟩
    dsimp only
    rw [dite_eq_left h, he.injective h.choose_spec]

/-- A matching of the stages depends on the clock only from some index on. -/
theorem chronological_congr {E J : Endpoint source} {q : Retention E J} {s s' : ℕ → ℕ} (h : q.chronological s)
    (mono : StrictMono s') (eq : ∀ᶠ a in atTop, s a = s' a) : q.chronological s' := by
  obtain ⟨⟨_, proj, index, rest⟩, pass, skip, one, first, steps⟩ := h
  refine ⟨⟨mono, ?_, ?_, rest⟩, pass, skip, one, first, steps.imp ?_⟩
  · filter_upwards [proj, eq] with a ha e
    rw [← e]; exact ha
  · filter_upwards [index, eq] with a ha e
    rw [← e]; exact ha
  · rintro old new ⟨g, r, stage, ins, step, clock, input⟩
    refine ⟨g, r, stage, ins, step, ?_, input⟩
    filter_upwards [clock, eq] with a ha e
    rw [← e]; exact ha

theorem added_val {E D : Endpoint source} {q : Retention E D} (pass : q.Passive) (i : Fin D.n) :
    i ∉ range q.ordinary ↔ i.val < D.n - E.n := by
  have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
  constructor
  · intro h
    by_contra big
    exact h ⟨⟨i.val - (D.n - E.n), by omega⟩, Fin.ext (by rw [pass.1]; dsimp only; omega)⟩
  · rintro small ⟨j, rfl⟩
    rw [pass.1 j] at small
    omega

section
variable {U : Type} {R : FloorPlan I} {s u : ℕ → ℕ}
  {Z : Fin (I.d + 1) → RealPacketField U R.extension.signature
    R.extension.ordinaryCount R.extension.flag.ordinaryLimit}
  {D : PacketRegimeWitness (Z 0).core} {H : StageHistory source Z D} {p : Retention I H.endpoint}
/-- THE INITIAL ROOM after a nonempty history, with `OnChart` read eventually. Everything except `rows` is what the retest
clause gives: the stages, the insertion, the clock, the added inputs, the width and the ball. -/
theorem retested_room {g : Retention I.first H.endpoint.first} {w : ℕ → ℕ}
    (chron : p.chronological s) (prim : g.Primitive w) (same : p.sameInsertion g) (hu : StrictMono u)
    (clock : ∀ a, H.endpoint.index a = I.index (R.extension.subsequence (u a)))
    (node : p.node = R.extension.oldNode) (free : p.free = R.free) (ord : p.ordinary = R.extension.retainedOrdinary)
    (small : ∀ a j, j ∉ range p.ordinary →
      D.point a (Fin.castAdd R.extension.freeCount j) = R.extension.flag.ordinary (u a) j)
    (large : ∀ a j, j ∉ range p.free →
      D.point a (Fin.natAdd R.extension.ordinaryCount j) =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    (rows : R.addedRows (Z 0).core) (primitive : R.PrimitiveRowsAtStart H.endpoint) {r : ℕ → ℝ}
    (width : ∀ a, r (H.endpoint.index a) = R.value (u a))
    (ball : ∃ c : ℝ, 0 < c ∧ ∃ pw : ℕ, 1 ≤ pw ∧ ∀ᶠ a in atTop, ∀ x : Space H.endpoint.k,
      dist x (H.endpoint.field.freeInput (H.endpoint.anchors.point a)) < c * r (H.endpoint.index a) ^ pw →
      (∀ i, x (p.free i) = H.endpoint.field.freeInput (H.endpoint.anchors.point a) (p.free i)) →
      x ∈ H.endpoint.field.core.freeDomain) : R.initialRoom := by
  have old := R.recover_clock p chron.1 strictMono_id clock
  have point : ∀ᶠ a in atTop, D.point a = Refinement.point R.extension (u a) :=
    old.mono fun a h => point_eq free ord a (u a) h.2.1 (small a) (large a)
  have scales : ∀ᶠ a in atTop, D.flag.scale a = R.extension.flag.sequence.scale (u a) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (point.and old)
    let v (a : ℕ) := a + N
    have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
    have tail := added_scales (hu.comp hv) (reindex D v hv) rows (fun a => (hN (v a) (Nat.le_add_left N a)).1)
      (Eventually.of_forall fun a => scale_eq node (v a) (u (v a)) (hN (v a) (Nat.le_add_left N a)).2.2.1
        (hN (v a) (Nat.le_add_left N a)).2.2.2)
    obtain ⟨M, hM⟩ := eventually_atTop.mp tail
    refine eventually_atTop.mpr ⟨M + N, fun a ha => ?_⟩
    have e := hM (a - N) (by omega)
    have back : v (a - N) = a := by change a - N + N = a; omega
    change D.flag.scale (v (a - N)) = R.extension.flag.sequence.scale (u (v (a - N))) at e
    rwa [back] at e
  have start := chronological_congr chron (R.extension.strictMono.comp hu) (old.mono fun _ h => h.1)
  refine on_retested_chart H p hu node free ord point scales primitive
    (Or.inr ⟨start, start.1.formulas, start.1.leading, g, w, prim, same⟩) ?_
  obtain ⟨c, pos, pw, one, room⟩ := ball
  refine ⟨pw, c, one, pos, ?_⟩
  filter_upwards [room, point] with a inside point
  intro ref x near fixed
  have eq : H.endpoint.field.freeInput (H.endpoint.anchors.point a) = ref := by
    change packetFreeInput (n := R.extension.ordinaryCount) (k := R.extension.freeCount) (D.point a) = ref
    rw [point]
    exact funext fun j => Fin.append_right (R.extension.flag.ordinary (u a))
      (fun l => R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode l)) j
  apply inside x
  · rw [eq, width]
    exact near
  · intro i
    rw [eq, free]
    exact fixed i
end

set_option maxHeartbeats 1600000 in
private theorem typed {R : FloorPlan I} (kept : R.AddedRowsKept) {U₀ : Type} {N₀ d₀ : ℕ} {c₀ : Space N₀}
    {Z₀ : Fin (d₀ + 1) → RealPacketField U₀ R.extension.signature N₀ c₀} {D₀ : PacketRegimeWitness (Z₀ 0).core}
    (H₀ : StageHistory source Z₀ D₀) (g : Retention I.first H₀.endpoint) (s : ℕ → ℕ)
    (size : N₀ - I.first.n = R.extension.ordinaryCount - I.n) (prim : g.Primitive s)
    (node : HEq g.node R.extension.oldNode) (free : HEq g.free R.free)
    (rows : R.primitiveRows (Z₀ 0).core (size ▸ Nat.sub_le N₀ I.first.n)) {u t w : ℕ → ℕ} (hu : StrictMono u) (ht : StrictMono t)
    (hw : StrictMono w) (clock : ∀ a, H₀.endpoint.index (t a) = I.index (R.extension.subsequence (u a)))
    (small : ∀ a (j : Fin N₀), j ∉ range g.ordinary → ∀ l : Fin R.extension.ordinaryCount, j.val = l.val →
      H₀.endpoint.field.ordinaryInput (H₀.endpoint.anchors.point (t a)) j = R.extension.flag.ordinary (u a) l)
    (large : ∀ a (j : Fin R.extension.freeCount), j ∉ range g.free →
      H₀.endpoint.field.freeInput (H₀.endpoint.anchors.point (t a)) j =
        R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode j))
    {U : Type} {M K N d : ℕ} {G : FlagSignature M K} {c : Space N} {Z : Fin (d + 1) → RealPacketField U G N c}
    {D : PacketRegimeWitness (Z 0).core} (H : StageHistory source Z D)
    (frame : (⟨R.extension.scaleCount, R.extension.freeCount, R.extension.signature⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) =
      ⟨M, K, G⟩) (first : H.endpoint.first = H₀.endpoint) (p : Retention I H.endpoint) (anchors : ℕ → ℕ)
    (ins : p.sameInsertion g) (chron : p.chronological anchors) (added : p.KeepsAddedAt H₀.endpoint (t ∘ w)) {r : ℕ → ℝ}
    (ball : p.AddedPowerRoom r) (width : ∀ a, r (I.index (R.extension.subsequence (u a))) = R.value (u a)) : R.initialRoom := by
  cases frame
  have count : I.d = d := chron.count
  subst d
  have shape : N = R.extension.ordinaryCount := R.passive_limit p (ins.2.2.2.symm.trans size)
  subst N
  obtain ⟨ord, lim⟩ := R.same_ordinary H p chron.2.1
  subst c
  have added_rows := kept H₀ g s size prim rows H p anchors (t ∘ w) first ins chron (ht.comp hw) added
  have tick (a : ℕ) : H.endpoint.index a = I.index (R.extension.subsequence ((u ∘ w) a)) := (added a).1.trans (clock (w a))
  obtain ⟨g', prim', same'⟩ : ∃ g' : Retention I.first H.endpoint.first, g'.Primitive s ∧ p.sameInsertion g' := by
    rw [first]
    exact ⟨g, prim, ins⟩
  have receipt : R.PrimitiveRowsAtStart H.endpoint := ⟨U₀,N₀,d₀,c₀,Z₀,D₀,H₀,first,size,rows⟩
  refine retested_room chron prim' same' (hu.comp hw) tick (eq_of_heq (ins.1.symm.trans node))
    (eq_of_heq (ins.2.1.symm.trans free)) ord ?_ ?_ added_rows receipt (fun a => by rw [tick]; exact width (w a)) ball
  · intro a j fresh
    have lt := (added_val chron.2.1 j).mp fresh
    have eqn : N₀ - I.first.n = R.extension.ordinaryCount - I.n := size
    have lt' : j.val < N₀ - I.first.n := by rw [eqn]; exact lt
    let l : Fin N₀ := ⟨j.val, lt'.trans_le (Nat.sub_le _ _)⟩
    exact ((added a).2.1 j l rfl fresh).trans (small (w a) l ((added_val prim.2.2.1 l).mpr lt') j rfl)
  · intro a j fresh
    refine ((added a).2.2 j j rfl fresh).trans (large (w a) j ?_)
    rwa [heq_range I.first_k ins.2.1]

set_option maxHeartbeats 1600000 in
/-- INITIALROOM. The plan's permitted realization, the retest along its clock and the added rows give the initial room. -/
theorem initialRoom_of_retest {R : FloorPlan I} (limit : Tendsto R.value atTop (𝓝 0))
    (permitted : R.Permitted (Segment.identity I) []) (retest : ∀ (J : Endpoint source) (g : Retention I.first J), RetestAlong I J g)
    (kept : R.AddedRowsKept) : R.initialRoom := by
  obtain ⟨U₀, N₀, d₀, c₀, Z₀, D₀, H₀, g, s, size, prim, node, free, rows, u, v, t, hu, hv, ht, _, points, corrected, slice⟩ := permitted
  let e : ℕ → ℕ := fun a => I.index (R.extension.subsequence (u a))
  have he : StrictMono e := I.history.strict.comp (R.extension.strictMono.comp hu)
  obtain ⟨r, rpos, rlim, width⟩ := width_on_clock e he (fun a => R.value (u a)) (fun a => R.positive (u a)) (limit.comp hu.tendsto_atTop)
  obtain ⟨_, reached⟩ := retest H₀.endpoint g s t v prim ht hv (fun a => (points a).2.2.1) corrected r rpos rlim (by
    obtain ⟨pw, c, one, pos, slice⟩ := slice
    refine ⟨c, pos, pw, one, ?_⟩
    filter_upwards [slice] with a room x old near
    have tick : r (H₀.endpoint.index (t a)) = R.value (u a) := by
      rw [(points a).2.2.1.trans (points a).1.symm]
      exact width a
    rw [tick] at near
    have radius : 0 < c * R.value (u a) ^ pw := mul_pos pos (pow_pos (R.positive _) _)
    refine room x ((dist_pi_lt_iff radius).mpr fun i => ?_) fun j => ?_
    · by_cases mem : i ∈ range g.free
      · obtain ⟨l, rfl⟩ := mem
        let j : Fin I.k := ⟨l.val, l.isLt.trans_eq I.first_k⟩
        have eq := old l j rfl
        have place : g.free l = R.free j := heq_apply I.first_k free l j rfl
        have time : R.extension.subsequence (u a) = v a := by
          rw [(points a).2.1, Endpoint.indexAt_self]; rfl
        rw [Real.dist_eq, eq, place, R.old_free, time, sub_self, abs_zero]
        exact radius
      · have q := near i mem
        rw [(points a).2.2.2.2 i mem] at q
        rwa [Real.dist_eq]
    · let l : Fin I.first.k := ⟨j.val, j.isLt.trans_eq I.first_k.symm⟩
      have eq := old l j rfl
      have place : g.free l = R.free j := heq_apply I.first_k free l j rfl
      have time : R.extension.subsequence (u a) = v a := by
        rw [(points a).2.1, Endpoint.indexAt_self]; rfl
      change x (R.free j) = R.extension.flag.sequence.scale (u a) (R.extension.signature.freeNode (R.free j))
      rw [← place, eq, place, R.old_free, time])
  unfold Reached at reached
  obtain ⟨U, M, K, N, d, G, c, Z, D, H, first, p, anchors, w, hw, ins, chron, added, ball⟩ := reached
  have frame := H.endpoint.first_frame
  rw [first] at frame
  have frame' : (⟨R.extension.scaleCount, R.extension.freeCount, R.extension.signature⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) =
    ⟨M, K, G⟩ := frame
  exact typed kept H₀ g s size prim node free rows hu ht hw (fun a => (points a).2.2.1.trans (points a).1.symm)
    (fun a => (points a).2.2.2.1) (fun a => (points a).2.2.2.2) H frame' first p anchors ins chron added ball width
end FloorPlan
end Hilbert16.CleanRoom
#print axioms Hilbert16.CleanRoom.Endpoint.first_frame
#print axioms Hilbert16.CleanRoom.FloorPlan.initialRoom_of_retest
