import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AdmittedRegularCut
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayRoom
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
/-! # Power rooms along points tracking the anchors

A store contains every old room point near the base whose free inputs
are near those of the anchors; a move is read through its Lipschitz
input map; a regular solve contains the erased point of every old room
point near the base; a selection and a correction keep the chart. Hence
the power balls about any sequence of points tracking the anchors pass
from the readings of the points on an earlier chart to the points
themselves, through every operation except a cut. In particular a
corrected chart keeps the room about its own anchors.
Source: `04-calculus.tex:223–241,998–1105`, `05-elimination.tex:96–98,319–332,495–506,870–877`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A frozen slice does not see points that agree eventually. -/
theorem RoomIn.congr_points {n k k₀ : ℕ} {a a' : ℕ → Space (n + k)} {ρ : ℕ → ℝ} {pw : ℕ}
    {free : Fin k₀ → Fin k} {U : Set (Space (n + k))} (room : RoomIn a ρ pw (frozenSlice free a) U)
    (same : ∀ᶠ i in atTop, a' i = a i) : RoomIn a' ρ pw (frozenSlice free a') U := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, same] with i hi hs
  intro y hy
  apply hi
  have hb : y ∈ ball (a i) (c * ρ i ^ pw) := by rw [← hs]; exact hy.1
  refine ⟨hb, fun j => ?_⟩
  rw [← hs]
  exact hy.2 j

/-- Rooms do not see radii that agree eventually. -/
theorem RoomIn.congr_radius {N : ℕ} {a : ℕ → Space N} {ρ ρ' : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U : Set (Space N)} (room : RoomIn a ρ pw slice U)
    (same : ∀ᶠ i in atTop, ρ' i = ρ i) : RoomIn a ρ' pw slice U := by
  obtain ⟨c, hc, ev⟩ := room
  refine ⟨c, hc, ?_⟩
  filter_upwards [ev, same] with i hi hs
  intro y hy
  apply hi
  refine ⟨?_, hy.2⟩
  have := hy.1
  rwa [hs] at this

/-- Points tracking the anchors have ordinary inputs near the base and
free inputs near those of the anchors. -/
theorem Tracks.box {n k : ℕ} {A : ℕ → Space (n + k)} {b : Space n} {x : ℕ → Space (n + k)}
    {t : ℕ → ℕ} (track : Tracks A b x t) {r E : ℝ} (hr : 0 < r) (hE : 0 < E) :
    ∀ᶠ i in atTop, ∀ y : Space (n + k), dist y (x i) < min (r / 2) (E / 2) →
      (∀ j, dist (y (Fin.castAdd k j)) (b j) < r) ∧
      ∀ j, |y (Fin.natAdd n j) - A (t i) (Fin.natAdd n j)| ≤ E := by
  filter_upwards [track.2.1.eventually (ball_mem_nhds b (half_pos hr)), track.2.2 _ (half_pos hE)]
    with i ho hf y hy
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have h1 : dist (y (Fin.castAdd k j)) (x i (Fin.castAdd k j)) < r / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist y (x i) _) (lt_of_lt_of_le hy (min_le_left _ _))
    have h2 : dist (x i (Fin.castAdd k j)) (b j) < r / 2 :=
      lt_of_le_of_lt (dist_le_pi_dist (fun j => x i (Fin.castAdd k j)) b j) (mem_ball.mp ho)
    calc dist (y (Fin.castAdd k j)) (b j)
        ≤ dist (y (Fin.castAdd k j)) (x i (Fin.castAdd k j)) + dist (x i (Fin.castAdd k j)) (b j) :=
          dist_triangle _ _ _
      _ < r := by linarith
  · have h1 : |y (Fin.natAdd n j) - x i (Fin.natAdd n j)| < E / 2 :=
      lt_of_le_of_lt (abs_free_le y (x i) j) (lt_of_lt_of_le hy (min_le_right _ _))
    have h2 := hf j
    calc |y (Fin.natAdd n j) - A (t i) (Fin.natAdd n j)|
        = |(y (Fin.natAdd n j) - x i (Fin.natAdd n j)) + (x i (Fin.natAdd n j) - A (t i) (Fin.natAdd n j))| := by
          rw [sub_add_sub_cancel]
      _ ≤ |y (Fin.natAdd n j) - x i (Fin.natAdd n j)| + |x i (Fin.natAdd n j) - A (t i) (Fin.natAdd n j)| :=
          abs_add_le _ _
      _ ≤ E := by linarith

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A store keeps the rooms about points tracking the anchors. -/
theorem roomIn_absorb_along (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok) {x : ℕ → Space (n + k)} {t : ℕ → ℕ}
    (track : Tracks B.point b x t) {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn x ρ power slice (Y 0).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ power slice (Stage.store Y B f ok stored 0).core.realDomain := by
  obtain ⟨r₀, hr₀, box⟩ := room_of_restriction (Stage.store_restriction Y B f ok H.ready stored) B 1
  refine RoomIn.of_map id tendsto_id room (fun _ y => y) one_pos
    (Eventually.of_forall fun i y _ => by rw [one_mul]; exact le_rfl)
    (Eventually.of_forall fun i y hy => hy) ?_ unit
  refine ⟨min (r₀ / 2) (1 / 2), lt_min (half_pos hr₀) (half_pos one_pos), ?_⟩
  filter_upwards [track.1.eventually box, track.box hr₀ one_pos] with i hb ht y _ hd hy
  obtain ⟨o, fr⟩ := ht y hd
  exact hb y hy o fr

/-- A move keeps the rooms about any points, read through its input
map, on frozen slices of the same free inputs. -/
theorem roomIn_move_along {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    {x : ℕ → Space (l + k)} {k' : ℕ} (free : Fin k' → Fin k) {ρ : ℕ → ℝ} {power : ℕ}
    (room : RoomIn (M.input k ∘ x) ρ power (frozenSlice free (M.input k ∘ x)) (Y 0).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ power (frozenSlice free x) (M.slots Y ok 0).core.realDomain := by
  obtain ⟨L, hL, lip⟩ := M.input_lipschitz (k := k)
  refine RoomIn.of_map id tendsto_id room (fun _ y => M.input k y) hL
    (Eventually.of_forall fun i y _ => lip _ _) ?_
    ⟨1, one_pos, Eventually.of_forall fun i y _ _ hy => (Move.room_iff M Y ok 0 y).mpr hy⟩ unit
  refine Eventually.of_forall fun i y hy j => ?_
  change M.input k y (Fin.natAdd n (free j)) = M.input k (x i) (Fin.natAdd n (free j))
  rw [Move.free, Move.free]
  exact hy j

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A regular solve keeps the rooms about points whose solved readings
track the anchors, on frozen slices of the same free inputs. -/
theorem roomIn_implicit_along (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) {x : ℕ → Space (n + k)} {t : ℕ → ℕ}
    (track : Tracks B.point (Fin.append b u) (((Stage.solveWithRaws Y B idx H.ready reg).get ok).input ∘ x) t)
    {k' : ℕ} (free : Fin k' → Fin k) {ρ : ℕ → ℝ} {power : ℕ}
    (room : RoomIn (((Stage.solveWithRaws Y B idx H.ready reg).get ok).input ∘ x) ρ power
      (frozenSlice free (((Stage.solveWithRaws Y B idx H.ready reg).get ok).input ∘ x)) (Y 0).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ power (frozenSlice free x)
      (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core.realDomain := by
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  have erase (y : Space (n + k)) : eraseGraphState (J.input y) = y := by
    funext j
    induction j using Fin.addCases with
    | left j => simp [Stage.Solution.input, realOrdinaryGraphInput, eraseGraphState, packetOrdinaryInput]
    | right j => simp [Stage.Solution.input, realOrdinaryGraphInput, eraseGraphState, packetFreeInput]
  have graph (y : Space (n + k)) : J.input y = realOrdinaryGraphInput y (Stage.graphState (J.input y)) := by
    conv_lhs => rw [← Stage.graphInput_erase (J.input y)]
    rw [erase]
  let g : ℕ → Space (n + k) → Space ((n + q) + k) := fun i y =>
    realOrdinaryGraphInput y (Stage.graphState (J.input (x i)))
  have near (i : ℕ) (y : Space (n + k)) : dist (g i y) (J.input (x i)) ≤ dist y (x i) := by
    have hx := graph (x i)
    calc dist (g i y) (J.input (x i))
        = dist (g i y) (realOrdinaryGraphInput (x i) (Stage.graphState (J.input (x i)))) := congrArg _ hx
      _ ≤ dist y (x i) := dist_graphInput_le y (x i) _
  obtain ⟨r₀, hr₀, box⟩ := J.room_near B 1
  refine RoomIn.of_map id tendsto_id room g one_pos ?_ ?_ ?_ unit
  · refine Eventually.of_forall fun i y _ => ?_
    rw [one_mul]
    exact near i y
  · refine Eventually.of_forall fun i y hy j => ?_
    change realOrdinaryGraphInput y (Stage.graphState (J.input (x i))) (Fin.natAdd (n + q) (free j)) =
      J.input (x i) (Fin.natAdd (n + q) (free j))
    rw [graph (x i)]
    simp only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
    exact hy j
  · refine ⟨min (r₀ / 2) (1 / 2), lt_min (half_pos hr₀) (half_pos one_pos), ?_⟩
    filter_upwards [track.1.eventually box, track.box hr₀ one_pos] with i hb ht y _ hd hy
    obtain ⟨o, fr⟩ := ht (g i y) (lt_of_le_of_lt (near i y) hd)
    have mem := hb (g i y) hy o fr
    have e : eraseGraphState (g i y) = y := erase_graphInput y _
    rw [e] at mem
    exact mem

end solve

end StageHistory

/-- One operation other than a cut carries the power room about the
readings of points tracking the anchors to the points themselves. -/
theorem ActualStep.room_along {U V : Endpoint source} {j : Instruction} (h : ActualStep U V j)
    (allowed : j.KeepsRoom ∨ j = .adjust) (g : U.Earlier V) {x : ℕ → Space (V.n + V.k)} {t : ℕ → ℕ}
    (track : Tracks V.anchors.point V.b x t) (inside : ∀ᶠ a in atTop, x a ∈ V.field.core.realDomain)
    {k₀ : ℕ} (free : Fin k₀ → Fin U.k) (free' : Fin k₀ → Fin V.k)
    (hfree : ∀ i, (free' i).val = (free i).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn (U.inputAt V g ∘ x) ρ pw (frozenSlice free (U.inputAt V g ∘ x)) U.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ pw (frozenSlice free' x) V.field.core.realDomain := by
  have trackU := g.tracks track inside
  cases h with
  | absorb U f adm ok pos can =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : U.inputAt (U.history.absorb f adm ok pos can).endpoint g = id :=
      U.history.absorb_inputAt f adm ok pos can g
    rw [e] at room trackU
    exact U.history.roomIn_absorb_along f adm ok pos can (x := x) trackU room unit
  | move U M ok points =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : U.inputAt (U.afterMove M ok points) g = M.input U.k := U.history.move_inputAt M ok points g
    rw [e] at room
    exact StageHistory.roomIn_move_along M ok free room unit
  | solve H idx reg ok s strict along =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e := H.implicit_inputAt idx reg ok s strict along g
    rw [e] at room trackU
    exact H.roomIn_implicit_along idx reg ok trackU free room unit
  | adjust U offset small fixed ok =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have path : (U.adjustCoordinates offset small fixed ok).path = Position.append U U.path .adjust id id := by
      cases U
      rfl
    have e : U.inputAt (U.adjustCoordinates offset small fixed ok) g = id :=
      (Endpoint.at_last_step path).choose_spec.1
    rw [e] at room
    exact room
  | narrow =>
    rcases allowed with bad | bad
    · exact bad.elim
    · cases bad
  | select U s grows =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : U.inputAt (U.selectAnchors s grows) g = id := U.history.subsequence_inputAt s grows g
    rw [e] at room
    exact room

/-- A replayed operation is of the same kind as the original one, so a
replay of operations keeping rooms and of corrections consists of such
operations. -/
theorem Retention.Trace.keepsRoomOrAdjust {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js)
    (allowed : ∀ i ∈ is, i.KeepsRoom ∨ i = .adjust) : ∀ j ∈ js, j.KeepsRoom ∨ j = .adjust := by
  induction h with
  | nil => intro j hj; cases hj
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record rest ih =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · have hi := allowed i (by simp)
      rcases record.1 with ⟨_,hi',hj⟩ | ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,hi',hj⟩ |
        ⟨_,_,_,_,hi',hj,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi',hj,_⟩ |
        ⟨_,_,_,_,hi',hj,_,_⟩ | ⟨hi',hj⟩ | ⟨hi',hj⟩
      all_goals (rw [hi'] at hi; rw [hj]
                 first
                 | exact Or.inl trivial
                 | exact Or.inr rfl
                 | (rcases hi with hi | hi
                    · exact hi.elim
                    · cases hi))
    · exact ih (fun i hi => allowed i (by simp [hi])) j' hj'
  | selected actual passive same _ _ _ rest ih =>
    intro j' hj'
    rcases List.mem_cons.mp hj' with rfl | hj'
    · exact Or.inl trivial
    · exact ih allowed j' hj'

set_option maxHeartbeats 4000000 in
/-- A replayed continuation of operations keeping rooms and of
corrections carries the power room about the readings of points
tracking the anchors of its end to the points themselves. -/
theorem Retention.Trace.room_along {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js)
    (allowed : ∀ j ∈ js, j.KeepsRoom ∨ j = .adjust) (g : D.Earlier D')
    (x : ℕ → Space (D'.n + D'.k)) {t : ℕ → ℕ} (track : Tracks D'.anchors.point D'.b x t)
    (inside : ∀ᶠ a in atTop, x a ∈ D'.field.core.realDomain)
    {k₀ : ℕ} (free : Fin k₀ → Fin D.k) (free' : Fin k₀ → Fin D'.k)
    (hfree : ∀ i, (free' i).val = (free i).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn (D.inputAt D' g ∘ x) ρ pw (frozenSlice free (D.inputAt D' g ∘ x)) D.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn x ρ pw (frozenSlice free' x) D'.field.core.realDomain := by
  induction h with
  | @nil E D p =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : D.inputAt D g = id := Endpoint.inputAt_refl g
    rw [e] at room
    exact room
  | @cons E D E₁ D₁ E' D' p q r i j is js actual _ record rest ih =>
    have step := record.2.1
    have n₁ : D.Earlier D₁ := step.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have counts := step.counts
    let free₁ : Fin k₀ → Fin D₁.k := fun i => ⟨(free i).val, by rw [counts.2]; exact (free i).isLt⟩
    have track₁ := n₂.tracks track inside
    have inside₁ : ∀ᶠ a in atTop, (D₁.inputAt D' n₂ ∘ x) a ∈ D₁.field.core.realDomain :=
      inside.mono fun a ha => n₂.inside _ ha
    have e : D.inputAt D' g = D.inputAt D₁ n₁ ∘ D₁.inputAt D' n₂ := Endpoint.inputAt_trans n₁ n₂
    rw [e, Function.comp_assoc] at room
    have room₁ := step.room_along (allowed j (by simp)) n₁ track₁ inside₁ free free₁ (fun _ => rfl) room unit
    exact ih (fun j hj => allowed j (by simp [hj])) n₂ x track inside free₁ free' (fun i => hfree i) room₁
  | @selected E D D₁ E' D' p q r l is js actual _ _ _ _ _ rest ih =>
    have n₁ : D.Earlier D₁ := actual.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have counts := actual.counts
    let free₁ : Fin k₀ → Fin D₁.k := fun i => ⟨(free i).val, by rw [counts.2]; exact (free i).isLt⟩
    have track₁ := n₂.tracks track inside
    have inside₁ : ∀ᶠ a in atTop, (D₁.inputAt D' n₂ ∘ x) a ∈ D₁.field.core.realDomain :=
      inside.mono fun a ha => n₂.inside _ ha
    have e : D.inputAt D' g = D.inputAt D₁ n₁ ∘ D₁.inputAt D' n₂ := Endpoint.inputAt_trans n₁ n₂
    rw [e, Function.comp_assoc] at room
    have room₁ := actual.room_along (Or.inl trivial) n₁ track₁ inside₁ free free₁ (fun _ => rfl) room unit
    exact ih (fun j hj => allowed j (by simp [hj])) n₂ x track inside free₁ free' (fun i => hfree i) room₁

/-- The power room of the replaying chart passes to the anchors of the end
of a replayed continuation of operations keeping rooms and of
corrections, on the composed index map, when the end keeps the anchors. -/
theorem Retention.Trace.room_kept {E D E' D' : Endpoint source} {p : Retention E D}
    {r : Retention E' D'} {is js : List Instruction} (h : p.Trace r is js)
    (allowed : ∀ j ∈ js, j.KeepsRoom ∨ j = .adjust) (g : D.Earlier D') (kept : D.AnchorsKept D' g)
    {k₀ : ℕ} (free : Fin k₀ → Fin D.k) (free' : Fin k₀ → Fin D'.k)
    (hfree : ∀ i, (free' i).val = (free i).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn D.anchors.point ρ pw (frozenSlice free D.anchors.point) D.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn D'.anchors.point (ρ ∘ D.indexAt D' g) pw (frozenSlice free' D'.anchors.point)
      D'.field.core.realDomain := by
  have hσ := (Endpoint.indexAt_strictMono g).tendsto_atTop
  have moved : RoomIn (D.anchors.point ∘ D.indexAt D' g) (ρ ∘ D.indexAt D' g) pw
      (frozenSlice free (D.anchors.point ∘ D.indexAt D' g)) D.field.core.realDomain :=
    room.reindex hσ
  have read : RoomIn (D.inputAt D' g ∘ D'.anchors.point) (ρ ∘ D.indexAt D' g) pw
      (frozenSlice free (D.inputAt D' g ∘ D'.anchors.point)) D.field.core.realDomain :=
    moved.congr_points (kept.mono fun a ha => ha)
  exact h.room_along allowed g D'.anchors.point (Tracks.self tendsto_id D'.anchors.ordinary_converges)
    (Eventually.of_forall D'.anchors.admissible) free free' hfree read (hσ.eventually unit)

#print axioms StageHistory.roomIn_absorb_along
#print axioms StageHistory.roomIn_move_along
#print axioms StageHistory.roomIn_implicit_along
#print axioms ActualStep.room_along
#print axioms Retention.Trace.keepsRoomOrAdjust
#print axioms Retention.Trace.room_along
#print axioms Retention.Trace.room_kept

end Hilbert16.CleanRoom
