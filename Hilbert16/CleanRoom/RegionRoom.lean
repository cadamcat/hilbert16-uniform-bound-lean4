import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Rooms about the anchors through single steps

The cut power balls about the anchors lie in the room of a chart. A
store keeps this, since its restriction contains every old room point
near the base whose free inputs are near those of the anchors. A move
keeps it, since its room is read through its affine input map. A regular
solve keeps it, since its room contains the erased point of every old
room point near the anchors. Only the radius shrinks, by a fixed factor.
Source: `04-calculus.tex:223–241,998–1105`, `05-elimination.tex:96–98,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Pull the rooms back along maps that move the cut balls of the new
points into those of the old ones and send nearby points of the old room
into the new room. -/
theorem RoomIn.of_map {N N' : ℕ} {a : ℕ → Space N} {a' : ℕ → Space N'} {ρ : ℕ → ℝ}
    {power : ℕ} {slice : ℕ → Set (Space N)} {slice' : ℕ → Set (Space N')}
    {U : Set (Space N)} {U' : Set (Space N')} (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
    (room : RoomIn a ρ power slice U) (g : ℕ → Space N' → Space N) {L : ℝ} (hL : 0 < L)
    (near : ∀ᶠ i in atTop, ∀ y ∈ slice' i, dist (g i y) (a (σ i)) ≤ L * dist y (a' i))
    (into : ∀ᶠ i in atTop, ∀ y ∈ slice' i, g i y ∈ slice (σ i))
    (back : ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in atTop, ∀ y ∈ slice' i, dist y (a' i) < r →
      g i y ∈ U → y ∈ U')
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn a' (ρ ∘ σ) power slice' U' := by
  obtain ⟨c, hc, ev⟩ := room
  obtain ⟨r, hr, evb⟩ := back
  refine ⟨min (c / L) (r / 2), lt_min (div_pos hc hL) (half_pos hr), ?_⟩
  filter_upwards [hσ.eventually ev, near, into, evb, hσ.eventually unit]
    with i hU hnear hinto hback hu y hy
  have scale0 : 0 ≤ ρ (σ i) ^ power := pow_nonneg hu.1 power
  have scale1 : ρ (σ i) ^ power ≤ 1 := pow_le_one₀ hu.1 hu.2
  have d : dist y (a' i) < min (c / L) (r / 2) * ρ (σ i) ^ power := hy.1
  have d1 : dist y (a' i) < r := by
    have : min (c / L) (r / 2) * ρ (σ i) ^ power ≤ r / 2 :=
      calc min (c / L) (r / 2) * ρ (σ i) ^ power ≤ r / 2 * 1 :=
            mul_le_mul (min_le_right _ _) scale1 scale0 (by positivity)
        _ = r / 2 := mul_one _
    linarith
  refine hback y hy.2 d1 (hU ⟨?_, hinto y hy.2⟩)
  show dist (g i y) (a (σ i)) < c * ρ (σ i) ^ power
  calc dist (g i y) (a (σ i)) ≤ L * dist y (a' i) := hnear y hy.2
    _ < L * (min (c / L) (r / 2) * ρ (σ i) ^ power) := mul_lt_mul_of_pos_left d hL
    _ ≤ L * (c / L * ρ (σ i) ^ power) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) scale0) hL.le
    _ = c * ρ (σ i) ^ power := by field_simp

/-- Points near the anchors have ordinary inputs near the base. -/
theorem ordinary_near_of_anchor {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore T F n b} (A : PacketRegimeWitness C) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in atTop, ∀ y : Space (n + k), dist y (A.point q) < r / 2 →
      ∀ j, dist (y (Fin.castAdd k j)) (b j) < r := by
  filter_upwards [A.ordinary_converges.eventually (ball_mem_nhds b (half_pos hr))] with q hq y hy j
  have h1 : dist (y (Fin.castAdd k j)) (A.point q (Fin.castAdd k j)) ≤ dist y (A.point q) :=
    dist_le_pi_dist y (A.point q) _
  have h2 : dist (A.point q (Fin.castAdd k j)) (b j) < r / 2 :=
    lt_of_le_of_lt (dist_le_pi_dist (fun j => A.point q (Fin.castAdd k j)) b j) hq
  calc dist (y (Fin.castAdd k j)) (b j)
      ≤ dist (y (Fin.castAdd k j)) (A.point q (Fin.castAdd k j)) +
        dist (A.point q (Fin.castAdd k j)) (b j) := dist_triangle _ _ _
    _ < r := by linarith

/-- A free input moves no more than the point. -/
theorem abs_free_le {n k : ℕ} (x y : Space (n + k)) (i : Fin k) :
    |x (Fin.natAdd n i) - y (Fin.natAdd n i)| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y _

/-- The input map of a move is Lipschitz. -/
theorem Move.input_lipschitz {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Space (l + k), dist (M.input k x) (M.input k y) ≤ L * dist x y := by
  cases M with
  | affine b c Λ =>
    let T := ordinaryBlockLinear k Λ.toContinuousLinearMap
    refine ⟨‖T‖ + 1, by positivity, fun x y => ?_⟩
    simp only [Move.input, affinePacketInput, dist_eq_norm]
    rw [add_sub_add_left_eq_sub, ← map_sub]
    calc ‖T (x - y)‖ ≤ ‖T‖ * ‖x - y‖ := T.le_opNorm _
      _ ≤ (‖T‖ + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  | passive b r u conv =>
    refine ⟨1, one_pos, fun x y => ?_⟩
    rw [one_mul]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    simp only [Move.input, passiveInputProjection, coordinateSelector_apply]
    exact dist_le_pi_dist x y _
  | «section» n =>
    refine ⟨1, one_pos, fun x y => ?_⟩
    rw [one_mul]
    refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
    induction i using Fin.addCases with
    | left j =>
      induction j using Fin.lastCases with
      | last => simp only [Move.input, Move.insert, Fin.append_left, Fin.snoc_last, dist_self,
          dist_nonneg]
      | cast j =>
        simp only [Move.input, Move.insert, Fin.append_left, Fin.snoc_castSucc]
        exact dist_le_pi_dist x y _
    | right j =>
      simp only [Move.input, Move.insert, Fin.append_right]
      exact dist_le_pi_dist x y _

/-- Erasing a reinserted unknown gives the point back. -/
theorem erase_graphInput {n q k : ℕ} (y : Space (n + k)) (z : Space q) :
    eraseGraphState (realOrdinaryGraphInput y z : Space ((n + q) + k)) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [eraseGraphState, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput,
      Fin.append_left, Fin.append_right]

/-- Reinserting the same unknown moves no point further. -/
theorem dist_graphInput_le {n q k : ℕ} (y y' : Space (n + k)) (z : Space q) :
    dist (realOrdinaryGraphInput y z : Space ((n + q) + k)) (realOrdinaryGraphInput y' z) ≤
      dist y y' := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left l =>
      simp only [realOrdinaryGraphInput, packetOrdinaryInput, Fin.append_left]
      exact dist_le_pi_dist y y' _
    | right l =>
      simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right, dist_self]
      exact dist_nonneg
  | right j =>
    simp only [realOrdinaryGraphInput, packetFreeInput, Fin.append_right]
    exact dist_le_pi_dist y y' _

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

section plain

variable {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A store keeps the rooms about the anchors, along its tail. -/
theorem roomIn_absorb (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (stored : Stage.canStore Y B f ok) {ρ : ℕ → ℝ} {power : ℕ}
    {slice : ℕ → Set (Space (n + k))}
    (room : RoomIn B.point ρ power slice (Y 0).core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn (H.absorb f adm ok pos stored).endpoint.anchors.point
      (ρ ∘ fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose) power
      (slice ∘ fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose)
      (Stage.store Y B f ok stored 0).core.realDomain := by
  have anchors := H.absorb_anchors f adm ok pos stored
  generalize (Stage.store_tail Y B f ok H.ready stored).choose = t at anchors ⊢
  have hσ : Tendsto (fun a => a + t) atTop atTop := tendsto_add_atTop_nat t
  obtain ⟨r₀, hr₀, box⟩ :=
    room_of_restriction (Stage.store_restriction Y B f ok H.ready stored) B 1
  refine RoomIn.of_map (fun a => a + t) hσ room (fun _ y => y) one_pos ?_ ?_ ?_ unit
  · exact Eventually.of_forall fun i y _ => by rw [one_mul, anchors i]; exact le_rfl
  · exact Eventually.of_forall fun i y hy => hy
  · refine ⟨min (r₀ / 2) 1, lt_min (half_pos hr₀) one_pos, ?_⟩
    filter_upwards [hσ.eventually box, hσ.eventually (ordinary_near_of_anchor B hr₀)]
      with i hb ho y _ hd hy
    rw [anchors i] at hd
    refine hb y hy (ho y (lt_of_lt_of_le hd (min_le_left _ _))) fun j => ?_
    exact (abs_free_le y _ j).trans (lt_of_lt_of_le hd (min_le_right _ _)).le

/-- A move keeps the rooms about the anchors on slices it reads into
the old ones. -/
theorem roomIn_move {l : ℕ} {c : Space l} (M : Move b c) (ok : (M.calculate Y).isSome)
    (points : RegimeAt (M.slots Y ok 0).core (M.sample k B.point))
    (kept : ∀ a, M.input k (M.sample k B.point a) = B.point a)
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space (n + k))}
    {slice' : ℕ → Set (Space (l + k))}
    (room : RoomIn B.point ρ power slice (Y 0).core.realDomain)
    (into : ∀ᶠ i in atTop, ∀ y ∈ slice' i, M.input k y ∈ slice i)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn (H.move M ok points).endpoint.anchors.point ρ power slice'
      (M.slots Y ok 0).core.realDomain := by
  obtain ⟨L, hL, lip⟩ := M.input_lipschitz (k := k)
  have anchors := H.move_anchors M ok points
  refine RoomIn.of_map id tendsto_id room (fun _ y => M.input k y) hL ?_ into ?_ unit
  · refine Eventually.of_forall fun i y _ => ?_
    show dist (M.input k y) (B.point i) ≤ L * dist y ((H.move M ok points).endpoint.anchors.point i)
    rw [anchors]
    calc dist (M.input k y) (B.point i)
        = dist (M.input k y) (M.input k (M.sample k B.point i)) := by rw [kept]
      _ ≤ L * dist y (M.sample k B.point i) := lip _ _
  · exact ⟨1, one_pos, Eventually.of_forall fun i y _ _ hy => (Move.room_iff M Y ok 0 y).mpr hy⟩

end plain

section solve

variable {q : ℕ} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

/-- A regular solve keeps the rooms about the anchors, along its
subsequence, on slices whose reinserted points lie in the old ones. -/
theorem roomIn_implicit (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space ((n + q) + k))}
    {slice' : ℕ → Set (Space (n + k))}
    (room : RoomIn B.point ρ power slice (Y 0).core.realDomain)
    (into : ∀ᶠ i in atTop, ∀ y ∈ slice' i,
      realOrdinaryGraphInput y (Stage.graphState (B.point (s i))) ∈ slice (s i))
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn (H.implicit idx reg ok s strict along).endpoint.anchors.point (ρ ∘ s) power slice'
      (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core.realDomain := by
  obtain ⟨r₀, hr₀, box⟩ := ((Stage.solveWithRaws Y B idx H.ready reg).get ok).room_near B 1
  have hs : Tendsto s atTop atTop := strict.tendsto_atTop
  have anchors := H.implicit_anchors idx reg ok s strict along
  have lift : ∀ i, realOrdinaryGraphInput (eraseGraphState (B.point (s i)))
      (Stage.graphState (B.point (s i))) = B.point (s i) := fun i => Stage.graphInput_erase _
  have step : ∀ (i : ℕ) (y : Space (n + k)),
      dist (realOrdinaryGraphInput y (Stage.graphState (B.point (s i)))) (B.point (s i)) ≤
        dist y (eraseGraphState (B.point (s i))) := fun i y => by
    have e := dist_graphInput_le (n := n) (q := q) (k := k) y (eraseGraphState (B.point (s i)))
      (Stage.graphState (B.point (s i)))
    rwa [lift i] at e
  rw [anchors]
  refine RoomIn.of_map s hs room
    (fun i y => realOrdinaryGraphInput y (Stage.graphState (B.point (s i)))) one_pos ?_ into ?_ unit
  · exact Eventually.of_forall fun i y _ => (step i y).trans (one_mul _).symm.le
  · refine ⟨min (r₀ / 2) 1, lt_min (half_pos hr₀) one_pos, ?_⟩
    filter_upwards [hs.eventually box, hs.eventually (ordinary_near_of_anchor B hr₀)]
      with i hb ho y _ hd hy
    have hx : dist (realOrdinaryGraphInput y (Stage.graphState (B.point (s i)))) (B.point (s i)) <
        min (r₀ / 2) 1 := lt_of_le_of_lt (step i y) hd
    have mem := hb _ hy (ho _ (lt_of_lt_of_le hx (min_le_left _ _))) fun j =>
      (abs_free_le _ _ j).trans (lt_of_lt_of_le hx (min_le_right _ _)).le
    exact Eq.mp (congrArg (· ∈ (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core.realDomain)
      (erase_graphInput (n := n) (q := q) (k := k) y (Stage.graphState (B.point (s i))))) mem

end solve

end StageHistory

#print axioms RoomIn.of_map
#print axioms ordinary_near_of_anchor
#print axioms Move.input_lipschitz
#print axioms erase_graphInput
#print axioms dist_graphInput_le
#print axioms StageHistory.roomIn_absorb
#print axioms StageHistory.roomIn_move
#print axioms StageHistory.roomIn_implicit

end Hilbert16.CleanRoom
