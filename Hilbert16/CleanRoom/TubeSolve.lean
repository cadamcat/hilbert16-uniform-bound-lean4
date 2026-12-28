import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.EquationBall
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixNear
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialGeometry
import Hilbert16.CleanRoom.TrialSolve
/-! # The trial tube of a regular solve on an admitted power domain

Near a solved anchor the actual graph point lies near the indexed
earlier anchor. A fixed small change of the unknown stays within the
regular ball and within the neighborhood of bounded field derivatives.
Both bounds therefore hold on trial tubes of every nonnegative power.
Source: `05-elimination.tex:319–332,425–435,528–573,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K l q d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space l} {u : Space q}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag G (l + q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core} {X I E : Endpoint source}

theorem freezeAt_graph_input (C : Segment X I E) (H : StageHistory source Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (z y : Space (l + K))
    (fixed : C.freezeAt (H.implicit idx reg ok s strict along).endpoint z y = y)
    (w v : Space q) :
    C.freezeAt H.endpoint (realOrdinaryGraphInput z w) (realOrdinaryGraphInput y v) =
      realOrdinaryGraphInput y v := by
  classical
  funext j
  change Fin ((l + q) + K) at j
  induction j using Fin.addCases with
  | left j =>
    have ne : ¬ ∃ i, (Fin.castAdd K j).val = H.endpoint.n + (C.retention.free i).val := by
      rintro ⟨i, hi⟩
      change j.val = l + q + (C.retention.free i).val at hi
      omega
    exact ite_eq_right ne
  | right j =>
    have same : (∃ i, (Fin.natAdd (l + q) j).val = H.endpoint.n + (C.retention.free i).val) ↔
        (∃ i, (Fin.natAdd l j).val =
          (H.implicit idx reg ok s strict along).endpoint.n + (C.retention.free i).val) := by
      change (∃ i, l + q + j.val = l + q + (C.retention.free i).val) ↔
        (∃ i, l + j.val = l + (C.retention.free i).val)
      simp only [Nat.add_right_inj]
    by_cases h : ∃ i, (Fin.natAdd (l + q) j).val = H.endpoint.n + (C.retention.free i).val
    · have eq := congrFun fixed (Fin.natAdd l j)
      unfold freezeAt at eq ⊢
      erw [ite_eq_left (same.mp h)] at eq
      erw [ite_eq_left h]
      change z (Fin.natAdd l j) = y (Fin.natAdd l j) at eq
      change realOrdinaryGraphInput z w (Fin.natAdd (l + q) j) =
        realOrdinaryGraphInput y v (Fin.natAdd (l + q) j)
      simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
      exact eq
    · exact ite_eq_right h

set_option maxHeartbeats 1000000 in
theorem tube_of_implicit (C : Segment X I E) (H : StageHistory source Y B)
    (idx : Fin q → Fin (d + 1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (strict : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a))))
    (ρ : ℕ → ℝ) (order : ℕ) (D : PrefixData I) (i : ℕ)
    (old : I.Earlier (H.implicit idx reg ok s strict along).endpoint)
    (tail : (H.implicit idx reg ok s strict along).endpoint.Earlier E)
    (unit : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (room : C.HitRoom (H.implicit idx reg ok s strict along).endpoint tail ρ
      (D.powers (i + 1)).availableSource) :
    C.Tube H.endpoint (H.implicit idx reg ok s strict along).endpoint ρ order D i l idx := by
  let V := (H.implicit idx reg ok s strict along).endpoint
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  have g := H.implicit_earlier idx reg ok s strict along
  have inp := H.implicit_inputAt idx reg ok s strict along g
  have clock := H.implicit_indexAt idx reg ok s strict along g
  obtain ⟨r, F₀, hr, hF, jets⟩ :=
    C.equation_jet_bound (U := H.endpoint) idx rfl (max order 2)
  obtain ⟨δ, hδ, close⟩ := g.near_anchors (half_pos hr)
  obtain ⟨c₀, hc₀, dom⟩ := room
  let R := J.1.problem.radius
  let B₀ := 2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖
  have hR : 0 < R := J.1.problem.radius_positive
  have tr := tail.tracks_anchors
  let z := C.hitAt V tail
  let time := V.indexAt E tail
  have move : ∀ᶠ a in atTop, dist (z a) (V.anchors.point (time a)) < δ / 2 := by
    have e := (tr.tendsto_sub V.anchors.ordinary_converges).norm
    rw [norm_zero] at e
    simp only [dist_eq_norm]
    exact e.eventually (gt_mem_nhds (half_pos hδ))
  have h₁ := lt_min hc₀ (half_pos hδ)
  have h₂ := lt_min (half_pos hR) (half_pos hr)
  have h₃ : 0 < max F₀ B₀ := hF.trans_le (le_max_left _ _)
  refine ⟨old, g, tail, rfl, rfl, min c₀ (δ / 2), min (R / 2) (r / 2), max F₀ B₀, h₁, h₂, h₃, ?_⟩
  filter_upwards [dom, move, tr.1.eventually close,
    tr.1.eventually (strict.tendsto_atTop.eventually jets),
    unit] with a ha hd hn hj hu
  dsimp only
  intro y hy
  let w := C.hitScale ρ a

  have le (p : ℕ) : w ^ p ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have cost (p : ℕ) : max F₀ B₀ ≤ max F₀ B₀ * (w ^ p)⁻¹ :=
    le_mul_of_one_le_right h₃.le ((one_le_inv₀ (pow_pos hu.1 p)).mpr (le p))
  have mem : y ∈ region z (C.hitScale ρ) (D.powers (i + 1)).availableSource
      (C.hitSlice V tail) (min c₀ (δ / 2)) a := hy
  have inside := ha (mem_region_of_le (pow_nonneg hu.1.le _) (min_le_left _ _) mem)
  have src := J.source_of_scalar inside
  have dz : dist y (z a) < δ / 2 :=
    lt_of_lt_of_le hy.1 ((mul_le_of_le_one_right h₁.le (le _)).trans (min_le_right _ _))
  have d₀ : dist y (V.anchors.point (time a)) < δ :=
    (dist_triangle y (z a) _).trans_lt ((add_lt_add dz hd).trans_eq (add_halves δ))
  have d₁ := hn y inside d₀
  rw [inp, clock] at d₁
  refine ⟨inside, ?_, fun t ht => ?_⟩
  · rw [inp]
    exact funext fun j => J.equations_zero inside j
  · let v := J.2.1.value y + t
    have dt : ‖t‖ ≤ min (R / 2) (r / 2) := ht.trans (mul_le_of_le_one_right h₂.le (le _))
    have ball : v ∈ closedBall J.1.problem.root J.1.problem.radius := by
      have root := mem_closedBall.mp (J.2.1.inside y src)
      have d : dist v (J.2.1.value y) = ‖t‖ := by rw [dist_eq_norm]; simp [v]
      refine mem_closedBall.mpr ((dist_triangle _ (J.2.1.value y) _).trans ?_)
      rw [d]
      exact (add_le_add (dt.trans (min_le_left _ _)) root).trans_eq (add_halves R)
    have near : dist (realOrdinaryGraphInput y v) (B.point (s (time a))) < r := by
      have d₂ : dist (realOrdinaryGraphInput y v) (J.input y) ≤ r / 2 :=
        (graph_trial_dist y (J.2.1.value y) t).trans (dt.trans (min_le_right _ _))
      exact lt_of_le_of_lt (dist_triangle _ (J.input y) _)
        ((add_lt_add_of_le_of_lt d₂ d₁).trans_eq (add_halves r))
    obtain ⟨good, inv, norm⟩ := H.graph_trial_inverse J src ball
    have frozen := C.freezeAt_graph_input H idx reg ok s strict along (z a) y hy.2 (J.2.1.value (z a)) v
    have hit : H.endpoint.inputAt V g y = realOrdinaryGraphInput y (J.2.1.value y) :=
      congrFun inp _
    have atCenter : H.endpoint.inputAt V g (z a) =
        realOrdinaryGraphInput (z a) (J.2.1.value (z a)) := congrFun inp _
    erw [hit, H.graph_trial_values, H.graph_trial_point, atCenter]
    exact ⟨good, fun j hj1 hjo => (hj _ good near _ frozen j hj1 hjo).trans
      ((le_max_left _ _).trans (cost _)), inv, norm.trans ((le_max_right _ _).trans (cost _))⟩

#print axioms freezeAt_graph_input
#print axioms tube_of_implicit

end Hilbert16.CleanRoom.Segment
