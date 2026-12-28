import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftSubRooms
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthSubRooms
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ThinnerRooms
import Hilbert16.CleanRoom.Tools.JointLawAngularResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FamilyCertificate
/-! # Thinner rooms of a response family

The angular rooms of a finite request can be thinned over their sides, and the first rooms can be cut below the real ray,
without a change of the good contours, the sides, the collars or the determinations. The new rooms have any larger buffer
power, and the first rooms reach below the ray only to a given positive depth. A narrowed response keeps its estimates
on the thinner rooms.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The lower edge of the first rooms after one column: it leaves the real ray at the column and stays within a given
positive depth. Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`. -/
def rayEdge (start : ℝ) (depth : ℝ → ℝ) (u : ℝ) : ℝ := if u ≤ start then 0 else -min (depth u) (u - start)

theorem rayEdge_continuous {start : ℝ} {depth : ℝ → ℝ} (continuous : ContinuousOn depth (Ioi start))
    (positive : ∀ u, start < u → 0 < depth u) : Continuous (rayEdge start depth) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_trichotomy u start with before | rfl | after
  · have same : rayEdge start depth =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds before] with v hv
      exact if_pos (le_of_lt hv)
    exact same.continuousAt
  · have value : rayEdge u depth u = 0 := if_pos le_rfl
    unfold ContinuousAt
    rw [value]
    refine squeeze_zero_norm (a := fun v => |v - u|) (fun v => ?_) ?_
    · unfold rayEdge
      split_ifs with h
      · simp
      · have late : u < v := lt_of_not_ge h
        have pos : 0 ≤ min (depth v) (v - u) := le_min (positive v late).le (by linarith)
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg pos, abs_of_pos (by linarith)]
        exact min_le_right _ _
    · have h : Continuous fun v : ℝ => |v - u| := (continuous_id.sub continuous_const).abs
      simpa using h.tendsto u
  · have same : rayEdge start depth =ᶠ[𝓝 u] fun v => -min (depth v) (v - start) := by
      filter_upwards [Ioi_mem_nhds after] with v hv
      exact if_neg (not_le.mpr hv)
    refine ContinuousAt.congr ?_ same.symm
    exact ((continuous.continuousAt (Ioi_mem_nhds after)).min (continuousAt_id.sub continuousAt_const)).neg

theorem rayEdge_bounds {start : ℝ} {depth : ℝ → ℝ} (positive : ∀ u, start < u → 0 < depth u) {u : ℝ} (late : start < u) :
    rayEdge start depth u < 0 ∧ -depth u ≤ rayEdge start depth u := by
  unfold rayEdge
  rw [if_neg (not_le.mpr late)]
  exact ⟨neg_lt_zero.mpr (lt_min (positive u late) (by linarith)), neg_le_neg (min_le_left _ _)⟩

/-! ### Families -/

/-- A test with smaller rooms. Source: `03-separation.tex:91–112`; `04-calculus.tex:40–77`. -/
def testWithThinnerRooms (T : PacketTest F n b R) {G : AngularGeometry T.path} {power : ℕ} {edge : ℝ → ℝ}
    (thin : SubRooms T.geometry G power edge) : PacketTest F n b R where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := T.workingAnchor
  working_anchor_after_tuning := T.working_anchor_after_tuning
  geometry := G
  geometry_order := by rw [thin.jetOrder]; exact T.geometry_order
  side_weight_guard := by rw [thin.sideWeight]; exact T.side_weight_guard
  join_epsilon_guard := by rw [thin.epsilon]; exact T.join_epsilon_guard
  full_ordinary_range := fun sign j z hit _ => T.room_ordinary_range (thin.domains sign j hit)
  backstep_room := T.backstep_room
  path_backstep := T.path_backstep
  geometry_backstep := thin.start.trans T.geometry_backstep

/-- A controlled family keeps its controls on smaller rooms with one common buffer power bound.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/
theorem exists_thinnerFamily (A : ControlledPacketTests F b R ι) {power : ι → ℕ} {top : ℕ} (bounded : ∀ i, power i ≤ top)
    {edge : ι → ℝ → ℝ} (G : ∀ i, AngularGeometry (A.test i).path)
    (thin : ∀ i, SubRooms (A.test i).geometry (G i) (power i) (edge i)) :
    ∃ B : ControlledPacketTests F b R ι, (∀ i, B.test i = testWithThinnerRooms (A.test i) (thin i)) ∧
      B.threshold = A.threshold := by
  have inside (i : ι) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := (thin i).domains sign j
  refine ⟨{ A with
    test := fun i => testWithThinnerRooms (A.test i) (thin i)
    ordinary_forward_strip := fun i z past => A.ordinary_forward_strip i z ((thin i).start.symm.trans_lt past)
    ordinary_room_width := fun i sign j z hz => A.ordinary_room_width i sign j z (inside i sign j hz)
    start_floor := fun i sign j later => by
      have h := A.start_floor i sign j later
      rw [(A.test i).geometry.common_start] at h
      change _ ≤ ((G i).room sign j).start
      rw [(G i).common_start, (thin i).start]
      exact h
    polylog_bound := fun i => (thin i).polylogPower.trans_le (A.polylog_bound i)
    bufferBound := top
    buffer_bound := fun i => (thin i).bufferPower.trans_le (bounded i)
    background_domain := fun i sign j l z hz => A.background_domain i sign j l ⟨inside i sign j hz.1, hz.2⟩
    background_value := fun i sign j l z hz => by
      change (A.backgroundControl i sign j l).value z = ((G i).determination sign j).background z l
      rw [(thin i).determination]
      exact A.background_value i sign j l (inside i sign j hz)
    geometry_bound := fun i => (thin i).constant.trans_le (A.geometry_bound i)
    geometry_error_bound := fun i u late => by
      change (G i).error.value u ≤ _
      rw [(thin i).error]
      exact A.geometry_error_bound i u late
    ordinary_room_growth := OrdinaryRoomGrowth.of_sub_rooms A.ordinary_room_growth
      (fun i => testWithThinnerRooms (A.test i) (thin i)) (fun _ => rfl) (fun _ => rfl)
      (fun i => heq_of_eq (thin i).determination) (fun i sign j z hz => inside i sign j hz) A.threshold (fun _ _ h => h)
      (fun _ => le_rfl)
    ordinary_room_drift := OrdinaryRoomDrift.of_sub_rooms A.ordinary_room_drift
      (fun i => testWithThinnerRooms (A.test i) (thin i)) id (fun _ => rfl) (fun _ => rfl)
      (fun i sign j z hz => inside i sign j hz) (fun _ => le_rfl)
    ordinary_derivative_taylor := A.ordinary_derivative_taylor.restrict id (fun _ => rfl) (fun _ => rfl) inside le_rfl },
    fun _ => rfl, rfl⟩

variable {C : PacketCore Tag F n b} {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {O : FlagPacketResponse A seed}

/-- A narrowed response can be thinned further, to one common larger buffer power and to a given depth of the first rooms.
Source: `02-flags.tex:581–634`; `03-separation.tex:91–147,276–277`; `04-calculus.tex:46–77`. -/
theorem NarrowedResponse.exists_thinner (W : NarrowedResponse O) (least : ℕ) (depth : ι → ℝ → ℝ)
    (continuous : ∀ i, ContinuousOn (depth i) (Ioi (W.family.test i).geometry.commonStart))
    (positive : ∀ i u, (W.family.test i).geometry.commonStart < u → 0 < depth i u) :
    ∃ W' : NarrowedResponse O, (∀ i, least ≤ (W'.family.test i).geometry.bufferPower) ∧
      ∀ i sign (j : Fin m), j.val = 0 → ∀ u, (W'.family.test i).geometry.commonStart < u →
        -depth i u ≤ ((W'.family.test i).geometry.room sign j).lower u := by
  let power (i : ι) : ℕ := max (W.family.test i).geometry.bufferPower least
  choose G thin using fun i => exists_thinnerRooms (W.family.test i).geometry (power := power i) (le_max_left _ _)
    (rayEdge_continuous (continuous i) (positive i)) fun u late => (rayEdge_bounds (positive i) late).1
  obtain ⟨B, tests, threshold⟩ := exists_thinnerFamily W.family (top := max W.family.bufferBound least)
    (fun i => max_le_max (W.family.buffer_bound i) le_rfl) G fun i => (thin i).toSubRooms
  have buffer (i : ι) : (B.test i).geometry.bufferPower = power i := by rw [tests i]; exact (thin i).bufferPower
  refine ⟨{
    family := B
    path := fun i => by rw [tests i]; exact W.path i
    ordinary := fun i => by rw [tests i]; exact W.ordinary i
    anchor_later := fun i => by rw [tests i]; exact W.anchor_later i
    anchor_response := fun i => by rw [tests i]; exact W.anchor_response i
    start := fun i => by rw [tests i]; exact (thin i).start.trans (W.start i)
    determination := fun i => by rw [tests i]; exact (heq_of_eq (thin i).determination).trans (W.determination i)
    sideDefining := fun i => by rw [tests i]; exact (thin i).sideDefining.trans (W.sideDefining i)
    sideWeight := fun i => by rw [tests i]; exact (thin i).sideWeight.trans (W.sideWeight i)
    sidePower := fun i => by rw [tests i]; exact (thin i).sidePower.trans (W.sidePower i)
    epsilon := fun i => by rw [tests i]; exact (thin i).epsilon.trans (W.epsilon i)
    constant := fun i => by rw [tests i]; exact (thin i).constant.trans (W.constant i)
    good := fun i sign j => by rw [tests i]; exact ((thin i).good sign j).trans (W.good i sign j)
    side := fun i sign j => by rw [tests i]; exact ((thin i).side sign j).trans (W.side i sign j)
    collarWidth := fun i sign j => by rw [tests i]; exact ((thin i).collarWidth sign j).trans (W.collarWidth i sign j)
    domains := fun i sign j => by rw [tests i]; exact ((thin i).domains sign j).trans (W.domains i sign j)
    buffer := fun i => by rw [buffer i]; exact (W.buffer i).trans (le_max_left _ _)
    outer := fun i sign j u late => by
      rw [tests i] at late ⊢
      exact (thin i).outer sign j u late
    lower := fun i sign j first u late => by
      rw [tests i] at late ⊢
      exact (W.lower i sign j first u ((thin i).start.symm.trans_lt late)).trans ((thin i).lower sign j u late)
    threshold := threshold.trans W.threshold }, fun i => ?_, fun i sign j first u late => ?_⟩
  · change least ≤ (B.test i).geometry.bufferPower
    rw [buffer i]
    exact le_max_right _ _
  · change (B.test i).geometry.commonStart < u at late
    change _ ≤ ((B.test i).geometry.room sign j).lower u
    rw [tests i] at late ⊢
    change -depth i u ≤ ((G i).room sign j).lower u
    rw [(thin i).first sign j first u]
    exact (rayEdge_bounds (positive i) ((thin i).start.symm.trans_lt late)).2.trans (le_max_right _ _)

#print axioms rayEdge_continuous
#print axioms exists_thinnerFamily
#print axioms NarrowedResponse.exists_thinner

end Hilbert16.CleanRoom.JointGrowth
