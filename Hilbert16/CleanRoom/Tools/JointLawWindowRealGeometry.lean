import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Tools.JointLawBoundedRoomRays
import Hilbert16.CleanRoom.Tools.JointLawColumnAgreement
import Hilbert16.CleanRoom.Tools.JointLawRoomsAtColumns
import Hilbert16.CleanRoom.Tools.JointLawWindowPointRooms
import Hilbert16.CleanRoom.Tools.JointLawWindowRealReply
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Room comparisons at columns later than the real service -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι κ : Type}

/-- The selected real-ray trial agrees with the reference at a later
column in its real input, rates and finite background jets, when its
ordinary jets are matched at that column.
Source: `02-flags.tex:288–364`; `04-calculus.tex:663–709,795–812`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.compare_at_column {A : ControlledPacketTests F b W ι}
    {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ} {point : κ → RealPoint C A O far gap}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    (Y : PointRays C mark power R A O far point) (references : FrameReferences C A)
    (a : κ) {t : ℝ} (pastA : (A.test (point a).member).workingAnchor - W.backstep < t)
    (pastY : (Y.actual.test a).workingAnchor - R.backstep < t)
    (jets : ∀ d ≤ 10, ∀ j, realJet d (fun v => (O.reference (point a).member v j : ℂ)) t =
      realJet d (fun v => ((A.test (point a).member).ordinary.real_reference v j : ℂ)) t) :
    packetRealSourcePath (Y.actual.test a) t = packetRealSourcePath (A.test (point a).member) t ∧
      (∀ j, (Y.actual.test a).path.referenceLog j t = (A.test (point a).member).path.referenceLog j t ∧
        (Y.actual.test a).path.rate j t = (A.test (point a).member).path.rate j t) ∧
      ∀ d ≤ 10, ∀ j, realJet d (fun v => ((Y.actual.test a).path.referenceBackground v j : ℂ)) t =
        realJet d (fun v => ((A.test (point a).member).path.referenceBackground v j : ℂ)) t := by
  have zero {f g : ℝ → ℝ} (h : realJet 0 (fun v => (f v : ℂ)) t = realJet 0 (fun v => (g v : ℂ)) t) : f t = g t := by
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
    simpa only [iteratedDeriv_zero, Complex.ofReal_inj] using h
  have one {f g : ℝ → ℝ} (h : realJet 1 (fun v => (f v : ℂ)) t = realJet 1 (fun v => (g v : ℂ)) t) :
      deriv f t = deriv g t := by
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Hilbert16.ImplicitRoots.realJet_ofReal] at h
    simpa only [iteratedDeriv_one, Complex.ofReal_inj] using h
  have background := referenceBackground_jets_eq C (Y.actual.test a) (A.test (point a).member) (Y.free_log a)
    pastY pastA (fun v late => (Y.references a v late).2) (fun v late => (references _ v late).2)
    (references _ t pastA).1 (r := 10) (fun d hd j => by rw [Y.ordinary, O.test_reference]; exact jets d hd j)
  refine ⟨?_, ?_, background⟩
  · unfold packetRealSourcePath
    rw [Y.free_log, Y.ordinary, O.test_reference]
    exact congrArg (fun x => Fin.append x (fun j => (Complex.exp ((A.test (point a).member).path.freeLog t j)).re))
      (funext fun j => zero (jets 0 (by norm_num) j))
  · exact FreePath.log_rate_eq_at _ _ (Y.free_log a)
      ((Y.actual.test a).path_backstep.trans_lt pastY) ((A.test (point a).member).path_backstep.trans_lt pastA)
      (fun j => zero (background 0 (by norm_num) j)) (fun j => one (background 1 (by norm_num) j))

/-- The real-column service supplies room comparisons at the same later
column with the original power allowed to equal the chart's.
Source: `02-flags.tex:581–634,735–774`; `04-calculus.tex:795–812`. -/
theorem _root_.Hilbert16.CleanRoom.PointRays.widerAt_of_bounds {A : ControlledPacketTests F b W ι}
    {O : StripTests n b ι} {far : RateThreshold m} {gap : ℝ} {point : κ → RealPoint C A O far gap}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
    (Y : PointRays C mark power R A O far point) {depth : RayDepth C} {side D c e : ℝ}
    (rooms : RaysBounded Y.actual side depth D) (D0 : 0 < D)
    (sideWeight : side ≤ W.minimumSideWeight) (powers : ∀ i, (A.test i).geometry.sidePower ≤ power)
    (joins : ∀ j, 2 * W.maximumJoinEpsilon j ≤ R.maximumJoinEpsilon j) (ceiling : ∀ j, R.maximumJoinEpsilon j ≤ e)
    (bound : Y.actual.commonBound ≤ c) (a : κ) {t : ℝ}
    (pastA : (A.test (point a).member).geometry.commonStart < t) (pastY : (Y.actual.test a).geometry.commonStart < t)
    (source : packetRealSourcePath (Y.actual.test a) t = packetRealSourcePath (A.test (point a).member) t)
    (same : ∀ j, (Y.actual.test a).path.referenceLog j t = (A.test (point a).member).path.referenceLog j t ∧
      (Y.actual.test a).path.rate j t = (A.test (point a).member).path.rate j t)
    (error : (Y.actual.test a).geometry.error.value t ≤ 1 / 100) (exp : D ≤ 1 + Real.exp t)
    (thin : ∀ sign (j : Fin m), j.val = 0 →
      -(min (1 / (A.test (point a).member).path.rate j t)
        (depth.value (A.test (point a).member).path.freeLog t (packetRealSourcePath (A.test (point a).member) t)) /
        (1 + Real.exp t)) ≤ ((A.test (point a).member).geometry.room sign j).lower t) :
    WiderGeometryAt (A.test (point a).member) (Y.actual.test a).geometry t c e 8 := by
  refine ⟨Y.free_log a, pastY, error, fun j => (same j).1, fun j => (same j).2,
    (Y.actual.geometry_bound a).trans bound, rooms.buffer a,
    (rooms.weight a).trans (sideWeight.trans (A.test (point a).member).side_weight_guard),
    by rw [Y.side_power]; exact powers _, fun j => ?_, fun sign j root => ?_⟩
  · rw [Y.joins a]
    exact ⟨(mul_le_mul_of_nonneg_left ((A.test (point a).member).join_epsilon_guard j) (by norm_num)).trans (joins j), ceiling j⟩
  · have stays := rooms.first a sign j root t pastY
    have depthPos := rooms.positive a t pastY
    rw [source, Y.free_log a] at depthPos
    rw [(same j).2, source, Y.free_log a] at stays
    have speedPos := (A.test (point a).member).geometry.rates_positive sign j t
      (by rw [(A.test (point a).member).geometry.common_start]; exact pastA)
    refine stays.trans ((neg_le_neg ?_).trans (thin sign j root))
    exact div_le_div_of_nonneg_left (le_min (one_div_pos.mpr speedPos).le depthPos.le) D0 exp

#print axioms PointRays.compare_at_column
#print axioms PointRays.widerAt_of_bounds

end Hilbert16.CleanRoom.JointGrowth
