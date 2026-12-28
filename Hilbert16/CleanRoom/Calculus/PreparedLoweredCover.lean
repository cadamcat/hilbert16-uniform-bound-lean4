import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LevelThreshold
import Hilbert16.CleanRoom.Calculus.LoweredTests
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PatchedDetermination
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedTaylorDetermination
import Hilbert16.CleanRoom.Calculus.SmallerSideRooms
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Room coverage for a prepared test of side power two
Source: 02-flags.tex:581–619,636–697; 04-calculus.tex:46–77,795–812.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- Restrict a test built on the earlier continuation to the reading cut.
A common numerical threshold ensures its rooms lie in the original
reading rooms, even though its continued path may differ before the cut. -/
theorem PreparedBeforeData.exists_loweredCover {A : ControlledPacketTests F b R ι}
    {reserve : ℝ} {reserve0 : 0 ≤ reserve} (P : PreparedBeforeData A reserve reserve0)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right reserve0)))
    (taylor : 7 ≤ R.taylorOrder) {outer : ℝ} (outer2 : 2 < outer)
    {p : AngularParameters m} (weight0 : 0 ≤ p.side)
    (side : ∀ i, (A.test i).geometry.sideWeight ≤ p.side)
    (join : ∀ i l, (A.test i).geometry.epsilon l ≤ p.epsilon l)
    {K : ℝ} {power : ℕ} (error : VanishingModulus) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i s T, LoweredTest P.reference i p K power error s T →
        outer < (A.test i).geometry.sidePower →
        (A.test i).workingAnchor - R.backstep ≤ T.workingAnchor - R.backstep →
        (∀ u, T.workingAnchor - R.backstep < u → H.Ready (A.test i).path u) →
        ∀ sign j z, z ∈ ((T.weaken fit).geometry.room sign j).domain →
          |z.im| ≤ 1 ∧ ∃ sign' j', z ∈ ((A.test i).geometry.room sign' j').domain := by
  obtain ⟨H₁, common₁, cover⟩ := controlledFamily_smallerRooms_onRay A taylor weight0 outer2 p.epsilon
  obtain ⟨clock, small⟩ := eventually_atTop.mp
    (error.tends_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100)))
  obtain ⟨H₂, common₂, time⟩ := exists_commonFar_clock A clock
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, common₁.append common₂, ?_⟩
  intro i s T low large later ready sign j z point
  let Q := T.weaken fit
  have pastA (u : ℝ) (past : (A.test i).geometry.commonStart < u) :
      (A.test i).workingAnchor - R.backstep < u := by
    rwa [← (A.test i).geometry_backstep]
  have log (l : Fin m) (u : ℝ) (past : (A.test i).geometry.commonStart < u) :
      Q.path.referenceLog l u = (A.test i).path.referenceLog l u := by
    change T.path.referenceLog l u = _
    rw [low.path]
    exact P.rateAgreement i (.logarithm l) (pastA u past).le
  have rate (l : Fin m) (u : ℝ) (past : (A.test i).geometry.commonStart < u) :
      Q.path.rate l u = (A.test i).path.rate l u := by
    change T.path.rate l u = _
    rw [low.path]
    exact P.rateAgreement i (.speed l) (pastA u past).le
  have barrier (σ : Bool) (l : Fin m) (u : ℝ) (past : (A.test i).geometry.commonStart < u) :
      let y := atHeight σ u (((A.test i).geometry.room σ l).side u)
      y ∈ (Q.geometry.room σ l).domain →
        (Q.geometry.determination σ l).barrier l (A.test i).geometry.sideWeight 2 y =
          (taylorDetermination A i).barrier l (A.test i).geometry.sideWeight 2 y := by
    intro y inRoom
    have pastY : (A.test i).workingAnchor - R.backstep < y.re := by
      simpa [y, atHeight] using pastA u past
    have free : Q.path.freeLog y = (wholePath P.reference i).freeLog y := by
      change T.path.freeLog y = _
      rw [low.path]
    have eq (a : Fin m) :
        (Q.geometry.determination σ l).logarithm a y = (taylorDetermination P.reference i).logarithm a y := by
      apply logarithm_eq_of_background (Q.geometry.domain_inside σ l inRoom) (mem_univ _) free
        (j := a) ?_ a le_rfl
      intro c _
      change (T.geometry.determination σ l).background y c = _
      rw [low.background, taylorDetermination_background]
    rw [← P.taylorDetermination_barrier pastY]
    simp only [BandDetermination.barrier, BandDetermination.scale, eq]
  have start : (A.test i).geometry.commonStart ≤ Q.geometry.commonStart := by
    rw [(A.test i).geometry_backstep, Q.geometry_backstep]
    exact later
  have after : T.workingAnchor - R.backstep < z.re := Q.cut_lt_re_of_mem_room point
  obtain ⟨h₁, h₂⟩ := (RateThreshold.ready_append H₁ H₂).mp (ready z.re after)
  have tame : Q.geometry.error.value z.re ≤ 1 / 100 := by
    change T.geometry.error.value z.re ≤ _
    rw [low.error_eq]
    exact (small z.re (time i z.re (later.trans_lt after) h₂)).le
  obtain ⟨_, weight, widths, _, lowest⟩ := low.angular.weaken fit
  refine ⟨(low.contained sign j z (T.weaken_domain_subset fit point)).1,
    cover i Q.geometry log rate barrier (by rw [weight]; exact side i) weight.le
      low.side_power large low.constant_ge low.buffer_eq (join i) start ?_ ?_ sign j z point h₁ tame⟩
  · exact fun σ l u hu => widths σ l u ((Q.geometry.common_start σ l).trans_lt hu)
  · exact fun σ l zero u hu => lowest σ l zero u ((Q.geometry.common_start σ l).trans_lt hu)

#print axioms PreparedBeforeData.exists_loweredCover

end Hilbert16.CleanRoom
