import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RayAgreement
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedInside
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawEarlierBandInduction
import Hilbert16.CleanRoom.Tools.JointLawEarlierSideComparisonThreshold
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawLaterBands
import Hilbert16.CleanRoom.Tools.JointLawLaterContours
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideProfile
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideRooms
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideThreshold
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedFamily
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideWidthPayments
import Hilbert16.CleanRoom.Tools.JointLawRetainedBandFamily
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSameContours
import Hilbert16.CleanRoom.Tools.JointLawSideMargin
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonGoodsPhases
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # The successor's delays on a tail with receding anchors

The delays of the later families of tracked tests (`Tracked.later`) wait for clock-free thresholds and for absolute
floors fixed by the moduli of the family (`03-separation.tex:91–97`: sufficiently far starts may depend on the
request). On a tail of a family whose working anchors recede, the clock-free thresholds hold from one unit before the
cut on, and the absolute floors lie below the late common starts, so the delays are numbers of the requests. This file
gives these delays one by one on the tail.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,1335–1392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.CleanRoom.Calculation Hilbert16.CleanRoom.RateFamilyPreparation
open Hilbert16.FlagContours Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
open private concatenatePath from Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
open scoped Topology BigOperators
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C Out : PacketCore Tag F n b}
  {R W : PacketRequest m n k b}

set_option maxHeartbeats 1500000 in
/-- On a tail of a family whose working anchors recede, the prescribed side profiles start one unit after the common
start: the clock-free cut of the sides and widths is ready from one unit before the cut on late members, and the
absolute floor of the side threshold lies below the late common starts.
Source: 02-flags.tex:581–630,659–697; 03-separation.tex:43–54,91–112,142–147,1335–1354. -/
theorem loweredSides_on_tail (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds) (comparisons : CommonFar A A.threshold)
    (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    {w c K eps : ℝ} (raises : ∀ i, (A.test i).geometry.sideWeight ≤ w)
    (low : 2 ≤ K) (power : ∀ i, K ≤ (A.test i).geometry.sidePower)
    (constant : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (positive : 0 < eps) (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j)
    (minimumBuffer : ℕ) :
    ∃ p : ℕ, max (max A.bufferBound 6) minimumBuffer ≤ p ∧ ∃ N : ℕ, ∀ i, N ≤ i →
      let cut := (A.test i).geometry.commonStart + 1
      Nonempty (PaidInwardSideFamily (A.test i).geometry cut w c K) ∧
      ∀ j u, cut ≤ u → 11 ≤ (A.test i).path.referenceLog j u ∧
        (A.test i).path.rate j u ≤ (A.test i).geometry.epsilon j * (1 + (A.test i).path.referenceLog j u) ^ p := by
  have wNonnegative : 0 ≤ w := (A.test 0).geometry.sideWeight_positive.le.trans (raises 0)
  have powerUpper : K ≤ 4 := (power 0).trans (A.test 0).geometry.sidePower_upper
  obtain ⟨ratio, ratioPositive, smallRatio, floor, sideCut, sideNames, side⟩ :=
    loweredSide_threshold A wNonnegative (by linarith : 0 < c) powerUpper positive angles
  obtain ⟨widthPower, enough, widthCut, widthNames, widths⟩ := inwardSide_width_threshold A positive angles
  let H : RateThreshold m := ⟨sideCut.comparisons ++ widthCut.comparisons⟩
  have names (e : RateExpression m × ℝ) (held : e ∈ H.comparisons) :
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    (List.mem_append.mp held).elim (sideNames e) (widthNames e)
  have clockFree : H.ClockFree := by
    intro e used
    obtain ⟨d, hd, same⟩ := names e used
    rw [same]
    exact (comparisons d hd).clockFree
  obtain ⟨NH, ready⟩ := forward H clockFree names (R.backstep + 1) le_rfl
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (floor + R.backstep)))
  let delay : ℝ := 1
  let p := max widthPower minimumBuffer
  refine ⟨p, max_le_max_right _ enough, max NH Nf, fun i hi => ?_⟩
  have hiH : NH ≤ i := (le_max_left _ _).trans hi
  have hif : Nf ≤ i := (le_max_right _ _).trans hi
  let T := A.test i
  let G := T.geometry
  let start := G.commonStart + delay - 1
  have startLater : G.commonStart ≤ start := by dsimp [start, delay]; linarith
  have startFloor : floor ≤ start := by
    have lower := hNf i hif
    dsimp [start, G, delay]
    rw [T.geometry_backstep]
    linarith only [lower]
  have enoughTime (u : ℝ) (late : start < u) : T.workingAnchor - (R.backstep + 1) ≤ u := by
    dsimp [start, G, delay] at late
    rw [T.geometry_backstep] at late
    linarith
  have controls sign j u (late : start < u) : LoweredSideControls G sign j w c K ratio u :=
    side i sign j u (startFloor.trans late.le) (((G.common_start sign j).trans_le startLater).trans_lt late)
      (fun e h => ready i hiH u (enoughTime u late) e (List.mem_append_left _ h))
  have eqCut : start + 1 = G.commonStart + 1 := by dsimp [start, delay]; ring
  refine ⟨eqCut ▸ loweredSideProfile G startLater (raises i) low (power i) ratioPositive smallRatio constant clearance
    controls, ?_⟩
  intro j u after
  have since : start < u := (lt_add_one start).trans_le (eqCut.symm ▸ after)
  have late := ((G.common_start true j).trans_le startLater).trans_lt since
  have large := (controls true j u since).logarithm
  have actual := widths i true j u late (fun e h =>
    ready i hiH u (enoughTime u since) e (List.mem_append_right _ h))
  refine ⟨by linarith [Real.exp_pos 6], actual.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.exp_pos 6]) (le_max_left _ _))
    (G.epsilon_positive j).le

#print axioms loweredSides_on_tail

set_option maxHeartbeats 1500000 in
/-- Lower sides on a tail of a family whose working anchors recede, one unit after the common start. The tests of the
members past `N` keep their paths, determinations, angles and good contours, and their rooms have the prescribed
widths. If the power decreases by a fixed amount, the rooms lie below the earlier sides.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158`. -/
theorem loweredSideRooms_on_tail (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (flags : ∀ i, PacketFlagEvaluation C (A.test i)) {eps : Fin m → ℝ}
    (positive : ∀ j, 0 < eps j) (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j)
    {w c K κ : ℝ} (raises : ∀ i, (A.test i).geometry.sideWeight ≤ w)
    (constant : 2 * A.commonBound ≤ c) (wide : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (low : 2 ≤ K) (gap : 0 ≤ κ) (decrease : ∀ i, K + κ ≤ (A.test i).geometry.sidePower) (minimumBuffer : ℕ) :
    ∃ (N power : ℕ) (B : ControlledPacketTests F b R ℕ) (E : ∀ i, PacketFlagEvaluation C (B.test i)),
      minimumBuffer ≤ power ∧ B.InAngularRooms ∧
      (∀ i, (B.test i).geometry.sideWeight = w ∧ (B.test i).geometry.sidePower = K) ∧
      RoomComparisonReadback (A.reindex fun q => q + N) B ∧
      (∀ i sign j u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).sideWidth u = 1 / (c * (B.test i).path.rate j u *
          (1 + (B.test i).path.referenceLog j u) ^ power) ∧
        ((B.test i).geometry.room sign j).collarWidth u =
          (B.test i).geometry.epsilon j / (c * ((B.test i).path.rate j u) ^ 2)) ∧
      (∀ i, (B.test i).path = (A.test (i + N)).path ∧ (B.test i).ordinary = (A.test (i + N)).ordinary ∧
        (B.test i).workingAnchor = (A.test (i + N)).workingAnchor + 1 ∧
        (B.test i).geometry.commonStart = (A.test (i + N)).geometry.commonStart + 1 ∧
        (E i).lift = (flags (i + N)).lift ∧ (B.test i).geometry.epsilon = (A.test (i + N)).geometry.epsilon ∧
        ∀ sign j u, (B.test i).geometry.commonStart < u →
          ((B.test i).geometry.room sign j).good u = ((A.test (i + N)).geometry.room sign j).good u) ∧
      (0 < κ → ∀ i sign j,
        ((B.test i).geometry.room sign j).domain ⊆ ((A.test (i + N)).geometry.room sign j).belowSide) ∧
      ∀ M, OrdinaryTaylorControl (A.reindex fun q => q + N) M → Nonempty (OrdinaryTaylorControl B M) := by
  have paidWeight : R.minimumSideWeight ≤ w := (A.test 0).side_weight_guard.trans (by linarith [raises 0])
  have weight : 0 ≤ w := R.minimumSideWeight_positive.le.trans paidWeight
  have cPos : 0 < c := by linarith
  have nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨C.firstBand, Finset.mem_univ _⟩
  let e := Finset.univ.inf' nonempty eps
  have ePositive : 0 < e := (Finset.lt_inf'_iff nonempty).mpr fun j _ => positive j
  have small i j : e ≤ (A.test i).geometry.epsilon j :=
    (Finset.inf'_le eps (Finset.mem_univ j)).trans_eq (angles i j).symm
  obtain ⟨H, numerical, growth⟩ :=
    rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let numericalFamily := rateGapInput A H numerical growth
  have forwardN := (rateGapInput_uniformForward A forward numerical growth).clockFree
  have ratesN := rateGapInput_rates A numerical growth
  have powers (i : ℕ) : K ≤ (A.test i).geometry.sidePower := by linarith [decrease i]
  have high : K ≤ 4 := (powers 0).trans (A.test 0).geometry.sidePower_upper
  obtain ⟨power, powerLarge, N₁, paid⟩ :=
    loweredSides_on_tail numericalFamily forwardN ratesN far raises low powers wide clearance ePositive small
      minimumBuffer
  have six : 6 ≤ power := (le_max_right _ _).trans ((le_max_left _ _).trans powerLarge)
  -- on a tail the margin between the sides holds from the common start on
  obtain ⟨N₂, margin⟩ : ∃ N₂ : ℕ, 0 < κ → ∀ i, N₂ ≤ i → ∀ sign j u h,
      (A.test i).geometry.commonStart < u →
      h ∈ Set.Icc (((A.test i).geometry.room sign j).good u) (((A.test i).geometry.room sign j).side u) →
      -(A.test i).geometry.error.value u ≤
        (((A.test i).geometry.determination sign j).barrier j w K (atHeight sign u h)).re →
      h + 2 * (1 / (c * (A.test i).path.rate j u * (1 + (A.test i).path.referenceLog j u) ^ power)) ≤
        ((A.test i).geometry.room sign j).side u := by
    by_cases strict : 0 < κ
    · obtain ⟨floor, below⟩ := side_margin_of_lowerPower strict
      obtain ⟨ratio, ratioPositive, smallRatio, start, cut, names, controls⟩ :=
        loweredSide_threshold numericalFamily weight cPos high ePositive small
      let logs : List (RateExpression m × ℝ) := List.ofFn fun j => (.logarithm j, floor)
      let T : RateThreshold m := ⟨cut.comparisons ++ logs⟩
      have named (d : RateExpression m × ℝ) (held : d ∈ T.comparisons) :
          ∃ t ∈ numericalFamily.threshold.comparisons, d.1 = t.1 := by
        rcases List.mem_append.mp held with h | h
        · exact names d h
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
          obtain ⟨t, member, same⟩ := numericalFamily.logarithm_comparisons j
          exact ⟨t, member, same.symm⟩
      have clockFree : T.ClockFree := by
        intro d held
        obtain ⟨t, member, same⟩ := named d held
        rw [same]
        exact (ratesN t member).clockFree
      obtain ⟨NT, ready⟩ := forwardN T clockFree named (R.backstep + 1) le_rfl
      obtain ⟨Ns, hNs⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (start + R.backstep)))
      refine ⟨max NT Ns, fun _ i hi sign j u h past between barrier => ?_⟩
      let G := (A.test i).geometry
      have readyAt : T.Ready (A.test i).path u := by
        apply ready i ((le_max_left _ _).trans hi) u
        change (A.test i).workingAnchor - (R.backstep + 1) ≤ u
        have cut := (A.test i).geometry_backstep
        linarith
      have afterStart : start ≤ u := by
        have lower := hNs i ((le_max_right _ _).trans hi)
        have cut := (A.test i).geometry_backstep
        linarith
      have pastRoom : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
      exact below G sign j u h w c c K ratio power pastRoom
        (readyAt (.logarithm j, floor) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))) low (decrease i)
        (raises i)
        (by linarith) six ratioPositive smallRatio
        (controls i sign j u afterStart pastRoom fun d h => readyAt d (List.mem_append_left _ h)) between barrier
    · exact ⟨0, fun positive => absurd positive strict⟩
  -- the construction on the tail past both indices, one unit after the common start
  let N := max N₁ N₂
  have hN₁ (i : ℕ) : N₁ ≤ i + N := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hN₂ (i : ℕ) : N₂ ≤ i + N := (le_max_right _ _).trans (Nat.le_add_left _ _)
  let A' := A.reindex fun q => q + N
  let delay : ℝ := 1
  have positiveDelay : 1 ≤ delay := le_rfl
  have big (i : ℕ) : 2 * (A'.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A'.geometry_bound i) (by norm_num)).trans constant
  let cut (i : ℕ) := (A'.test i).geometry.commonStart + delay
  have cutLater (i : ℕ) : (A'.test i).geometry.commonStart + 1 ≤ cut i := le_rfl
  have chosen (i : ℕ) :=
    PaidInwardSideFamily.toRooms (A'.test i).geometry (cut := cut i) (w := w) (c := c) (K := K) (power := power)
      (by dsimp [cut]; linarith) (raises (i + N)) (big i)
      ((A'.buffer_bound i).trans ((le_max_left _ _).trans ((le_max_left _ _).trans powerLarge)))
      low high (fun j u past => (paid (i + N) (hN₁ i)).2 j u ((cutLater i).trans past))
      ((paid (i + N) (hN₁ i)).1.some.later (cutLater i))
  let rooms (i : ℕ) := (chosen i).choose
  let G (i : ℕ) : AngularGeometry (A'.test i).path := (rooms i).geometry
  have start (i : ℕ) : (G i).commonStart = cut i := rfl
  have inside (i : ℕ) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A'.test i).geometry.room sign j).domain := (rooms i).domain_subset sign j
  have errorBound (i : ℕ) (u : ℝ) (past : (G i).commonStart ≤ u) : (G i).error.value u ≤ A'.geometry_error.value u := by
    change (A'.test i).geometry.error.value u ≤ A'.geometry_error.value u
    apply A'.geometry_error_bound
    rw [← (A'.test i).geometry_backstep]
    have after : cut i ≤ u := start i ▸ past
    exact (le_add_of_nonneg_right (by linarith : 0 ≤ delay)).trans after
  have below (strict : 0 < κ) (i : ℕ) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A'.test i).geometry.room sign j).belowSide := by
    intro z hz
    have past : cut i < z.re := ((rooms i).start sign j) ▸ hz.1
    have old : (A'.test i).geometry.commonStart < z.re := by dsimp only [cut] at past; linarith
    refine ⟨inside i sign j hz, ?_⟩
    let B := (rooms i).room sign j
    have started : B.start < z.re := hz.1
    have widths := (chosen i).choose_spec.1 sign j z.re past
    have goodB : B.good z.re = ((A'.test i).geometry.room sign j).good z.re := (rooms i).good sign j z.re past
    have order := B.ordered z.re started
    have collarB := B.collar_positive z.re started
    have sideB := B.side_positive z.re started
    let p := atHeight sign z.re (B.side z.re)
    have onSide : p ∈ B.domain :=
      Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods.ec_side_height_mem_band B started
    have column : p.re = z.re := atHeight_re sign z.re _
    have barrier := (Complex.abs_re_le_norm _).trans ((rooms i).approximation sign j p onSide)
    rw [Complex.sub_re, (rooms i).equation sign j z.re past, zero_sub, abs_neg, column] at barrier
    have paidSide : B.side z.re + 2 * (1 / (c * (A'.test i).path.rate j z.re *
        (1 + (A'.test i).path.referenceLog j z.re) ^ power)) ≤ ((A'.test i).geometry.room sign j).side z.re :=
      margin strict (i + N) (hN₂ i) sign j z.re (B.side z.re) old
        ⟨by
          change ((A'.test i).geometry.room sign j).good z.re ≤ B.side z.re
          rw [← goodB]
          linarith, (rooms i).side sign j z.re past⟩ (abs_le.mp barrier).1
    have upper : B.upper z.re = B.side z.re + 2 * B.sideWidth z.re := widths.1
    have width : B.sideWidth z.re = 1 / (c * (A'.test i).path.rate j z.re *
      (1 + (A'.test i).path.referenceLog j z.re) ^ power) := widths.2.1
    have height : signedHeight sign z < B.upper z.re := hz.2.2
    rw [upper, width] at height
    linarith
  obtain ⟨B, tests, threshold, _, taylor⟩ :=
    Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry_with_side_guard A' G
      (fun i => (le_add_of_nonneg_right (by linarith : 0 ≤ delay)).trans_eq (start i).symm)
      inside (fun _ => rfl) (fun _ => paidWeight) (fun _ => rfl) (fun _ => rfl)
      A'.geometry_error errorBound (fun _ => rfl) c (fun _ => le_max_right _ _) power (fun _ => le_rfl)
  have read (i : ℕ) {Z : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → Z) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ℕ) : SamePacketPath (A'.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have subset (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A'.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ inside i sign j
  let E (i : ℕ) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags (i + N))
      (funext (PacketTest.SameInputs.input_eq (same i))) (subset i)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).background z l)]; rfl)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).logarithm l z)]; rfl)
  have readback : RoomComparisonReadback A' B := ⟨threshold, subset, fun i sign j z _ =>
    read i (fun g => (g.determination sign j).logarithm j z),
    fun i => (read i (fun g => g.sidePower)).trans_le (powers (i + N))⟩
  refine ⟨N, power, B, E, (le_max_right _ _).trans powerLarge,
    ⟨⟨w, eps⟩, paidWeight, ?_⟩,
    fun i => ⟨read i (fun g => g.sideWeight), read i (fun g => g.sidePower)⟩, readback, ?_, ?_,
    fun strict i sign j => (read i (fun g => (g.room sign j).domain)).symm ▸ below strict i sign j, taylor⟩
  · intro i
    refine ⟨fun j => (read i (fun g => g.epsilon j)).trans (angles (i + N) j),
      read i (fun g => g.sideWeight), ?_, ?_, ?_⟩
    · intro sign j u past
      rw [read i (fun g => (g.room sign j).start)] at past
      have widths := (chosen i).choose_spec.1 sign j u (((rooms i).start sign j) ▸ past)
      rw [read i (fun g => (g.room sign j).upper u), read i (fun g => (g.room sign j).side u),
        read i (fun g => (g.room sign j).sideWidth u), read i (fun g => g.constant),
        read i (fun g => g.bufferPower), (tests i).1]
      refine ⟨widths.1.le, ?_⟩
      change ((rooms i).room sign j).sideWidth u ≤ 2 / (c * (A'.test i).path.rate j u *
        (1 + (A'.test i).path.referenceLog j u) ^ power)
      rw [widths.2.1]
      apply div_le_div_of_nonneg_right (by norm_num)
      have before : ((A'.test i).geometry.room sign j).start < u :=
        ((A'.test i).geometry.common_start sign j).trans_lt (by linarith [((rooms i).start sign j) ▸ past])
      have rpos := (A'.test i).geometry.rates_positive sign j u before
      have lpos := (A'.test i).geometry.reference_positive sign j j u before
      positivity
    · rw [read i (fun g => g.sidePower), read i (fun g => g.bufferPower)]
      change K + 2 ≤ (power : ℝ)
      have h : (6 : ℝ) ≤ (power : ℝ) := by exact_mod_cast six
      linarith
    · intro sign j root u past
      rw [read i (fun g => (g.room sign j).start)] at past
      rw [read i (fun g => (g.room sign j).lower u), (tests i).1]
      exact (chosen i).choose_spec.2 sign j root u (((rooms i).start sign j) ▸ past)
  · intro i sign j u past
    rw [read i (fun g => g.commonStart), start i] at past
    have widths := (chosen i).choose_spec.1 sign j u past
    rw [read i (fun g => (g.room sign j).sideWidth u), read i (fun g => (g.room sign j).collarWidth u),
      read i (fun g => g.epsilon j), (tests i).1]
    exact widths.2
  · intro i
    refine ⟨(tests i).1, (tests i).2.1, ?_, read i (fun g => g.commonStart), rfl, read i (fun g => g.epsilon),
      ?_⟩
    · change (B.test i).workingAnchor = (A'.test i).workingAnchor + 1
      rw [(tests i).2.2.2, start i]
      dsimp [cut, delay]
      rw [(A'.test i).geometry_backstep]
      ring
    · intro sign j u past
      rw [read i (fun g => g.commonStart), start i] at past
      rw [read i (fun g => (g.room sign j).good u)]
      exact (rooms i).good sign j u past

#print axioms loweredSideRooms_on_tail

/-- A subfamily keeps the common angular parameters. -/
theorem inAngularRooms_reindex {S : PacketRequest m n k b} {B : ControlledPacketTests F b S ℕ}
    (angular : B.InAngularRooms) (index : ℕ → ℕ) : (B.reindex index).InAngularRooms :=
  angular.elim fun p h => ⟨p, h.1, fun i => h.2 (index i)⟩

/-- Later tests on the members past `N`. -/
theorem LaterTests.reindexTail {joins : Finset (Fin m)}
    {old : ControlledPacketTests F b R ℕ} {mark : ∀ i, PacketFlagEvaluation Out (old.test i)}
    {A : ControlledPacketTests F b W ℕ} {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {delay : ℝ}
    (L : LaterTests joins old mark A seed delay) (N : ℕ) :
    LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N)) (A.reindex fun q => q + N)
      (fun i => seed (i + N)) delay :=
  ⟨fun i => L.path (i + N), fun i => L.starts (i + N), fun i => L.anchors (i + N), fun i => L.lifts (i + N),
    fun i j hj => L.angles (i + N) j hj, fun i sign j hj u past => L.contours (i + N) sign j hj u past⟩

set_option maxHeartbeats 2000000 in
/-- On a tail of a family whose working anchors recede, the joins which keep their angles keep their good contours from
the common start on.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:91–112,142–147,191–205,1080–1115`. -/
theorem LaterTests.exists_contours_on_tail {joins : Finset (Fin m)} {delay : ℝ} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests ∅ old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (far : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (angles : ∀ i j, (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j)
    (held : ∀ i j, j ∈ joins → (A.test i).geometry.epsilon j = (old.test i).geometry.epsilon j) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N)) B seed' (delay + 0) ∧ B.InAngularRooms ∧
      RoomComparisonReadback (A.reindex fun q => q + N) B ∧
      ∀ i, SamePacketPath (A.test (i + N)) (B.test i) ∧ (seed' i).lift = (seed (i + N)).lift ∧
        PacketTestStartRestriction (A.test (i + N)) (B.test i) ((A.test (i + N)).geometry.commonStart + 0)
          ((A.test (i + N)).workingAnchor + 0) := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  obtain ⟨NH, ready⟩ := forward H (fun e used => (numerical e used).clockFree)
    (fun e used => (numerical e used).mem_threshold old) (R.backstep + 1) le_rfl
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (max uOld uNew + R.backstep)))
  let N := max NH Nf
  have contours (i : ℕ) (hi : N ≤ i) (sign : Bool) (j : Fin m) (hj : j ∈ joins) (u : ℝ)
      (late : (A.test i).geometry.commonStart < u) :
      ((A.test i).geometry.room sign j).good u = ((old.test i).geometry.room sign j).good u := by
    let T := old.test i
    let U := A.test i
    have past : U.geometry.commonStart < u := late
    have oldPast : T.geometry.commonStart < u := (L.starts i).trans_lt past
    have cutT := T.geometry_backstep
    have numericalReady : H.Ready T.path u := by
      apply ready i ((le_max_left _ _).trans hi) u
      change T.workingAnchor - (R.backstep + 1) ≤ u
      linarith
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := hNf i ((le_max_right _ _).trans hi)
      change max uOld uNew + R.backstep ≤ T.workingAnchor at anchor
      linarith
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound i u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u < 1 :=
      (A.geometry_error_bound i u (U.geometry_backstep ▸ past.le)).trans_lt
        (smallNew u ((le_max_right _ _).trans afterFloor))
    obtain ⟨log, cosine, scales, paid⟩ := comparisons i sign u oldPast numericalReady
    have sides := L.sides same i sign u past (sideMargin i) (power i) oldErr (by linarith only [oldErr, newErr]) log
      cosine
      scales (fun l => width i sign l u past) paid
    have phases : SamePhasesAt T.geometry U.geometry sign u := {
      old_start := oldPast
      new_start := past
      old_error := oldErr.trans_lt (by norm_num)
      new_error := newErr
      rate := fun l => congrFun (congrFun (L.rate i) l) u
      phase := fun l v there here => by
        unfold Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods.ecPhase
        rw [L.logarithm same i sign l l here there] }
    exact phases.good_of_sides (angles i) (fun l low next => (sides l low).2 next) j (held i j hj)
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ :=
    (L.reindexTail N).cut (inAngularRooms_reindex angular fun q => q + N) 0 le_rfl
  refine ⟨N, B, flags, ⟨LB.path, LB.starts, LB.anchors, LB.lifts, fun i j hj => ?_, fun i sign j hj u past => ?_⟩,
    rooms, readB, cuts⟩
  · exact (congrFun (cuts i).2.2.epsilon j).trans (held (i + N) j hj)
  · exact (congrFun ((cuts i).2.2.rooms sign j).2.1 u).trans (contours (i + N) (Nat.le_add_left _ _) sign j hj u
      ((le_of_eq (add_zero _).symm).trans_lt ((cuts i).2.2.start.symm.trans_lt past)))

#print axioms LaterTests.reindexTail
#print axioms LaterTests.exists_contours_on_tail

set_option maxHeartbeats 3000000 in
/-- On a tail of a family whose working anchors recede, the later bands lie inside the earlier ones from the common
start on.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205`;
`04-calculus.tex:34–77`. -/
theorem LaterTests.exists_cut_inside_on_tail {joins : Finset (Fin m)} {delay : ℝ} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (same : SameFrame C Out)
    (L : LaterTests joins old mark A seed delay) (angular : A.InAngularRooms) (forward : old.UniformClockFreeThresholds)
    (far : Tendsto (fun i => (old.test i).workingAnchor) atTop atTop)
    (sideMargin : ∀ i, (old.test i).geometry.sideWeight + 1 ≤ (A.test i).geometry.sideWeight)
    (power : ∀ i, (A.test i).geometry.sidePower ≤ (old.test i).geometry.sidePower)
    (width : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      2 * ((A.test i).geometry.room sign j).sideWidth u ≤ ((old.test i).geometry.room sign j).sideWidth u)
    (collar : ∀ i sign j, j ∈ joins → ∀ u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).collarWidth u ≤ ((old.test i).geometry.room sign j).collarWidth u)
    (smaller : ∀ i j, j ∉ joins → 2 * (A.test i).geometry.epsilon j ≤ (old.test i).geometry.epsilon j) :
    ∃ (N : ℕ) (B : ControlledPacketTests F b W ℕ) (seed' : ∀ i, PacketFlagEvaluation C (B.test i)),
      LaterTests joins (old.reindex fun q => q + N) (fun i => mark (i + N)) B seed' (delay + 0) ∧ B.InAngularRooms ∧
      RoomComparisonReadback (A.reindex fun q => q + N) B ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((old.test (i + N)).geometry.room sign j).domain) ∧
      (∀ i, SamePacketPath (A.test (i + N)) (B.test i) ∧ (A.test (i + N)).workingAnchor ≤ (B.test i).workingAnchor ∧
        (seed' i).lift = (seed (i + N)).lift ∧ (B.test i).geometry.epsilon = (A.test (i + N)).geometry.epsilon ∧
        ∀ sign j, ((B.test i).geometry.room sign j).good = ((A.test (i + N)).geometry.room sign j).good) ∧
      ∀ i, (B.test i).geometry.sidePower = (A.test (i + N)).geometry.sidePower ∧
        (B.test i).path = (A.test (i + N)).path ∧ (B.test i).ordinary = (A.test (i + N)).ordinary := by
  obtain ⟨H, numerical, comparisons⟩ := earlierSideComparison_threshold old
  have clockFree : H.ClockFree := fun e used => (numerical e used).clockFree
  have names (e : RateExpression m × ℝ) (used : e ∈ H.comparisons) := (numerical e used).mem_threshold old
  obtain ⟨NH, ready⟩ := forward H clockFree names (R.backstep + 1) le_rfl
  obtain ⟨uOld, smallOld⟩ := eventually_atTop.mp
    (old.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  obtain ⟨uNew, smallNew⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  obtain ⟨Nf, hNf⟩ := eventually_atTop.mp (far.eventually (eventually_ge_atTop (max uOld uNew + R.backstep)))
  let N := max NH Nf
  let d : ℝ := 0
  have dPositive : 0 ≤ d := le_rfl
  obtain ⟨B, flags, LB, rooms, readB, cuts⟩ :=
    (L.reindexTail N).cut (inAngularRooms_reindex angular fun q => q + N) d dPositive
  have bounds (i : ℕ) (sign : Bool) (u : ℝ) (past : (B.test i).geometry.commonStart < u) :
      let T := old.test (i + N)
      let U := B.test i
      ∀ j : Fin m,
        (0 < j.val → (T.geometry.room sign j).lower u ≤ (U.geometry.room sign j).lower u) ∧
        (U.geometry.room sign j).lower u < (T.geometry.room sign j).side u ∧
        atHeight sign u ((U.geometry.room sign j).good u) ∈ (T.geometry.room sign j).domain ∧
        (U.geometry.room sign j).side u + (U.geometry.room sign j).sideWidth u < (T.geometry.room sign j).upper u := by
    dsimp only
    let T := old.test (i + N)
    let U := B.test i
    have cutI := (cuts i).2.2
    have oldPast : T.geometry.commonStart < u := (LB.starts i).trans_lt past
    have alignedPast : (A.test (i + N)).geometry.commonStart < u :=
      ((le_add_of_nonneg_right dPositive).trans_eq cutI.start.symm).trans_lt past
    have after : T.geometry.commonStart + d ≤ u := by
      have h : T.geometry.commonStart + d ≤ (A.test (i + N)).geometry.commonStart + d := by
        linarith only [L.starts (i + N)]
      exact (h.trans_eq cutI.start.symm).trans past.le
    have cutT := T.geometry_backstep
    have numericalReady : H.Ready T.path u := by
      apply ready (i + N) ((le_max_left _ _).trans (Nat.le_add_left _ _)) u
      change T.workingAnchor - (R.backstep + 1) ≤ u
      dsimp only [d] at after
      linarith
    have afterFloor : max uOld uNew ≤ u := by
      have anchor := hNf (i + N) ((le_max_right _ _).trans (Nat.le_add_left _ _))
      change max uOld uNew + R.backstep ≤ T.workingAnchor at anchor
      dsimp only [d] at after
      linarith
    have oldErr : T.geometry.error.value u ≤ 1 / 100 :=
      (old.geometry_error_bound (i + N) u (T.geometry_backstep ▸ oldPast.le)).trans
        (smallOld u ((le_max_left _ _).trans afterFloor)).le
    have newErr : U.geometry.error.value u ≤ 1 := by
      rw [cutI.error]
      exact (A.geometry_error_bound (i + N) u ((A.test (i + N)).geometry_backstep ▸ alignedPast.le)).trans
        (smallNew u ((le_max_right _ _).trans afterFloor)).le
    have p : U.geometry.sidePower ≤ T.geometry.sidePower := cutI.sidePower.trans_le (power (i + N))
    have margin : T.geometry.sideWeight + 1 ≤ U.geometry.sideWeight :=
      (sideMargin (i + N)).trans_eq cutI.sideWeight.symm
    have sideWidths j : 2 * (U.geometry.room sign j).sideWidth u ≤ (T.geometry.room sign j).sideWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.2 u]
      exact width (i + N) sign j u alignedPast
    have collarWidths (j : Fin m) (held : j ∈ joins) :
        (U.geometry.room sign j).collarWidth u ≤ (T.geometry.room sign j).collarWidth u := by
      rw [congrFun (cutI.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N) sign j held u alignedPast
    have smallerAngles (j : Fin m) (unheld : j ∉ joins) : 2 * U.geometry.epsilon j ≤ T.geometry.epsilon j := by
      rw [cutI.epsilon]
      exact smaller (i + N) j unheld
    obtain ⟨log, cosine, scales, paid⟩ := comparisons (i + N) sign u oldPast numericalReady
    exact earlierBand_boundaries_from_sideComparisons T.geometry U.geometry sign u oldPast past
      (fun j positive covered => LB.entering same i sign j u positive past collarWidths smallerAngles
        covered (oldErr.trans (by norm_num)))
      (LB.sides same i sign u past margin p oldErr (by
        have oldAt : ((old.reindex fun q => q + N).test i).geometry.error.value u ≤ 1 / 100 := oldErr
        linarith only [oldAt, newErr]) log cosine scales sideWidths paid)
  obtain ⟨E, final, angularE, readE, inside, kept, _, powers⟩ :=
    contextTests_insideOlderBands (old.reindex fun q => q + N) B rooms flags LB.starts
    (fun i sign j u positive past => (bounds i sign u past j).1 positive)
    (fun i sign j u past => (bounds i sign u past j).2.2.2)
  refine ⟨N, E, final, ⟨fun i => concatenatePath (LB.path i) (kept i).1,
    fun i => (LB.starts i).trans_eq (kept i).2.2.1.symm, fun i => (kept i).2.1.trans_le (LB.anchors i),
    fun i => (kept i).2.2.2.1.trans (LB.lifts i),
    fun i j held => (congrFun (kept i).2.2.2.2.1 j).trans (LB.angles i j held),
    fun i sign j held u past => (congrFun ((kept i).2.2.2.2.2 sign j) u).trans
      (LB.contours i sign j held u ((kept i).2.2.1 ▸ past))⟩, angularE, readB.trans readE, inside, fun i => ?_,
    fun i => ⟨(powers i).1.trans (cuts i).2.2.sidePower, (powers i).2.1.trans (cuts i).2.2.path,
      (powers i).2.2.trans (cuts i).2.2.ordinary⟩⟩
  have cutI := (cuts i).2.2
  exact ⟨concatenatePath (cuts i).1 (kept i).1,
    ((le_add_of_nonneg_right dPositive).trans_eq cutI.anchor.symm).trans_eq (kept i).2.1.symm,
    (kept i).2.2.2.1.trans (cuts i).2.1, (kept i).2.2.2.2.1.trans cutI.epsilon,
    fun sign j => ((kept i).2.2.2.2.2 sign j).trans (cutI.rooms sign j).2.1⟩

#print axioms LaterTests.exists_cut_inside_on_tail

/-! ### The served rooms inside the earlier ones on a tail -/

/-- A tail of a family with uniform clock-free forward thresholds has them. -/
theorem uniformClockFree_tail {A : ControlledPacketTests F b R ℕ} (forward : A.UniformClockFreeThresholds)
    {index : ℕ → ℕ} (late : ∀ q, q ≤ index q) : (A.reindex index).UniformClockFreeThresholds := by
  intro H clockFree names backstep step
  obtain ⟨N, ready⟩ := forward H clockFree names backstep step
  exact ⟨N, fun q hq u hu => ready (index q) (hq.trans (late q)) u hu⟩

/-- A longer delay bounds the anchors of later tests as well. -/
theorem LaterTests.of_delay_le {joins : Finset (Fin m)} {old : ControlledPacketTests F b R ℕ}
    {mark : ∀ i, PacketFlagEvaluation Out (old.test i)} {A : ControlledPacketTests F b W ℕ}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {delay delay' : ℝ}
    (L : LaterTests joins old mark A seed delay) (longer : delay ≤ delay') : LaterTests joins old mark A seed delay' :=
  ⟨L.path, L.starts, fun i => (L.anchors i).trans (by linarith), L.lifts, L.angles, L.contours⟩

/-- Every tracked family of a shorter backstep is served at the request `W` along far rays after one history `gap`:
the lower ends of the rooms lie at least `gap` after a point past the cut where the far threshold of the family is
ready. The history is fixed with the request, before the family. -/
def ServesWithHistory (V : ServedChart C) (near : Set (ComplexSpace n)) (W : PacketRequest m n k b) (gap : ℝ) :
    Prop :=
  ∀ {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι} {O : StripTests n b ι}
    {box : Set (ComplexSpace n)}, Tracked V near A O box → R.backstep < W.backstep → box ⊆ W.ordinary.larger →
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ {κ : Type} (index : κ → ι) (lower time : κ → ℝ),
      (∀ a, (A.test (index a)).workingAnchor - R.backstep < lower a - gap) → (∀ a, lower a < time a) →
      (∀ a, far.Ready (A.test (index a)).path (lower a - gap)) → (∀ a, far.Ready (A.test (index a)).path (time a)) →
      ∃ (B : ControlledPacketTests F b W κ) (E : ∀ a, PacketFlagEvaluation C (B.test a)),
        Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ Nonempty (OrdinaryTaylorControl B W.taylorOrder) ∧
          CommonFar B B.threshold ∧ ∀ a, (B.test a).path = (A.test (index a)).path ∧
            lower a ≤ (B.test a).geometry.commonStart ∧ (B.test a).geometry.commonStart < time a ∧
            (B.test a).geometry.epsilon = W.maximumJoinEpsilon ∧ (B.test a).geometry.sidePower = V.power ∧
            (E a).lift = V.mark (B.test a).path.freeLog

set_option maxHeartbeats 1000000 in
/-- The service of `Tracked.serve` with its history fixed before the family: the history is the gap of the rays of the
service (`roomRays_of_explicit`), which reads the room service, the regime witness and the request only.
Source: `02-flags.tex:288–364,581–697`; `03-separation.tex:78–112,191–205`;
`04-calculus.tex:34–77,223–241,663–694,795–855`. -/
theorem Tracked.servesWithHistory {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
    {V : ServedChart C} {near : Set (ComplexSpace n)} (S : RoomService V near) (anchors : PacketRegimeWitness C₀)
    (bound : ℕ) (jet : W.jetOrder ≤ bound) (taylor : W.taylorOrder ≤ bound)
    (below : ∀ j, W.maximumJoinEpsilon j ≤ S.ceiling bound j) :
    ∃ gap : ℝ, 0 ≤ gap ∧ ServesWithHistory V near W gap := by
  obtain ⟨gap, gap0, rays⟩ := roomRays_of_explicit S.neighbourhood (S.servesStartsWith bound W jet taylor below)
    (S.slow V.order) V.room anchors
  refine ⟨gap, gap0, ?_⟩
  unfold ServesWithHistory
  intro R ι A O box T shorter within
  obtain ⟨far, common, ⟨Y⟩⟩ := rays A shorter T.explicit O box T.compact T.inside within T.range T.slow
  refine ⟨far, common, fun {κ} index lower time early before readyEarly ready => ?_⟩
  have late (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ lower a := by linarith [early a]
  let point (a : κ) : RealPoint V.chart A O far gap := RealPoint.ofEarly gap0 (index a) (time a) (lower a) (before a)
    (early a) ((T.started (index a)).trans (early a).le) (T.ray (index a) (early a).le) (readyEarly a) (ready a)
  let U := Y.actual.reindex point
  have starts (a : κ) : lower a ≤ (U.test a).geometry.commonStart := Y.started (point a)
  have oldCut (a : κ) : (A.test (index a)).workingAnchor - R.backstep ≤ (U.test a).geometry.commonStart :=
    (late a).trans (starts a)
  have startQ (a : κ) : (A.test (index a)).path.start ≤ (U.test a).geometry.commonStart :=
    (A.test (index a)).path_backstep.trans (oldCut a)
  have sources (a : κ) (t : ℝ) : packetRealSourcePath (U.test a) t = packetRealSourcePath (A.test (index a)) t := by
    rw [T.source]
    change Fin.append ((Y.actual.test (point a)).ordinary.real_reference t) _ = _
    unfold freePathInput
    rw [Y.ordinary (point a), O.test_reference]
    congr 1
    funext l
    change (Complex.exp ((Y.actual.test (point a)).path.freeLog t l)).re = _
    rw [Y.free_log (point a)]
  have agrees (a : κ) : AgreesAfter (U.test a).path (A.test (index a)).path (U.test a).geometry.commonStart :=
    AgreesAfter.of_backgrounds (Y.free_log (point a)).symm (Y.anchor (point a)).symm
      ((T.explicit (index a)).free_marks.symm.trans (Y.marks (point a)).symm)
      (fun l => (Y.free_reference (point a) l).symm)
      (fun u past => by
        have new := (Y.references (point a) u ((U.test a).geometry_backstep ▸ past)).2
        have old := (T.references (index a) u ((oldCut a).trans_lt past)).2
        rw [old]
        refine Eq.trans ?_ new.symm
        exact congrArg V.chart.realBackgroundFunction (sources a u).symm)
      (U.test a).geometry.path_start (startQ a)
  obtain ⟨B, E, tracked, angular, taylor, rates, data⟩ := Y.exists_tracked T.compact T.inside T.range T.slow point
    (fun a => (A.test (index a)).path) agrees startQ (fun a => T.whole (index a))
    fun a => (T.explicit (index a)).mono (oldCut a)
  refine ⟨B, E, tracked, angular, taylor, rates, fun a => ?_⟩
  obtain ⟨path, start, joins, power, lift⟩ := data a
  refine ⟨path, ?_, ?_, joins, power, ?_⟩
  · rw [start]
    exact starts a
  · rw [start]
    exact Y.before (point a)
  · rw [lift, Y.lifts (point a), path]

set_option maxHeartbeats 4000000 in
/-- On a tail of a tracked family whose working anchors recede, the tests are served at a request with a larger side
weight and a longer backstep, whose join ceilings are the old angles at the retained joins and at most half of them at
the others. The later rooms lie inside the earlier ones, and the later anchors lie at most
`max wait 0 + history + W.backstep + 3` after the earlier ones, with the history of the service: on the tail the far
threshold of the service is ready from the cut on, the lowered sides start one unit after the common start, and the
kept contours and the later bands need no delay.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158,223–241`. -/
theorem Tracked.exists_inside_on_tail {V : ServedChart C} {near : Set (ComplexSpace n)} {history : ℝ}
    (history0 : 0 ≤ history) (serve : ServesWithHistory V near W history) {A : ControlledPacketTests F b R ℕ}
    {O : StripTests n b ℕ} {box : Set (ComplexSpace n)} (T : Tracked V near A O box)
    (forward : A.UniformClockFreeThresholds) (far : Tendsto (fun i => (A.test i).workingAnchor) atTop atTop)
    (E : ∀ i, PacketFlagEvaluation C (A.test i)) (lifts : ∀ i, (E i).lift = V.mark (A.test i).path.freeLog)
    {eps : Fin m → ℝ} (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j) {K : ℝ} (low : 2 ≤ K)
    (high : K ≤ V.power) (powers : ∀ i, K ≤ (A.test i).geometry.sidePower) {joins : Finset (Fin m)}
    (shorter : R.backstep < W.backstep) (within : box ⊆ W.ordinary.larger)
    (margin : ∀ i, (A.test i).geometry.sideWeight + 1 ≤ W.minimumSideWeight)
    (held : ∀ j ∈ joins, W.maximumJoinEpsilon j = eps j)
    (halved : ∀ j, j ∉ joins → 2 * W.maximumJoinEpsilon j ≤ eps j) (wait : ℝ) :
    ∃ (N : ℕ) (index : ℕ → ℕ) (B : ControlledPacketTests F b W ℕ) (seed : ∀ i, PacketFlagEvaluation C (B.test i)),
      (∀ q, index q = q + N) ∧
      LaterTests joins (A.reindex index) (fun i => E (index i)) B seed (max wait 0 + history + W.backstep + 3) ∧
      Tracked V near B (O.reindex index) box ∧ B.InAngularRooms ∧ CommonFar B B.threshold ∧
      (∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test (index i)).geometry.room sign j).domain) ∧
      ∀ i, (B.test i).path = (A.test (index i)).path ∧
        (A.test (index i)).geometry.commonStart + wait ≤ (B.test i).geometry.commonStart ∧
        (B.test i).geometry.sidePower = K ∧ (B.test i).geometry.epsilon = W.maximumJoinEpsilon := by
  have same : SameFrame C C := ⟨rfl, rfl, rfl, rfl⟩
  -- the far threshold of the service holds from the cut on, on a tail
  obtain ⟨farRay, common, serveAt⟩ := serve T shorter within
  obtain ⟨N₀, ready₀⟩ := forward farRay common.clockFree common.expressions R.backstep (by linarith)
  let A₀ := A.reindex fun q => q + N₀
  let O₀ := O.reindex fun q => q + N₀
  have T₀ : Tracked V near A₀ O₀ box := T.reindex _
  have forward₀ : A₀.UniformClockFreeThresholds := uniformClockFree_tail forward fun q => Nat.le_add_right q N₀
  have far₀ : Tendsto (fun i => (A₀.test i).workingAnchor) atTop atTop := far.comp (tendsto_add_atTop_nat N₀)
  have readyTail (i : ℕ) (u : ℝ) (late : (A₀.test i).geometry.commonStart ≤ u) : farRay.Ready (A₀.test i).path u :=
    ready₀ (i + N₀) (Nat.le_add_left _ _) u ((A₀.test i).geometry_backstep.symm.le.trans late)
  -- the lower ends a history after the waiting time past the common start
  let gap := max wait 0 + history + 1
  have wait0 : 0 ≤ max wait 0 := le_max_right wait 0
  have gapPositive : 0 ≤ gap := by dsimp only [gap]; linarith
  let lower (i : ℕ) := (A₀.test i).geometry.commonStart + gap
  obtain ⟨B₁, E₁, T₁, ⟨⟨side, _⟩, paid, rooms₁⟩, _, rates₁, facts₁⟩ :=
    serveAt (κ := ℕ) (fun q => q + N₀) lower (fun i => lower i + 1)
    (fun i => by
      have cut := (A₀.test i).geometry_backstep
      show (A₀.test i).workingAnchor - R.backstep < lower i - history
      dsimp only [lower, gap]
      linarith)
    (fun i => lt_add_one _)
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
    (fun i => readyTail i _ (by dsimp only [lower, gap]; linarith))
  have path₁ (i : ℕ) : (B₁.test i).path = (A₀.test i).path := (facts₁ i).1
  have start₁ (i : ℕ) : (A₀.test i).geometry.commonStart + gap ≤ (B₁.test i).geometry.commonStart := (facts₁ i).2.1
  have before₁ (i : ℕ) : (B₁.test i).geometry.commonStart < (A₀.test i).geometry.commonStart + gap + 1 :=
    (facts₁ i).2.2.1
  have eps₁ (i : ℕ) : (B₁.test i).geometry.epsilon = W.maximumJoinEpsilon := (facts₁ i).2.2.2.1
  have power₁ (i : ℕ) : (B₁.test i).geometry.sidePower = V.power := (facts₁ i).2.2.2.2.1
  have lift₁ (i : ℕ) : (E₁ i).lift = V.mark (B₁.test i).path.freeLog := (facts₁ i).2.2.2.2.2
  have forward₁ := uniformForward_onPath forward₀ rates₁ path₁
    (fun i => (le_add_of_nonneg_right gapPositive).trans (start₁ i))
  have far₁ : Tendsto (fun i => (B₁.test i).workingAnchor) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_atTop_add_const_right _ (-R.backstep) far₀)
    show (A₀.test i).workingAnchor + -R.backstep ≤ (B₁.test i).workingAnchor
    have h := start₁ i
    rw [(A₀.test i).geometry_backstep, (B₁.test i).geometry_backstep] at h
    linarith [W.backstep_positive]
  -- the lowered sides one unit after the common start, on a further tail
  let c := max (2 * A.commonBound) (max (2 * B₁.commonBound) (max 512 (96 * Real.exp 1)))
  obtain ⟨N₂, power, B₂, E₂, enough, angular₂, parameters, read₂, widths, facts₂, _, _⟩ :=
    loweredSideRooms_on_tail B₁ forward₁ far₁ E₁ W.maximumJoinEpsilon_positive (fun i j => congrFun (eps₁ i) j)
      (w := side) (c := c) (K := K) (κ := 0) (fun i => (rooms₁ i).2.1.le) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) low le_rfl
      (fun i => by rw [add_zero, power₁ i]; exact high) A.bufferBound
  let A₂ := A₀.reindex fun q => q + N₂
  let O₂ := O₀.reindex fun q => q + N₂
  have T₂ : Tracked V near A₂ O₂ box := T₀.reindex _
  have forward₂ : A₂.UniformClockFreeThresholds := uniformClockFree_tail forward₀ fun q => Nat.le_add_right q N₂
  have far₂ : Tendsto (fun i => (A₂.test i).workingAnchor) atTop atTop := far₀.comp (tendsto_add_atTop_nat N₂)
  have angles₂ (i : ℕ) (j : Fin m) : (A₂.test i).geometry.epsilon j = eps j := angles (i + N₂ + N₀) j
  have path₂ (i : ℕ) : (B₂.test i).path = (A₂.test i).path := (facts₂ i).1.trans (path₁ (i + N₂))
  have start₂ (i : ℕ) : (A₂.test i).geometry.commonStart + gap ≤ (B₂.test i).geometry.commonStart := by
    have h : (A₂.test i).geometry.commonStart + gap ≤ (B₁.test (i + N₂)).geometry.commonStart := start₁ (i + N₂)
    rw [(facts₂ i).2.2.2.1]
    linarith
  have eps₂ (i : ℕ) : (B₂.test i).geometry.epsilon = W.maximumJoinEpsilon :=
    (facts₂ i).2.2.2.2.2.1.trans (eps₁ (i + N₂))
  let E₀ : ∀ i, PacketFlagEvaluation C (A₂.test i) := fun i => E (i + N₂ + N₀)
  have L₀ : LaterTests ∅ A₂ E₀ B₂ E₂ (max wait 0 + history + W.backstep + 3) := by
    refine ⟨fun i => ?_, fun i => (le_add_of_nonneg_right gapPositive).trans (start₂ i), fun i => ?_, fun i => ?_,
      fun _ j none => absurd none (Finset.notMem_empty j), fun _ _ j none => absurd none (Finset.notMem_empty j)⟩
    · have ordinary : (A₂.test i).ordinary.value = (B₂.test i).ordinary.value := by
        rw [T₂.ordinary i, (facts₂ i).2.1, T₁.ordinary (i + N₂)]
        exact (O₂.test_value _ _).trans (O₀.test_value _ _).symm
      unfold SamePacketPath
      rw [path₂ i]
      exact ⟨rfl, rfl, rfl, rfl, rfl, ordinary⟩
    · have before : (B₁.test (i + N₂)).geometry.commonStart < (A₂.test i).geometry.commonStart + gap + 1 :=
        before₁ (i + N₂)
      rw [(B₁.test (i + N₂)).geometry_backstep, (A₂.test i).geometry_backstep] at before
      rw [(facts₂ i).2.2.1]
      dsimp only [gap] at before
      linarith [R.backstep_positive]
    · rw [(facts₂ i).2.2.2.2.1, lift₁ (i + N₂), path₁ (i + N₂)]
      exact (lifts (i + N₂ + N₀)).symm
  have sideMargin (i : ℕ) : (A₂.test i).geometry.sideWeight + 1 ≤ (B₂.test i).geometry.sideWeight := by
    rw [(parameters i).1]
    exact (margin (i + N₂ + N₀)).trans paid
  have power₂ (i : ℕ) : (B₂.test i).geometry.sidePower ≤ (A₂.test i).geometry.sidePower :=
    (parameters i).2.trans_le (powers (i + N₂ + N₀))
  have constant (i : ℕ) : 2 * (A₂.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound (i + N₂ + N₀)) (by norm_num)).trans (le_max_left _ _)
  have before (i : ℕ) {u : ℝ} (late : (B₂.test i).geometry.commonStart < u) : (A₂.test i).geometry.commonStart < u :=
    ((le_add_of_nonneg_right gapPositive).trans (start₂ i)).trans_lt late
  have width : ∀ i sign j u, (B₂.test i).geometry.commonStart < u →
      2 * ((B₂.test i).geometry.room sign j).sideWidth u ≤ ((A₂.test i).geometry.room sign j).sideWidth u := by
    intro i sign j u late
    rw [(widths i sign j u late).1, path₂ i]
    exact twice_width_le_sideWidth _ sign j (before i late) (constant i)
      ((A.buffer_bound (i + N₂ + N₀)).trans enough)
  have collar : ∀ i sign j, j ∈ joins → ∀ u, (B₂.test i).geometry.commonStart < u →
      ((B₂.test i).geometry.room sign j).collarWidth u ≤ ((A₂.test i).geometry.room sign j).collarWidth u := by
    intro i sign j here u late
    rw [(widths i sign j u late).2, eps₂ i, held j here, path₂ i, ← angles₂ i j]
    exact width_le_collarWidth _ sign j (before i late)
      (by linarith [constant i, (A₂.test i).geometry.constant_positive])
  -- the kept contours, on a further tail
  obtain ⟨N₃, B₃, E₃, L₃, angular₃, read₃, facts₃⟩ := L₀.exists_contours_on_tail (joins := joins) same angular₂
    forward₂ far₂ sideMargin power₂ width
    (fun i j => by
      rw [eps₂ i, angles₂ i j]
      by_cases here : j ∈ joins
      · exact (held j here).le
      · linarith [halved j here, W.maximumJoinEpsilon_positive j])
    (fun i j here => by rw [eps₂ i, angles₂ i j]; exact held j here)
  let A₃ := A₂.reindex fun q => q + N₃
  have forward₃ : A₃.UniformClockFreeThresholds := uniformClockFree_tail forward₂ fun q => Nat.le_add_right q N₃
  have far₃ : Tendsto (fun i => (A₃.test i).workingAnchor) atTop atTop := far₂.comp (tendsto_add_atTop_nat N₃)
  have angles₃ (i : ℕ) (j : Fin m) : (A₃.test i).geometry.epsilon j = eps j := angles₂ (i + N₃) j
  have later₃ (i : ℕ) {u : ℝ} (late : (B₃.test i).geometry.commonStart < u) :
      (B₂.test (i + N₃)).geometry.commonStart < u := by
    rw [(facts₃ i).2.2.start] at late
    linarith
  -- the later bands inside the earlier ones, on a last tail
  obtain ⟨N₄, B, seed, L, angular, readB, inside, facts, kept⟩ := L₃.exists_cut_inside_on_tail same angular₃ forward₃
    far₃ (fun i => (sideMargin (i + N₃)).trans_eq (facts₃ i).2.2.sideWeight.symm)
    (fun i => (facts₃ i).2.2.sidePower.trans_le (power₂ (i + N₃)))
    (fun i sign j u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.2 u]
      exact width (i + N₃) sign j u (later₃ i late))
    (fun i sign j here u late => by
      rw [congrFun ((facts₃ i).2.2.rooms sign j).2.2.2.2.1 u]
      exact collar (i + N₃) sign j here u (later₃ i late))
    (fun i j here => by
      rw [(facts₃ i).2.2.epsilon, eps₂ (i + N₃), angles₃ i j]
      exact halved j here)
  let index : ℕ → ℕ := fun q => q + N₄ + N₃ + N₂ + N₀
  have pathB (i : ℕ) : (B.test i).path = (A.test (index i)).path :=
    (kept i).2.1.trans ((facts₃ (i + N₄)).2.2.path.trans (path₂ (i + N₄ + N₃)))
  have startB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).geometry.commonStart + gap ≤ (B.test i).geometry.commonStart := by
    refine (start₂ (i + N₄ + N₃)).trans ?_
    have first : (B₂.test (i + N₄ + N₃)).geometry.commonStart ≤ (B₃.test (i + N₄)).geometry.commonStart := by
      rw [(facts₃ (i + N₄)).2.2.start]
      linarith
    refine first.trans ?_
    rw [(B₃.test (i + N₄)).geometry_backstep, (B.test i).geometry_backstep]
    exact sub_le_sub_right (facts i).2.1 _
  have laterB (i : ℕ) :
      (A₂.test (i + N₄ + N₃)).workingAnchor - R.backstep ≤ (B.test i).workingAnchor - W.backstep := by
    rw [← (A₂.test (i + N₄ + N₃)).geometry_backstep, ← (B.test i).geometry_backstep]
    exact (le_add_of_nonneg_right gapPositive).trans (startB i)
  have ordinaryB (i : ℕ) : (B.test i).ordinary = (O.reindex index).test W.jetOrder i :=
    (kept i).2.2.trans ((facts₃ (i + N₄)).2.2.ordinary.trans
      ((facts₂ (i + N₄ + N₃)).2.1.trans (T₁.ordinary (i + N₄ + N₃ + N₂))))
  have names : B.threshold = B₁.threshold := readB.threshold.trans (read₃.threshold.trans read₂.threshold)
  have commonB : CommonFar B B.threshold := by
    unfold CommonFar at rates₁ ⊢
    rw [names]
    exact rates₁
  have waitLe : wait ≤ gap := by dsimp only [gap]; linarith [le_max_left wait 0]
  refine ⟨N₄ + N₃ + N₂ + N₀, index, B, seed, fun q => by show q + N₄ + N₃ + N₂ + N₀ = _; omega,
    L.of_delay_le (by linarith), (T.reindex index).of_later pathB ordinaryB laterB, angular,
    commonB, fun i sign j => inside i sign j, fun i => ⟨pathB i, ?_, ?_, ?_⟩⟩
  · exact (add_le_add le_rfl waitLe).trans (startB i)
  · exact (kept i).1.trans ((facts₃ (i + N₄)).2.2.sidePower.trans (parameters (i + N₄ + N₃)).2)
  · exact (facts i).2.2.2.1.trans ((facts₃ (i + N₄)).2.2.epsilon.trans (eps₂ (i + N₄ + N₃)))

#print axioms uniformClockFree_tail
#print axioms LaterTests.of_delay_le
#print axioms Tracked.servesWithHistory
#print axioms Tracked.exists_inside_on_tail

end Hilbert16.CleanRoom.JointGrowth
