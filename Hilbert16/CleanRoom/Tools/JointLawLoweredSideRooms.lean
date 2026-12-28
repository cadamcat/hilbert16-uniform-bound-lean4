import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation
import Hilbert16.CleanRoom.Calculus.SharedRoomTests
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawFirstVertical
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideAfterCommonDelay
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideProfile
import Hilbert16.CleanRoom.Tools.JointLawLoweredSideThreshold
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideGeometry
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideRooms
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedFamily
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSelectedRooms
import Hilbert16.CleanRoom.Tools.JointLawRoomComparisonReadback
import Hilbert16.CleanRoom.Tools.JointLawSideMargin
import Hilbert16.CleanRoom.Tools.JointLawUniformNativeRoomDrift
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
import Hilbert16.RequestRooms.AngularRooms
/-! # Rooms with lower sides on a whole family

A sequence of controlled tests with common forward thresholds and common join angles has rooms with a larger side weight
and a smaller side power after one common delay. The good contours, the determinations and the ordinary tests are kept.
When the power decreases by a fixed amount, the new rooms lie below the earlier sides.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205`; `04-calculus.tex:34–77,95–158`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.CleanRoom.RateFamilyPreparation Hilbert16.CleanRoom.Calculation
open Hilbert16.FlagContours
open private geometry_value from Hilbert16.CleanRoom.Calculus.RetainedSourceRoomPreparation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Side data serve from every later cut. -/
def PaidInwardSideFamily.later {P : FreePath F} {G : AngularGeometry P} {cut cut' w c K : ℝ}
    (side : PaidInwardSideFamily G cut w c K) (le : cut ≤ cut') : PaidInwardSideFamily G cut' w c K where
  height := side.height
  continuous := side.continuous
  height_le sign j u past := side.height_le sign j u (le.trans past)
  clearance sign j u past := side.clearance sign j u (le.trans past)
  defining := side.defining
  zero sign j u past := side.zero sign j u (le.trans past)
  approximate sign j z past := side.approximate sign j z (le.trans past)
  positive sign j u t past := side.positive sign j u t (le.trans past)
  buffer sign j z past := side.buffer sign j z (le.trans past)

set_option maxHeartbeats 1500000 in
/-- Lower sides after one common delay. The tests keep their paths, determinations, angles and good contours, and their
rooms have the prescribed widths. If the power decreases by a fixed amount, the rooms lie below the earlier sides.
Source: `02-flags.tex:581–634,659–697`; `03-separation.tex:43–54,91–112,142–147,191–205,1335–1392`;
`04-calculus.tex:34–77,95–158`. -/
theorem loweredSideRooms_after_common_delay (A : ControlledPacketTests F b R ℕ)
    (forward : A.UniformClockFreeThresholds) (flags : ∀ i, PacketFlagEvaluation C (A.test i)) {eps : Fin m → ℝ}
    (positive : ∀ j, 0 < eps j) (angles : ∀ i j, (A.test i).geometry.epsilon j = eps j)
    {w c K κ : ℝ} (raises : ∀ i, (A.test i).geometry.sideWeight ≤ w)
    (constant : 2 * A.commonBound ≤ c) (wide : 512 ≤ c) (clearance : 96 * Real.exp 1 ≤ c)
    (low : 2 ≤ K) (gap : 0 ≤ κ) (decrease : ∀ i, K + κ ≤ (A.test i).geometry.sidePower) (minimumBuffer : ℕ) :
    ∃ (power : ℕ) (delay : ℝ) (B : ControlledPacketTests F b R ℕ) (E : ∀ i, PacketFlagEvaluation C (B.test i)),
      minimumBuffer ≤ power ∧ 1 ≤ delay ∧ B.InAngularRooms ∧
      (∀ i, (B.test i).geometry.sideWeight = w ∧ (B.test i).geometry.sidePower = K) ∧ RoomComparisonReadback A B ∧
      (∀ i sign j u, (B.test i).geometry.commonStart < u →
        ((B.test i).geometry.room sign j).sideWidth u = 1 / (c * (B.test i).path.rate j u *
          (1 + (B.test i).path.referenceLog j u) ^ power) ∧
        ((B.test i).geometry.room sign j).collarWidth u = (B.test i).geometry.epsilon j / (c * ((B.test i).path.rate j u) ^ 2)) ∧
      (∀ i, (B.test i).path = (A.test i).path ∧ (B.test i).ordinary = (A.test i).ordinary ∧
        (B.test i).workingAnchor = (A.test i).workingAnchor + delay ∧
        (B.test i).geometry.commonStart = (A.test i).geometry.commonStart + delay ∧
        (E i).lift = (flags i).lift ∧ (B.test i).geometry.epsilon = (A.test i).geometry.epsilon ∧
        ∀ sign j u, (B.test i).geometry.commonStart < u →
          ((B.test i).geometry.room sign j).good u = ((A.test i).geometry.room sign j).good u) ∧
      (0 < κ → ∀ i sign j, ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).belowSide) ∧
      ∀ N, OrdinaryTaylorControl A N → Nonempty (OrdinaryTaylorControl B N) := by
  have paidWeight : R.minimumSideWeight ≤ w := (A.test 0).side_weight_guard.trans (by linarith [raises 0])
  have weight : 0 ≤ w := R.minimumSideWeight_positive.le.trans paidWeight
  have cPos : 0 < c := by linarith
  have nonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨C.firstBand, Finset.mem_univ _⟩
  let e := Finset.univ.inf' nonempty eps
  have ePositive : 0 < e := (Finset.lt_inf'_iff nonempty).mpr fun j _ => positive j
  have small i j : e ≤ (A.test i).geometry.epsilon j :=
    (Finset.inf'_le eps (Finset.mem_univ j)).trans_eq (angles i j).symm
  obtain ⟨H, numerical, growth⟩ := rateGapOrdinaryGrowth_of_first_vertical A (firstVerticalComparison_of_derivativeTaylor A)
  let numericalFamily := rateGapInput A H numerical growth
  have forwardN := (rateGapInput_uniformForward A forward numerical growth).clockFree
  have ratesN := rateGapInput_rates A numerical growth
  have powers (i : ℕ) : K ≤ (A.test i).geometry.sidePower := by linarith [decrease i]
  have high : K ≤ 4 := (powers 0).trans (A.test 0).geometry.sidePower_upper
  obtain ⟨power, powerLarge, delay₁, positiveDelay₁, paid⟩ :=
    loweredSides_after_common_delay numericalFamily forwardN ratesN raises low powers wide clearance ePositive small minimumBuffer
  have six : 6 ≤ power := (le_max_right _ _).trans ((le_max_left _ _).trans powerLarge)
  -- a delay after which the margin between the sides holds
  obtain ⟨delay₂, margin⟩ : ∃ delay₂ : ℝ, 0 < κ → ∀ i sign j u h, (A.test i).geometry.commonStart + delay₂ ≤ u →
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
      obtain ⟨wait, waitPositive, ready⟩ := forwardN.exists_common_delay T clockFree named
      refine ⟨max wait (start + A.anchorFloor + R.backstep), fun _ i sign j u h late past between barrier => ?_⟩
      let G := (A.test i).geometry
      have readyAt : T.Ready (A.test i).path u := by
        apply ready i u
        change (A.test i).workingAnchor - R.backstep + wait ≤ u
        rw [← (A.test i).geometry_backstep]
        linarith [le_max_left wait (start + A.anchorFloor + R.backstep)]
      have afterStart : start ≤ u := by
        have lower := (A.anchor_floor i).trans (A.test i).working_anchor_after_tuning
        rw [(A.test i).geometry_backstep] at late
        linarith [le_max_right wait (start + A.anchorFloor + R.backstep)]
      have pastRoom : (G.room sign j).start < u := (G.common_start sign j).trans_lt past
      exact below G sign j u h w c c K ratio power pastRoom
        (readyAt (.logarithm j, floor) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))) low (decrease i) (raises i)
        (by linarith) six ratioPositive smallRatio
        (controls i sign j u afterStart pastRoom fun d h => readyAt d (List.mem_append_left _ h)) between barrier
    · exact ⟨0, fun positive => absurd positive strict⟩
  let delay := max delay₁ delay₂
  have positiveDelay : 1 ≤ delay := positiveDelay₁.trans (le_max_left _ _)
  have big (i : ℕ) : 2 * (A.test i).geometry.constant ≤ c :=
    (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num)).trans constant
  let cut (i : ℕ) := (A.test i).geometry.commonStart + delay
  have cutLater (i : ℕ) : (A.test i).geometry.commonStart + delay₁ ≤ cut i := add_le_add_right (le_max_left _ _) _
  have chosen (i : ℕ) :=
    PaidInwardSideFamily.toRooms (A.test i).geometry (cut := cut i) (w := w) (c := c) (K := K) (power := power)
      (by dsimp [cut]; linarith) (raises i) (big i)
      ((A.buffer_bound i).trans ((le_max_left _ _).trans ((le_max_left _ _).trans powerLarge)))
      low high (fun j u past => (paid i).2 j u ((cutLater i).trans past)) ((paid i).1.some.later (cutLater i))
  let rooms (i : ℕ) := (chosen i).choose
  let G (i : ℕ) : AngularGeometry (A.test i).path := (rooms i).geometry
  have start (i : ℕ) : (G i).commonStart = cut i := rfl
  have inside (i : ℕ) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain := (rooms i).domain_subset sign j
  have errorBound (i : ℕ) (u : ℝ) (past : (G i).commonStart ≤ u) : (G i).error.value u ≤ A.geometry_error.value u := by
    change (A.test i).geometry.error.value u ≤ A.geometry_error.value u
    apply A.geometry_error_bound
    rw [← (A.test i).geometry_backstep]
    have after : cut i ≤ u := start i ▸ past
    exact (le_add_of_nonneg_right (by linarith : 0 ≤ delay)).trans after
  have below (strict : 0 < κ) (i : ℕ) (sign : Bool) (j : Fin m) :
      ((G i).room sign j).domain ⊆ ((A.test i).geometry.room sign j).belowSide := by
    intro z hz
    have past : cut i < z.re := ((rooms i).start sign j) ▸ hz.1
    have old : (A.test i).geometry.commonStart < z.re := by dsimp only [cut] at past; linarith
    refine ⟨inside i sign j hz, ?_⟩
    let B := (rooms i).room sign j
    have started : B.start < z.re := hz.1
    have widths := (chosen i).choose_spec.1 sign j z.re past
    have goodB : B.good z.re = ((A.test i).geometry.room sign j).good z.re := (rooms i).good sign j z.re past
    have order := B.ordered z.re started
    have collarB := B.collar_positive z.re started
    have sideB := B.side_positive z.re started
    let p := atHeight sign z.re (B.side z.re)
    have onSide : p ∈ B.domain :=
      Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods.ec_side_height_mem_band B started
    have column : p.re = z.re := atHeight_re sign z.re _
    have barrier := (Complex.abs_re_le_norm _).trans ((rooms i).approximation sign j p onSide)
    rw [Complex.sub_re, (rooms i).equation sign j z.re past, zero_sub, abs_neg, column] at barrier
    have paidSide := margin strict i sign j z.re (B.side z.re)
      ((add_le_add_right (le_max_right delay₁ delay₂) _).trans past.le) old
      ⟨by rw [← goodB]; linarith, (rooms i).side sign j z.re past⟩ (abs_le.mp barrier).1
    have upper : B.upper z.re = B.side z.re + 2 * B.sideWidth z.re := widths.1
    have width : B.sideWidth z.re = 1 / (c * (A.test i).path.rate j z.re *
      (1 + (A.test i).path.referenceLog j z.re) ^ power) := widths.2.1
    have height : signedHeight sign z < B.upper z.re := hz.2.2
    rw [upper, width] at height
    linarith
  obtain ⟨B, tests, threshold, _, taylor⟩ :=
    Hilbert16.CleanRoom.ControlledPacketTests.onSubgeometry_with_side_guard A G
      (fun i => (le_add_of_nonneg_right (by linarith : 0 ≤ delay)).trans_eq (start i).symm)
      inside (fun _ => rfl) (fun _ => paidWeight) (fun _ => rfl) (fun _ => rfl)
      A.geometry_error errorBound (fun _ => rfl) c (fun _ => le_max_right _ _) power (fun _ => le_rfl)
  have read (i : ℕ) {Z : Type} (f : ∀ {P : FreePath F}, AngularGeometry P → Z) :
      f (B.test i).geometry = f (G i) := geometry_value (tests i).1 (tests i).2.2.1 f
  have same (i : ℕ) : SamePacketPath (A.test i) (B.test i) := by
    unfold SamePacketPath
    rw [(tests i).1, (tests i).2.1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have subset (i : ℕ) (sign : Bool) (j : Fin m) :
      ((B.test i).geometry.room sign j).domain ⊆ ((A.test i).geometry.room sign j).domain :=
    (read i (fun g => (g.room sign j).domain)).symm ▸ inside i sign j
  let E (i : ℕ) : PacketFlagEvaluation C (B.test i) :=
    Hilbert16.CleanRoom.PacketFlagEvaluation.onRetainedSubrooms (flags i)
      (funext (PacketTest.SameInputs.input_eq (same i))) (subset i)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).background z l)]; rfl)
      (fun sign j l z => by rw [read i (fun g => (g.determination sign j).logarithm l z)]; rfl)
  have readback : RoomComparisonReadback A B := ⟨threshold, subset, fun i sign j z _ =>
    read i (fun g => (g.determination sign j).logarithm j z),
    fun i => (read i (fun g => g.sidePower)).trans_le (powers i)⟩
  refine ⟨power, delay, B, E, (le_max_right _ _).trans powerLarge, positiveDelay,
    ⟨⟨w, eps⟩, paidWeight, ?_⟩,
    fun i => ⟨read i (fun g => g.sideWeight), read i (fun g => g.sidePower)⟩, readback, ?_, ?_,
    fun strict i sign j => (read i (fun g => (g.room sign j).domain)).symm ▸ below strict i sign j, taylor⟩
  · intro i
    refine ⟨fun j => (read i (fun g => g.epsilon j)).trans (angles i j),
      read i (fun g => g.sideWeight), ?_, ?_, ?_⟩
    · intro sign j u past
      rw [read i (fun g => (g.room sign j).start)] at past
      have widths := (chosen i).choose_spec.1 sign j u (((rooms i).start sign j) ▸ past)
      rw [read i (fun g => (g.room sign j).upper u), read i (fun g => (g.room sign j).side u),
        read i (fun g => (g.room sign j).sideWidth u), read i (fun g => g.constant),
        read i (fun g => g.bufferPower), (tests i).1]
      refine ⟨widths.1.le, ?_⟩
      change ((rooms i).room sign j).sideWidth u ≤ 2 / (c * (A.test i).path.rate j u *
        (1 + (A.test i).path.referenceLog j u) ^ power)
      rw [widths.2.1]
      apply div_le_div_of_nonneg_right (by norm_num)
      have before : ((A.test i).geometry.room sign j).start < u :=
        ((A.test i).geometry.common_start sign j).trans_lt (by linarith [((rooms i).start sign j) ▸ past])
      have rpos := (A.test i).geometry.rates_positive sign j u before
      have lpos := (A.test i).geometry.reference_positive sign j j u before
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
    · rw [(tests i).2.2.2, start i]
      dsimp [cut]
      rw [(A.test i).geometry_backstep]
      ring
    · intro sign j u past
      rw [read i (fun g => g.commonStart), start i] at past
      rw [read i (fun g => (g.room sign j).good u)]
      exact (rooms i).good sign j u past

#print axioms loweredSideRooms_after_common_delay

end Hilbert16.CleanRoom.JointGrowth
