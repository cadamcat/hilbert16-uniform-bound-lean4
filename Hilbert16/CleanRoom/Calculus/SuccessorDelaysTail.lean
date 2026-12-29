import Hilbert16.Blueprint.FlagCalculus.FiniteTrialAccess
import Hilbert16.CleanRoom.Calculus.RoomRays
import Hilbert16.CleanRoom.Calculus.TrackedInside
/-! # The successor's delays on a tail with receding anchors

The delays of the later families of tracked tests (`Tracked.later`) wait for clock-free thresholds and for absolute
floors fixed by the moduli of the family (`03-separation.tex:91–97`: sufficiently far starts may depend on the
request). On a tail of a family whose working anchors recede, the clock-free thresholds hold from one unit before the
cut on, and the absolute floors lie below the late common starts, so the delays are numbers of the requests. This file
gives these delays one by one on the tail.
Source: `02-flags.tex:581–630,659–697`; `03-separation.tex:43–54,91–112,142–147,1335–1392`. -/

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

end Hilbert16.CleanRoom.JointGrowth
