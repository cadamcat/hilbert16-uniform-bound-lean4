import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialCollarCost
import Hilbert16.ChartRoomContinuation.InitialFringeRatio
import Hilbert16.ChartRoomContinuation.InitialShiftedInwardBarrier
import Hilbert16.ChartRoomContinuation.InitialShiftedInwardBuffer
import Hilbert16.ChartRoomContinuation.InitialShiftedSideContour
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerRoom
import Hilbert16.ChartRoomContinuation.InitialSixthPowerRetainedBuffer
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Sixth-power chart geometry with a corrected side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Bounds at the prescribed constant and exponent that depend on the
quantitative path estimates. The contour and collar bounds come from the
phase construction. Source `02-flags.tex:366–424,581–630,793–829`. -/
structure InitialShiftedGeometryControls {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (base : AngularGeometry P) (c : ℝ) (p : ℕ) : Prop where
  real_rate_bounds : ∀ i u, base.commonStart < u →
    P.referenceLog i u / c ≤ P.rate i u ∧
      P.rate i u ≤ c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ p
  real_gap_bounds : ∀ i l u, base.commonStart < u → i < l →
    (P.referenceLog i u - P.referenceLog l u) / c ≤ P.rate i u - P.rate l u ∧
      P.rate i u - P.rate l u ≤ c * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ p
  relative_gap_speed : ∀ (i : Fin m) (h : i.val + 1 < m) u, base.commonStart < u →
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ c * P.rate ⟨i.val + 1, h⟩ u
  reference_jet_bounds : ∀ i r u, 0 < r → r ≤ base.jetOrder → base.commonStart < u →
    ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤
      c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ p
  gap_jet_bounds : ∀ i l r u, i < l → 0 < r → r ≤ base.jetOrder → base.commonStart < u →
    ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
      c * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ p
  free_path_jets : ∀ sign j l r z, j ≤ F.freeNode l → r ≤ base.jetOrder →
    z ∈ (base.room sign j).domain → |z.im| ≤ 2 / P.rate j z.re →
    ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (c * P.referenceLog (F.freeNode l) z.re)
  exceptional_speed_bound : ∀ sign (j : Fin m) (h : 0 < j.val) z,
    z ∈ (base.room sign j).domain →
    P.scale j z.re / (1 + P.referenceLog j z.re) ^ 6 ≤ ((base.determination sign j).scale j z).re →
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
      c * P.enteringExceptional j + base.error.value z.re * ((base.determination sign j).scale j z).re
  exceptional_large_speed : ∀ sign (j : Fin m) (h : 0 < j.val) u,
    (base.room sign j).start < u → c < P.enteringExceptional j →
    Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / c ≤ P.rate ⟨j.val - 1, by omega⟩ u

/-- Assemble the corrected sixth-power room at prescribed quantitative
controls, keeping the broad room's determination, good contour and lower edge.
Source `02-flags.tex:581–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialShiftedSixthPowerGeometry_exists_at_constant
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) (same : ∀ sign j i, D sign j = D sign i)
    (base : AngularGeometry P) {cut : ℝ} (cutLate : T.S0 < cut)
    (baseStart : base.commonStart = cut) (baseDet : ∀ sign j, base.determination sign j = D sign j)
    (baseWeight : base.sideWeight = T.w) (basePower : base.sidePower = T.K) (power : T.K = 4)
    {c : ℝ} {p : ℕ} (constant : 4 ≤ c) (controls : InitialShiftedGeometryControls base c p)
    (baseRoot : ∀ sign j u, cut < u → j.val = 0 →
      (base.room sign j).lower u = -(1 / P.rate j u))
    (baseGood : ∀ sign j u, cut < u → (base.room sign j).good u = T.good sign j u)
    (baseCollar : ∀ sign j, (base.room sign j).collarWidth = T.cw j)
    (baseUpper : ∀ sign j u, cut < u → (base.room sign j).upper u = T.upr sign j u)
    (ratioError : ∀ u, cut < u → ∀ i l, i < l →
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) ≤ base.error.value u)
    (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (shiftError : ∀ u, cut < u → shift u ≤ base.error.value u) :
    ∃ G : AngularGeometry P, G.commonStart = cut ∧ G.constant = c ∧ G.polylogPower = p ∧
      G.jetOrder = base.jetOrder ∧ G.error = base.error ∧
      G.epsilon = base.epsilon ∧ G.bufferPower = 6 ∧ G.sidePower = 4 ∧ G.sideWeight = T.w ∧
      (∀ sign j, G.determination sign j = D sign j) ∧
      (∀ sign j u, cut < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      ∀ sign j u, cut < u →
        (G.room sign j).collarWidth u = T.cw j u ∧
        T.side sign j u ≤ (G.room sign j).side u ∧
        T.lroot sign j 1 u ≤ (G.room sign j).side u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u ((G.room sign j).side u))).re + shift u = 0 ∧
        (G.room sign j).sideWidth u = 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ 6) ∧
        (G.room sign j).upper u = (G.room sign j).side u + 2 * (G.room sign j).sideWidth u := by
  classical
  have cPositive : 0 < c := by linarith
  have broadStart (sign : Bool) (j : Fin m) : (base.room sign j).start = cut :=
    (base.common_start sign j).trans baseStart
  have epsilon (j : Fin m) : base.epsilon j = T.ε j := by
    have late : cut < cut + 1 := by linarith
    have broadLate := (broadStart true j).trans_lt late
    have old := base.good_equation true j (cut + 1) broadLate
    rw [baseGood true j _ late, baseDet] at old
    have stage := cutLate.trans late
    exact (div_left_inj' ((T.reg stage).rate_pos' j).ne').mp
      (old.symm.trans (T.good_eq true j stage).1)
  choose side continuousSide sideFacts using fun sign j =>
    initialSetup_exists_shifted_side T sign j shift continuousShift shiftBounds
  have bracket (sign : Bool) (j : Fin m) (u : ℝ) (hu : T.S0 < u) :
      side sign j u ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u) :=
    ⟨(sideFacts sign j u hu).1.le, (sideFacts sign j u hu).2.1.le⟩
  choose room roomStart roomLower roomGood roomCollar included shape using fun sign j =>
    initialShiftedSixthPowerRoom_exists T sign j (base.room sign j) cutLate (c := c) constant
      (broadStart sign j) (baseGood sign j) (baseCollar sign j) (baseUpper sign j)
      (side sign j) (continuousSide sign j) (bracket sign j)
  have oldLate {sign : Bool} {j : Fin m} {u : ℝ} (hu : (room sign j).start < u) :
      (base.room sign j).start < u := by
    simpa only [broadStart sign j, roomStart sign j] using hu
  have commonLate {sign : Bool} {j : Fin m} {u : ℝ} (hu : (room sign j).start < u) :
      base.commonStart < u := by
    simpa only [baseStart, roomStart sign j] using hu
  have pastCut {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) : cut < z.re := by
    have hu := hz.1
    rwa [roomStart] at hu
  have top {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      signedHeight sign z < T.upr sign j z.re := by
    have late := pastCut hz
    exact (hz.2.2.trans (shape sign j z.re late).2.2.2).trans_eq (baseUpper sign j _ late)
  have prevLower (sign : Bool) (j : Fin m) (h : 0 < j.val) (u : ℝ) (late : cut < u) :
      (room sign j).lower u = (room sign ⟨j.val - 1, by omega⟩).good u -
        (room sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    rw [roomLower, roomGood, roomCollar]
    exact base.entering_boundary sign j h u (by rwa [baseStart])
  have lowerBound {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      -(1 / P.rate j z.re) ≤ signedHeight sign z := by
    have late := pastCut hz
    have below := hz.2.1
    change (room sign j).lower z.re < signedHeight sign z at below
    by_cases root : j.val = 0
    · rw [roomLower, baseRoot sign j z.re late root] at below
      exact below.le
    · have h := Nat.pos_of_ne_zero root
      rw [prevLower sign j h z.re late] at below
      have prevLate : (room sign ⟨j.val - 1, by omega⟩).start < z.re := by rwa [roomStart]
      obtain ⟨good, collar⟩ := (room sign ⟨j.val - 1, by omega⟩).collar_small z.re prevLate
      have positive := div_pos one_pos ((T.reg (cutLate.trans late)).rate_pos' j)
      linarith only [below, good, collar, positive]
  have inRoomOrWedge {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      T.InRoom sign j z.re (signedHeight sign z) ∨ |signedHeight sign z| ≤ 1 / P.rate j z.re := by
    by_cases h : -(T.good sign j z.re / 4) ≤ signedHeight sign z
    · exact .inl ⟨h, top hz⟩
    · right
      have negative : signedHeight sign z < 0 := by
        linarith only [lt_of_not_ge h, T.good_pos sign j (cutLate.trans (pastCut hz))]
      rw [abs_of_neg negative]
      linarith only [lowerBound hz]
  have heightPhase {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      |signedHeight sign z| ≤ 2 / P.rate j z.re ∧
        |th (D sign j) sign j z.re (signedHeight sign z)| ≤ Real.pi / 2 := by
    let u := z.re
    let t := signedHeight sign z
    have late := cutLate.trans (pastCut hz)
    rcases inRoomOrWedge hz with h | h
    · exact ⟨h.habs T late, h.abs_th_le T late⟩
    · have rate := (T.reg late).rate_pos' j
      have height : |t| ≤ 2 / P.rate j u :=
        h.trans (div_le_div_of_nonneg_right (by norm_num) rate.le)
      have ownHeight : |t| * P.rate j u ≤ 1 := (le_div_iff₀ rate).mp h
      have close := th_close H sign (le_refl j) (T.start_lt late) (in_range (T.reg late) T.hw height)
      have small : H.error.value u * |t| * P.rate j u ≤ 1 / 100 := by
        rw [mul_assoc]
        exact (mul_le_of_le_one_right (H.error.nonnegative u) ownHeight).trans (T.err_le late)
      refine ⟨height, ?_⟩
      let θ := th (D sign j) sign j u t
      change |θ| ≤ Real.pi / 2
      have pair := abs_add_le (θ - t * P.rate j u) (t * P.rate j u)
      rw [sub_add_cancel, abs_mul, abs_of_pos rate] at pair
      have δ : |θ - t * P.rate j u| ≤ 1 / 100 := close.trans small
      linarith only [pair, δ, ownHeight, Real.pi_gt_three]
  have heightBound {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      |z.im| ≤ 2 / P.rate j z.re := by
    simpa only [signedHeight, abs_mul, abs_lateralSign, one_mul] using (heightPhase hz).1
  let corrected (sign : Bool) (j : Fin m) (z : ℂ) :=
    (D sign j).barrier j T.w T.K z + (shift z.re : ℂ)
  have root (sign : Bool) (j : Fin m) (u : ℝ) (late : cut < u) :
      (corrected sign j (atHeight sign u ((room sign j).side u))).re = 0 := by
    rw [show (room sign j).side u = side sign j u from (shape sign j u late).1]
    simp only [corrected, Complex.add_re, Complex.ofReal_re, atHeight_re]
    exact (sideFacts sign j u (cutLate.trans late)).2.2.2
  have inward {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain)
      (below : signedHeight sign z < (room sign j).side z.re) : 0 < (corrected sign j z).re := by
    have cutPast := pastCut hz
    have late := cutLate.trans cutPast
    have sideEq := (shape sign j z.re cutPast).1
    rw [sideEq] at below
    have positive := initialSetup_shifted_inward_positive T sign j late (inRoomOrWedge hz)
      (shiftBounds _ late).1 (bracket sign j _ late) (sideFacts sign j _ late).2.2.2 below
    rw [atHeight_signedHeight] at positive
    exact positive
  have buffer {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain)
      (below : signedHeight sign z ≤ (room sign j).side z.re) :
      T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D sign j).scale i z).re) +
        P.scale j z.re / (c * Real.rpow (P.referenceLog j z.re) (T.K + 1)) ≤
          ((D sign j).scale j z).re := by
    have cutPast := pastCut hz
    have late := cutLate.trans cutPast
    have nonnegative : 0 ≤ (corrected sign j z).re := by
      rcases below.lt_or_eq with strict | eq
      · exact (inward hz strict).le
      · have zero := root sign j z.re cutPast
        rw [← eq, atHeight_signedHeight] at zero
        exact zero.ge
    have angular := heightPhase hz
    have rhs : 0 ≤ ((D sign j).barrier j T.w T.K (atHeight sign z.re (signedHeight sign z))).re + shift z.re := by
      rwa [atHeight_signedHeight]
    have h := initialSetup_shifted_inward_buffer T sign j late angular.1 angular.2 power
      constant (shiftBounds _ late).2 rhs
    rwa [atHeight_signedHeight] at h
  have retained {sign : Bool} {j i : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) (ji : j ≤ i) :
      P.scale i z.re / (1 + P.referenceLog i z.re) ^ 6 ≤ ((D sign j).scale i z).re := by
    have h := initialSetup_retained_sixth_power T compatible sign (same sign) ji
      (cutLate.trans (pastCut hz)) (lowerBound hz) (top hz)
    rwa [atHeight_signedHeight] at h
  have nextUpper (sign : Bool) {j : Fin m} (next : j.val + 1 < m) (u : ℝ) (late : cut < u) :
      (room sign j).upper u ≤ (room sign ⟨j.val + 1, next⟩).good u -
        (room sign ⟨j.val + 1, next⟩).collarWidth u := by
    calc
      _ ≤ (base.room sign j).upper u := (shape sign j u late).2.2.2.le
      _ = T.upr sign j u := baseUpper sign j u late
      _ ≤ T.good sign ⟨j.val + 1, next⟩ u - T.cw ⟨j.val + 1, next⟩ u :=
        T.upr_le_next compatible sign j next (cutLate.trans late)
      _ = _ := by rw [roomGood, roomCollar, baseGood _ _ _ late, baseCollar]
  have nextGoodAbove (sign : Bool) (j : Fin m) (u : ℝ) (late : cut < u) :
      (room sign j).good u - (room sign j).collarWidth u < (room sign j).upper u := by
    have hu : (room sign j).start < u := by rwa [roomStart]
    obtain ⟨_, middle, high⟩ := (room sign j).ordered u hu
    have cw := (room sign j).collar_positive u hu
    have sw := (room sign j).side_positive u hu
    linarith only [middle, high, cw, sw]
  have nextInside {sign : Bool} {j : Fin m} {z : ℂ} (next : j.val + 1 < m)
      (hz : z ∈ (room sign j).domain)
      (lower : (room sign j).good z.re - (room sign j).collarWidth z.re < signedHeight sign z) :
      z ∈ (room sign ⟨j.val + 1, next⟩).domain := by
    let j' : Fin m := ⟨j.val + 1, next⟩
    have late := pastCut hz
    have positive : 0 < j'.val := by dsimp [j']; omega
    have prev : (⟨j'.val - 1, by omega⟩ : Fin m) = j := by apply Fin.ext; simp [j']
    have entry := prevLower sign j' positive z.re late
    rw [prev] at entry
    refine ⟨by rwa [roomStart], ?_, ?_⟩
    · rwa [entry]
    · exact (hz.2.2.trans_le (nextUpper sign next _ late)).trans (nextGoodAbove sign j' _ late)
  let G : AngularGeometry P :=
    { base with
      room := room
      common_start := fun sign j => (roomStart sign j).trans baseStart.symm
      constant := c
      constant_positive := cPositive
      polylogPower := p
      bufferPower := 6
      domain_inside := fun sign j _ hz => base.domain_inside sign j (included sign j hz)
      path_domain := fun sign j _ hz => base.path_domain sign j (included sign j hz)
      reference_positive := fun sign j i u hu => base.reference_positive sign j i u (oldLate hu)
      real_rate_bounds := fun _ _ i u hu => controls.real_rate_bounds i u (commonLate hu)
      real_rate_order := fun sign j i l u hu il => base.real_rate_order sign j i l u (oldLate hu) il
      real_gap_bounds := fun _ _ i l u hu il => controls.real_gap_bounds i l u (commonLate hu) il
      relative_gap_speed := fun _ _ i h u hu => controls.relative_gap_speed i h u (commonLate hu)
      reference_jet_bounds := fun _ _ i r u hr hN hu => controls.reference_jet_bounds i r u hr hN (commonLate hu)
      gap_jet_bounds := fun _ _ i l r u il hr hN hu => controls.gap_jet_bounds i l r u il hr hN (commonLate hu)
      second_rate_small := fun sign j i u hu => base.second_rate_small sign j i u (oldLate hu)
      angular_width := fun _ j z hz =>
        (heightBound hz).trans (div_le_div_of_nonneg_right (by linarith)
          ((T.reg (cutLate.trans (pastCut hz))).rate_pos' j).le)
      angular_real := fun sign j i z ji hz => base.angular_real sign j i z ji (included sign j hz)
      angular_imaginary := fun sign j i z ji hz => base.angular_imaginary sign j i z ji (included sign j hz)
      angular_gap := fun sign j i l z ji il hz => base.angular_gap sign j i l z ji il (included sign j hz)
      angular_speed := fun sign j i z ji hz => base.angular_speed sign j i z ji (included sign j hz)
      vertical_real_speed := fun sign j i z ji hz => base.vertical_real_speed sign j i z ji (included sign j hz)
      horizontal_phase := fun sign j => by
        obtain ⟨a, U, h⟩ := base.horizontal_phase sign j
        exact ⟨a, U, fun z hz hu => h z (included sign j hz) hu⟩
      free_path_jets := fun sign j l r z jl hr hz =>
        controls.free_path_jets sign j l r z jl hr (included sign j hz) (heightBound hz)
      collar_width_lower := fun sign j u hu => by
        have late : cut < u := by rwa [roomStart] at hu
        have rate := (T.reg (cutLate.trans late)).rate_pos' j
        rw [roomCollar, baseCollar, epsilon, Setup.cw]
        exact div_le_div_of_nonneg_left (T.ε_pos j).le (by positivity)
          (mul_le_mul_of_nonneg_right constant (sq_nonneg _))
      collar_width_upper := fun sign j u hu => by
        have late : cut < u := by rwa [roomStart] at hu
        have rate := (T.reg (cutLate.trans late)).rate_pos' j
        rw [roomCollar, baseCollar, epsilon, Setup.cw, div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          _ ≤ (4 * c) * (T.ε j * P.rate j u ^ 2) :=
            le_mul_of_one_le_left (mul_nonneg (T.ε_pos j).le (sq_nonneg _)) (by linarith)
          _ = _ := by ring
      collar_width_quarter := fun sign j u hu => by
        rw [roomCollar]
        exact base.collar_width_quarter sign j u (oldLate hu)
      side_width_lower := fun sign j u hu => by
        have late : cut < u := by rwa [roomStart] at hu
        have rate := (T.reg (cutLate.trans late)).rate_pos' j
        have f : 0 < 1 + P.referenceLog j u := by linarith [(T.reg (cutLate.trans late)).f_ge j]
        rw [(shape sign j u late).2.1]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rates_positive := fun sign j u hu => base.rates_positive sign j u (oldLate hu)
      good_equation := fun sign j u hu => by
        rw [roomGood]
        exact base.good_equation sign j u (oldLate hu)
      good_phase := fun sign j u hu => by
        rw [roomGood]
        exact base.good_phase sign j u (oldLate hu)
      sideDefining := corrected
      side_equation := fun sign j u hu => root sign j u (by rwa [roomStart] at hu)
      side_approximation := fun sign j z hz => by
        have late := pastCut hz
        change ‖corrected sign j z -
          (base.determination sign j).barrier j base.sideWeight base.sidePower z‖ ≤ _
        rw [baseDet, baseWeight, basePower]
        simp only [corrected, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (shiftBounds _ (cutLate.trans late)).1]
        exact shiftError _ late
      good_cost := fun sign j z hz => by
        have late := pastCut hz.1
        have close := hz.2
        change |signedHeight sign z - (room sign j).good z.re| < (room sign j).collarWidth z.re at close
        rw [roomGood, roomCollar, baseGood _ _ _ late, baseCollar] at close
        have h := initialSetup_good_cost T sign j (cutLate.trans late) constant close
        rw [atHeight_signedHeight] at h
        rwa [baseDet, epsilon]
      retained_buffer := fun sign j i z ji hz => by
        rw [baseDet]
        exact retained hz ji
      side_buffer := fun sign j z hz => by
        simp only [baseDet, baseWeight, basePower]
        exact buffer hz.1 hz.2.2
      later_ratio := fun sign j i l z ji il hz => by
        have late := pastCut hz.1
        have lower := hz.2.1
        change (room sign j).good z.re - (room sign j).collarWidth z.re < signedHeight sign z at lower
        rw [roomGood, roomCollar, baseGood _ _ _ late, baseCollar] at lower
        have h := T.fringe_ratio_before_upper sign ji il (cutLate.trans late) lower (top hz.1)
        rw [atHeight_signedHeight] at h
        have positive : 0 ≤ ((D sign j).scale i z).re := by
          have ref : 0 < 1 + P.referenceLog i z.re := by linarith [(T.reg (cutLate.trans late)).f_ge i]
          exact (div_nonneg (Real.exp_pos _).le (pow_nonneg ref.le 6)).trans (retained hz.1 ji.le)
        rw [baseDet]
        exact h.trans (mul_le_mul_of_nonneg_right (ratioError _ late i l il) positive)
      later_join_cost := fun sign j i z ji hz => by
        refine base.later_join_cost sign j i z ji ⟨included sign j hz.1, ?_⟩
        have close := hz.2
        rwa [roomGood, roomCollar] at close
      exceptional_speed_bound := fun sign j h z hz => by
        have r := retained hz (le_refl j)
        rw [← baseDet sign j] at r
        exact controls.exceptional_speed_bound sign j h z (included sign j hz) r
      exceptional_large_speed := fun sign j h u hu b => controls.exceptional_large_speed sign j h u (oldLate hu) b
      entering_boundary := fun sign j h u hu => prevLower sign j h u (by rwa [baseStart] at hu)
      contours_nested := fun sign j h u hu => by
        have late : cut < u := by rwa [baseStart] at hu
        have roomLate : (room sign j).start < u := by rwa [roomStart]
        exact ((room sign j).ordered u roomLate).2.2.trans_le (nextUpper sign h u late)
      inward_positive := fun sign j z hz h => inward hz h
      inward_buffer := fun sign j z hz h => by
        simp only [baseDet, baseWeight, basePower]
        exact buffer hz h
      entering_overlap := fun sign j h z hz => by
        let prev : Fin m := ⟨j.val - 1, by omega⟩
        have next : prev.val + 1 < m := by dsimp [prev]; omega
        have eq : (⟨prev.val + 1, next⟩ : Fin m) = j := by apply Fin.ext; dsimp [prev]; omega
        have hLower : (room sign prev).good z.re - (room sign prev).collarWidth z.re < signedHeight sign z := by
          have l := (abs_lt.mp hz.2).1
          linarith only [l]
        simpa only [eq] using nextInside next hz.1 hLower
      fringe_overlap := fun sign j h z hz => nextInside h hz.1 hz.2.1
      root_ray := fun j rootIndex sign u hu => by
        have old := base.root_ray j rootIndex sign u (oldLate hu)
        have lower := old.2.1
        change (base.room sign j).lower u < signedHeight sign (u : ℂ) at lower
        have upper : 0 < (room sign j).upper u := by
          obtain ⟨_, middle, high⟩ := (room sign j).ordered u hu
          obtain ⟨good, _⟩ := (room sign j).collar_small u hu
          have cw := (room sign j).collar_positive u hu
          have sw := (room sign j).side_positive u hu
          linarith only [middle, high, good, cw, sw]
        refine ⟨hu, ?_, ?_⟩
        · rwa [roomLower]
        · simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using upper
      first_lower := fun j h sign u hu => by
        rw [roomLower, roomGood]
        exact base.first_lower j h sign u hu }
  refine ⟨G, baseStart, rfl, rfl, rfl, rfl, rfl, rfl, basePower.trans power, baseWeight, baseDet, ?_, ?_⟩
  · intro sign j u late h
    change (room sign j).lower u = _
    rw [roomLower, baseRoot _ _ _ late h]
  · intro sign j u cutPast
    have l := cutLate.trans cutPast
    have s := shape sign j u cutPast
    have facts := sideFacts sign j u l
    change (room sign j).collarWidth u = _ ∧ T.side sign j u ≤ (room sign j).side u ∧
      T.lroot sign j 1 u ≤ (room sign j).side u ∧
      ((D sign j).barrier j T.w T.K (atHeight sign u ((room sign j).side u))).re + shift u = 0 ∧
      (room sign j).sideWidth u = _ ∧ (room sign j).upper u = _
    rw [roomCollar, baseCollar, s.1]
    exact ⟨rfl, facts.2.2.1, facts.1.le, facts.2.2.2, s.2.1, s.2.2.1⟩

/-- At the broad room's constant, its quantitative path estimates pass to the
corrected sixth-power room. -/
theorem initialShiftedSixthPowerGeometry_exists
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) (same : ∀ sign j i, D sign j = D sign i)
    (base : AngularGeometry P) {cut : ℝ} (cutLate : T.S0 < cut)
    (baseStart : base.commonStart = cut) (baseDet : ∀ sign j, base.determination sign j = D sign j)
    (baseWeight : base.sideWeight = T.w) (basePower : base.sidePower = T.K) (power : T.K = 4)
    (constant : 4 ≤ base.constant)
    (baseRoot : ∀ sign j u, cut < u → j.val = 0 →
      (base.room sign j).lower u = -(1 / P.rate j u))
    (baseGood : ∀ sign j u, cut < u → (base.room sign j).good u = T.good sign j u)
    (baseCollar : ∀ sign j, (base.room sign j).collarWidth = T.cw j)
    (baseUpper : ∀ sign j u, cut < u → (base.room sign j).upper u = T.upr sign j u)
    (ratioError : ∀ u, cut < u → ∀ i l, i < l →
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) ≤ base.error.value u)
    (shift : ℝ → ℝ) (continuousShift : Continuous shift)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (shiftError : ∀ u, cut < u → shift u ≤ base.error.value u) :
    ∃ G : AngularGeometry P, G.commonStart = cut ∧ G.constant = base.constant ∧ G.error = base.error ∧
      G.epsilon = base.epsilon ∧ G.bufferPower = 6 ∧ G.sidePower = 4 ∧ G.sideWeight = T.w ∧
      (∀ sign j, G.determination sign j = D sign j) ∧
      (∀ sign j u, cut < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      ∀ sign j u, cut < u →
        (G.room sign j).collarWidth u = T.cw j u ∧
        T.side sign j u ≤ (G.room sign j).side u ∧
        T.lroot sign j 1 u ≤ (G.room sign j).side u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u ((G.room sign j).side u))).re + shift u = 0 ∧
        (G.room sign j).sideWidth u = 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ 6) ∧
        (G.room sign j).upper u = (G.room sign j).side u + 2 * (G.room sign j).sideWidth u := by
  have late (i : Fin m) {u : ℝ} (h : base.commonStart < u) : (base.room true i).start < u :=
    (base.common_start true i).trans_lt h
  have controls : InitialShiftedGeometryControls base base.constant base.polylogPower :=
    { real_rate_bounds := fun i u hu => base.real_rate_bounds true i i u (late i hu)
      real_gap_bounds := fun i l u hu il => base.real_gap_bounds true i i l u (late i hu) il
      relative_gap_speed := fun i h u hu => base.relative_gap_speed true i i h u (late i hu)
      reference_jet_bounds := fun i r u hr ho hu => base.reference_jet_bounds true i i r u hr ho (late i hu)
      gap_jet_bounds := fun i l r u il hr ho hu => base.gap_jet_bounds true i i l r u il hr ho (late i hu)
      free_path_jets := fun sign j l r z jl hr hz _ => base.free_path_jets sign j l r z jl hr hz
      exceptional_speed_bound := fun sign j h z hz _ => base.exceptional_speed_bound sign j h z hz
      exceptional_large_speed := base.exceptional_large_speed }
  obtain ⟨G, startEq, constantEq, _, _, rest⟩ :=
    initialShiftedSixthPowerGeometry_exists_at_constant T compatible same base cutLate baseStart baseDet
      baseWeight basePower power constant controls baseRoot baseGood baseCollar baseUpper ratioError
      shift continuousShift shiftBounds shiftError
  exact ⟨G, startEq, constantEq, rest⟩

#print axioms initialShiftedSixthPowerGeometry_exists_at_constant
#print axioms initialShiftedSixthPowerGeometry_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
