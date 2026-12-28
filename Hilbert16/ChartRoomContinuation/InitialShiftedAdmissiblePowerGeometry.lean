import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialAdmissibleRetainedBuffer
import Hilbert16.ChartRoomContinuation.InitialCollarCost
import Hilbert16.ChartRoomContinuation.InitialFringeRatio
import Hilbert16.ChartRoomContinuation.InitialShiftedAdmissibleInwardBuffer
import Hilbert16.ChartRoomContinuation.InitialShiftedAdmissiblePowerRoom
import Hilbert16.ChartRoomContinuation.InitialShiftedInwardBarrier
import Hilbert16.ChartRoomContinuation.InitialShiftedSideContour
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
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
/-! # Polynomial chart geometry with a corrected side -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Assemble the corrected polynomial room at prescribed quantitative
controls, keeping the broad room's determination, good contour and lower edge.
Source `02-flags.tex:581–630,659–697` and `04-calculus.tex:795–812`. -/
theorem initialShiftedAdmissiblePowerGeometry_exists_from_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P D N width start} (T : Setup H)
    (compatible : BandCompatible H T.S0) (same : ∀ sign j i, D sign j = D sign i)
    (base : AngularGeometry P) {cut : ℝ} (cutLe : T.S0 ≤ cut)
    (cutRegular : ∀ j, 0 < P.rate j cut ∧ -1 < P.referenceLog j cut)
    (baseStart : base.commonStart = cut) (baseDet : ∀ sign j, base.determination sign j = D sign j)
    (baseWeight : base.sideWeight = T.w) (basePower : base.sidePower = T.K)
    {c : ℝ} {p n : ℕ} (bufferOrder : T.K + 2 ≤ (n : ℝ)) (constant : 4 ≤ c) (controls : InitialShiftedGeometryControls base c p)
    (baseRoot : ∀ sign j u, cut < u → j.val = 0 →
      (base.room sign j).lower u = -(1 / P.rate j u))
    (baseGood : ∀ sign j u, cut < u → (base.room sign j).good u = T.good sign j u)
    (baseCollar : ∀ sign j, (base.room sign j).collarWidth = T.cw j)
    (baseUpper : ∀ sign j u, cut < u → (base.room sign j).upper u = T.upr sign j u)
    (error : VanishingModulus)
    (angularError : ∀ u, cut < u → H.error.value u ≤ error.value u)
    (ratioError : ∀ u, cut < u → ∀ i l, i < l →
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) ≤ error.value u)
    (shift : ℝ → ℝ)
    (shiftBounds : ∀ u, T.S0 < u → 0 ≤ shift u ∧ shift u ≤ 1 / 100)
    (shiftError : ∀ u, cut < u → shift u ≤ error.value u)
    (side : Bool → Fin m → ℝ → ℝ)
    (continuousSide : ∀ sign j, ContinuousOn (side sign j) (Ici cut))
    (exceptional : ∀ sign (j : Fin m) (h : 0 < j.val) z, cut < z.re →
      0 ≤ signedHeight sign z →
      signedHeight sign z < side sign j z.re + 2 * (2 / (c * P.rate j z.re * (1 + P.referenceLog j z.re) ^ n)) →
      |signedHeight sign z| ≤ 2 / P.rate j z.re →
      |th (D sign j) sign j z.re (signedHeight sign z)| ≤ Real.pi / 2 →
      P.scale j z.re / (1 + P.referenceLog j z.re) ^ n ≤ ((D sign j).scale j z).re →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        c * P.enteringExceptional j + error.value z.re * ((D sign j).scale j z).re)
    (sideFacts : ∀ sign j u, T.S0 < u →
      T.lroot sign j 1 u < side sign j u ∧ side sign j u < T.lroot sign j 2 u ∧
        T.side sign j u ≤ side sign j u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u (side sign j u))).re + shift u = 0) :
    ∃ G : AngularGeometry P, G.commonStart = cut ∧ G.constant = c ∧ G.polylogPower = p ∧
      G.jetOrder = base.jetOrder ∧ G.error = error ∧
      G.epsilon = base.epsilon ∧ G.bufferPower = n ∧ G.sidePower = T.K ∧ G.sideWeight = T.w ∧
      (∀ sign j, G.determination sign j = D sign j) ∧
      (∀ sign j u, cut < u → j.val = 0 → (G.room sign j).lower u = -(1 / P.rate j u)) ∧
      (∀ sign j u, cut < u →
        (G.room sign j).collarWidth u = T.cw j u ∧
        T.side sign j u ≤ (G.room sign j).side u ∧
        T.lroot sign j 1 u ≤ (G.room sign j).side u ∧
        ((D sign j).barrier j T.w T.K (atHeight sign u ((G.room sign j).side u))).re + shift u = 0 ∧
        (G.room sign j).sideWidth u = 2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ n) ∧
        (G.room sign j).upper u = (G.room sign j).side u + 2 * (G.room sign j).sideWidth u) ∧
      ∀ sign j z, z ∈ (G.room sign j).domain → |z.im| ≤ 2 / P.rate j z.re := by
  classical
  have cPositive : 0 < c := by linarith
  have broadStart (sign : Bool) (j : Fin m) : (base.room sign j).start = cut :=
    (base.common_start sign j).trans baseStart
  have epsilon (j : Fin m) : base.epsilon j = T.ε j := by
    have late : cut < cut + 1 := by linarith
    have broadLate := (broadStart true j).trans_lt late
    have old := base.good_equation true j (cut + 1) broadLate
    rw [baseGood true j _ late, baseDet] at old
    have stage := cutLe.trans_lt late
    exact (div_left_inj' ((T.reg stage).rate_pos' j).ne').mp
      (old.symm.trans (T.good_eq true j stage).1)
  have bracket (sign : Bool) (j : Fin m) (u : ℝ) (hu : T.S0 < u) :
      side sign j u ∈ Icc (T.lroot sign j 1 u) (T.lroot sign j 2 u) :=
    ⟨(sideFacts sign j u hu).1.le, (sideFacts sign j u hu).2.1.le⟩
  choose room roomStart roomLower roomGood roomCollar included shape using fun sign j =>
    initialShiftedAdmissiblePowerRoom_exists_from_cut T sign j (base.room sign j) bufferOrder cutLe
      (cutRegular j) (c := c) constant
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
      have positive := div_pos one_pos ((T.reg (cutLe.trans_lt late)).rate_pos' j)
      linarith only [below, good, collar, positive]
  have inRoomOrWedge {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      T.InRoom sign j z.re (signedHeight sign z) ∨ |signedHeight sign z| ≤ 1 / P.rate j z.re := by
    by_cases h : -(T.good sign j z.re / 4) ≤ signedHeight sign z
    · exact .inl ⟨h, top hz⟩
    · right
      have negative : signedHeight sign z < 0 := by
        linarith only [lt_of_not_ge h, T.good_pos sign j (cutLe.trans_lt (pastCut hz))]
      rw [abs_of_neg negative]
      linarith only [lowerBound hz]
  have heightPhase {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      |signedHeight sign z| ≤ 2 / P.rate j z.re ∧
        |th (D sign j) sign j z.re (signedHeight sign z)| ≤ Real.pi / 2 := by
    let u := z.re
    let t := signedHeight sign z
    have late := cutLe.trans_lt (pastCut hz)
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
    exact (sideFacts sign j u (cutLe.trans_lt late)).2.2.2
  have inward {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain)
      (below : signedHeight sign z < (room sign j).side z.re) : 0 < (corrected sign j z).re := by
    have cutPast := pastCut hz
    have late := cutLe.trans_lt cutPast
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
    have late := cutLe.trans_lt cutPast
    have nonnegative : 0 ≤ (corrected sign j z).re := by
      rcases below.lt_or_eq with strict | eq
      · exact (inward hz strict).le
      · have zero := root sign j z.re cutPast
        rw [← eq, atHeight_signedHeight] at zero
        exact zero.ge
    have angular := heightPhase hz
    have rhs : 0 ≤ ((D sign j).barrier j T.w T.K (atHeight sign z.re (signedHeight sign z))).re + shift z.re := by
      rwa [atHeight_signedHeight]
    have h := initialSetup_shifted_inward_admissible_buffer T sign j late angular.1 angular.2
      constant (shiftBounds _ late).2 rhs
    rwa [atHeight_signedHeight] at h
  have retained {sign : Bool} {j i : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) (ji : j ≤ i) :
      P.scale i z.re / (1 + P.referenceLog i z.re) ^ n ≤ ((D sign j).scale i z).re := by
    have h := initialSetup_retained_admissible_power T compatible sign (same sign) bufferOrder ji
      (cutLe.trans_lt (pastCut hz)) (lowerBound hz) (top hz)
    rwa [atHeight_signedHeight] at h
  have nextUpper (sign : Bool) {j : Fin m} (next : j.val + 1 < m) (u : ℝ) (late : cut < u) :
      (room sign j).upper u ≤ (room sign ⟨j.val + 1, next⟩).good u -
        (room sign ⟨j.val + 1, next⟩).collarWidth u := by
    calc
      _ ≤ (base.room sign j).upper u := (shape sign j u late).2.2.2.le
      _ = T.upr sign j u := baseUpper sign j u late
      _ ≤ T.good sign ⟨j.val + 1, next⟩ u - T.cw ⟨j.val + 1, next⟩ u :=
        T.upr_le_next compatible sign j next (cutLe.trans_lt late)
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
  have angularDomain {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (room sign j).domain) :
      z ∈ angularRange P j width start := by
    have late := cutLe.trans_lt (pastCut hz)
    have h := in_range (T.reg late) T.hw (heightPhase hz).1
    have im : |signedHeight sign z| = |z.im| := by
      simp only [signedHeight, abs_mul, abs_lateralSign, one_mul]
    rw [im] at h
    exact ⟨T.start_lt late, h⟩
  let G : AngularGeometry P :=
    { base with
      room := room
      common_start := fun sign j => (roomStart sign j).trans baseStart.symm
      constant := c
      constant_positive := cPositive
      polylogPower := p
      error := error
      bufferPower := n
      domain_inside := fun sign j _ hz => base.domain_inside sign j (included sign j hz)
      path_domain := fun sign j _ hz => base.path_domain sign j (included sign j hz)
      reference_positive := fun sign j i u hu => base.reference_positive sign j i u (oldLate hu)
      real_rate_bounds := fun _ _ i u hu => controls.real_rate_bounds i u (commonLate hu)
      real_rate_order := fun sign j i l u hu il => base.real_rate_order sign j i l u (oldLate hu) il
      real_gap_bounds := fun _ _ i l u hu il => controls.real_gap_bounds i l u (commonLate hu) il
      relative_gap_speed := fun _ _ i h u hu => controls.relative_gap_speed i h u (commonLate hu)
      reference_jet_bounds := fun _ _ i r u hr hN hu => controls.reference_jet_bounds i r u hr hN (commonLate hu)
      gap_jet_bounds := fun _ _ i l r u il hr hN hu => controls.gap_jet_bounds i l r u il hr hN (commonLate hu)
      second_rate_small := fun sign j i u hu => by
        have past : cut < u := (roomStart sign j).symm.trans_lt hu
        exact (H.second_small i u (T.start_lt (cutLe.trans_lt past))).trans
          (mul_le_mul_of_nonneg_right (angularError _ past) (sq_nonneg _))
      angular_width := fun _ j z hz =>
        (heightBound hz).trans (div_le_div_of_nonneg_right (by linarith)
          ((T.reg (cutLe.trans_lt (pastCut hz))).rate_pos' j).le)
      angular_real := fun sign j i z ji hz => by
        rw [baseDet]
        exact (H.angular_real sign j i z ji (angularDomain hz)).trans (angularError _ (pastCut hz))
      angular_imaginary := fun sign j i z ji hz => by
        rw [baseDet]
        have rate := (T.reg (cutLe.trans_lt (pastCut hz))).rate_pos' i
        exact (H.angular_imaginary sign j i z ji (angularDomain hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (angularError _ (pastCut hz))
            (abs_nonneg _)) rate.le)
      angular_gap := fun sign j i l z ji il hz => by
        rw [baseDet]
        have rate := (T.reg (cutLe.trans_lt (pastCut hz))).rate_lt il
        exact (H.angular_gap sign j i l z ji il (angularDomain hz)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (angularError _ (pastCut hz))
            (abs_nonneg _)) (sub_nonneg.mpr rate.le))
      angular_speed := fun sign j i z ji hz => by
        rw [baseDet]
        have rate := (T.reg (cutLe.trans_lt (pastCut hz))).rate_pos' i
        exact (H.angular_speed sign j i z ji (angularDomain hz)).trans
          (mul_le_mul_of_nonneg_right (angularError _ (pastCut hz)) rate.le)
      vertical_real_speed := fun sign j i z ji hz => by
        rw [baseDet]
        have rate := (T.reg (cutLe.trans_lt (pastCut hz))).rate_pos' i
        exact (H.vertical_real_speed sign j i z ji (angularDomain hz)).trans
          (mul_le_mul_of_nonneg_right (angularError _ (pastCut hz)) rate.le)
      horizontal_phase := fun sign j => by
        obtain ⟨a, U, h⟩ := base.horizontal_phase sign j
        exact ⟨a, U, fun z hz hu => h z (included sign j hz) hu⟩
      free_path_jets := fun sign j l r z jl hr hz =>
        controls.free_path_jets sign j l r z jl hr (included sign j hz) (heightBound hz)
      collar_width_lower := fun sign j u hu => by
        have late : cut < u := by rwa [roomStart] at hu
        have rate := (T.reg (cutLe.trans_lt late)).rate_pos' j
        rw [roomCollar, baseCollar, epsilon, Setup.cw]
        exact div_le_div_of_nonneg_left (T.ε_pos j).le (by positivity)
          (mul_le_mul_of_nonneg_right constant (sq_nonneg _))
      collar_width_upper := fun sign j u hu => by
        have late : cut < u := by rwa [roomStart] at hu
        have rate := (T.reg (cutLe.trans_lt late)).rate_pos' j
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
        have rate := (T.reg (cutLe.trans_lt late)).rate_pos' j
        have f : 0 < 1 + P.referenceLog j u := by linarith [(T.reg (cutLe.trans_lt late)).f_ge j]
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
          abs_of_nonneg (shiftBounds _ (cutLe.trans_lt late)).1]
        exact shiftError _ late
      good_cost := fun sign j z hz => by
        have late := pastCut hz.1
        have close := hz.2
        change |signedHeight sign z - (room sign j).good z.re| < (room sign j).collarWidth z.re at close
        rw [roomGood, roomCollar, baseGood _ _ _ late, baseCollar] at close
        have h := initialSetup_good_cost T sign j (cutLe.trans_lt late) constant close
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
        have h := T.fringe_ratio_before_upper sign ji il (cutLe.trans_lt late) lower (top hz.1)
        rw [atHeight_signedHeight] at h
        have positive : 0 ≤ ((D sign j).scale i z).re := by
          have ref : 0 < 1 + P.referenceLog i z.re := by linarith [(T.reg (cutLe.trans_lt late)).f_ge i]
          exact (div_nonneg (Real.exp_pos _).le (pow_nonneg ref.le n)).trans (retained hz.1 ji.le)
        rw [baseDet]
        exact h.trans (mul_le_mul_of_nonneg_right (ratioError _ late i l il) positive)
      later_join_cost := fun sign j i z ji hz => by
        have past := pastCut hz.1
        have close := hz.2
        change |signedHeight sign z - (room sign j).good z.re| < (room sign j).collarWidth z.re at close
        rw [roomGood, roomCollar, baseGood _ _ _ past, baseCollar] at close
        have h := T.join_cost sign ji (cutLe.trans_lt past) close
        have joinNonnegative : 0 ≤ P.joinCost j z.re :=
          div_nonneg (Real.exp_pos _).le ((T.reg (cutLe.trans_lt past)).rate_pos' j).le
        rw [atHeight_signedHeight] at h
        rw [baseDet]
        exact h.trans (mul_le_mul_of_nonneg_right (ratioError _ past j i ji) joinNonnegative)
      exceptional_speed_bound := fun sign j h z hz => by
        have past := pastCut hz
        have upper := hz.2.2
        change signedHeight sign z < (room sign j).upper z.re at upper
        obtain ⟨_, widthEq, upperEq, _⟩ := shape sign j z.re past
        rw [upperEq, widthEq] at upper
        have lower := hz.2.1
        change (room sign j).lower z.re < signedHeight sign z at lower
        rw [prevLower sign j h z.re past] at lower
        have prevLate : (room sign ⟨j.val - 1, by omega⟩).start < z.re := by rwa [roomStart]
        obtain ⟨prevGood, prevCollar⟩ := (room sign ⟨j.val - 1, by omega⟩).collar_small z.re prevLate
        have positive : 0 ≤ signedHeight sign z := by linarith only [lower, prevGood, prevCollar]
        rw [baseDet]
        exact exceptional sign j h z past positive upper (heightPhase hz).1 (heightPhase hz).2
          (retained hz le_rfl)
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
  refine ⟨G, baseStart, rfl, rfl, rfl, rfl, rfl, rfl, basePower, baseWeight, baseDet, ?_, ?_, ?_⟩
  · intro sign j u late h
    change (room sign j).lower u = _
    rw [roomLower, baseRoot _ _ _ late h]
  · intro sign j u cutPast
    have l := cutLe.trans_lt cutPast
    have s := shape sign j u cutPast
    have facts := sideFacts sign j u l
    change (room sign j).collarWidth u = _ ∧ T.side sign j u ≤ (room sign j).side u ∧
      T.lroot sign j 1 u ≤ (room sign j).side u ∧
      ((D sign j).barrier j T.w T.K (atHeight sign u ((room sign j).side u))).re + shift u = 0 ∧
      (room sign j).sideWidth u = _ ∧ (room sign j).upper u = _
    rw [roomCollar, baseCollar, s.1]
    exact ⟨rfl, facts.2.2.1, facts.1.le, facts.2.2.2, s.2.1, s.2.2.1⟩
  · exact fun _ _ _ hz => heightBound hz

#print axioms initialShiftedAdmissiblePowerGeometry_exists_from_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
