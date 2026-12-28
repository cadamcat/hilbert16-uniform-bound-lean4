import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.GluedGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodSmooth
import Hilbert16.PackageProofs.RetainedContours.Construction.Nesting
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # The angular geometry of a determination with estimates near each column

A determination may be known near the rooms of its bands alone. When each column has regular path estimates for a
determination on the whole angular range which agrees with the given one near the rooms of the neighbouring columns,
the contours of the columns are continuous, and the given determination has an angular geometry with these contours.
Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology ContDiff

variable {m k : ℕ} {F : FlagSignature m k}

/-- Determinations with regular path estimates and common constants, one for each real column.
Source: `02-flags.tex:352–407,581–697`. -/
structure ColumnEstimates (c : ContourSettings m) (P : FreePath F) (N : ℕ) (start : ℝ) where
  determination : ℝ → Bool → Fin m → BandDetermination P
  estimates : ∀ u, PathEstimates P (determination u) N 4 start
  constant_le : ∀ u, (estimates u).constant ≤ c.constant
  polylog_le : ∀ u, (estimates u).polylogPower ≤ c.polylog
  regime : ∀ u v, start < v → Regime (estimates u) c.constant c.polylog c.weight c.least v
  compatible : ∀ u, BandCompatible (estimates u) start
  error : VanishingModulus
  control : ∀ u, ErrorControl (c.setup (estimates u) (constant_le u) (polylog_le u) (regime u)) error

namespace ColumnEstimates

variable {c : ContourSettings m} {P : FreePath F} {N : ℕ} {start : ℝ} (X : ColumnEstimates c P N start)

/-- The contour setup of one column. -/
def setup (u : ℝ) : Setup (X.estimates u) :=
  c.setup (X.estimates u) (X.constant_le u) (X.polylog_le u) (X.regime u)

/-- The lower edge of the working room of a column. The first band is cut at a given depth below the real ray. -/
def roomLow (floor : Bool → ℝ → ℝ) (sign : Bool) (j : Fin m) (u : ℝ) : ℝ :=
  if j.val = 0 then max ((X.setup u).lowerF sign j u) (-floor sign u) else (X.setup u).lowerF sign j u

/-- The heights of the working room of a column. -/
def room (floor : Bool → ℝ → ℝ) (sign : Bool) (j : Fin m) (u : ℝ) : Set ℝ :=
  Ioo (X.roomLow floor sign j u) ((X.setup u).side sign j u + 2 * (X.setup u).sw j u)

/-- The determinations of the columns agree with a given one near the rooms of the neighbouring columns. -/
def Near (floor : Bool → ℝ → ℝ) (S : Bool → Fin m → BandDetermination P) : Prop :=
  ∀ u₀, start < u₀ → ∀ᶠ u in 𝓝 u₀, ∀ sign j, ∀ t ∈ X.room floor sign j u, atHeight sign u t ∈ (S sign j).domain ∧
    ∀ i, j ≤ i → (X.determination u₀ sign j).logarithm i =ᶠ[𝓝 (atHeight sign u t)] (S sign j).logarithm i

theorem lowerF_le_roomLow (floor : Bool → ℝ → ℝ) (sign : Bool) (j : Fin m) (u : ℝ) :
    (X.setup u).lowerF sign j u ≤ X.roomLow floor sign j u := by
  unfold roomLow
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

theorem roomLow_eq {floor : Bool → ℝ → ℝ} {sign : Bool} {j : Fin m} (h : 0 < j.val) (u : ℝ) :
    X.roomLow floor sign j u = (X.setup u).lowerF sign j u := by
  unfold roomLow
  rw [if_neg (by omega)]

theorem roomLow_lt {floor : Bool → ℝ → ℝ} (floorPos : ∀ sign u, 0 < floor sign u) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : start < u) : X.roomLow floor sign j u < (X.setup u).good sign j u - (X.setup u).cw j u := by
  have lower := (X.setup u).lowerF_lt (X.compatible u) sign j hu
  unfold roomLow
  split_ifs
  · have small := (X.setup u).cw_small sign j hu
    have positive := (X.setup u).good_pos sign j hu
    have f := floorPos sign u
    exact max_lt lower (by linarith)
  · exact lower

theorem roomLow_neg {floor : Bool → ℝ → ℝ} (floorPos : ∀ sign u, 0 < floor sign u) {sign : Bool} {j : Fin m}
    (h : j.val = 0) {u : ℝ} (hu : start < u) : X.roomLow floor sign j u < 0 := by
  have positive := (X.setup u).good_pos sign j hu
  have f := floorPos sign u
  unfold roomLow Setup.lowerF
  simp only [h, if_true, dite_true]
  exact max_lt (by linarith) (by linarith)

/-- The first lower edge of a column lies below the smaller of a quarter of the inverse rate and the floor. -/
theorem roomLow_first_le {floor : Bool → ℝ → ℝ} {sign : Bool} {j : Fin m} (h : j.val = 0) {u : ℝ} (hu : start < u) :
    X.roomLow floor sign j u ≤ -min (1 / P.rate j u / 4) (floor sign u) := by
  have good := ((X.setup u).good_bounds sign j hu).1
  unfold roomLow Setup.lowerF
  simp only [h, if_true, dite_true]
  exact max_le (by linarith [min_le_left (1 / P.rate j u / 4) (floor sign u)])
    (by linarith [min_le_right (1 / P.rate j u / 4) (floor sign u)])

variable {X}

/-- The contours of a column are those of the setups of the neighbouring columns. -/
theorem Near.contours {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P} (near : X.Near floor S)
    (floorPos : ∀ sign u, 0 < floor sign u) {u₀ : ℝ} (h₀ : start < u₀) :
    ∀ᶠ u in 𝓝 u₀, ∀ sign j, (X.setup u₀).good sign j u = (X.setup u).good sign j u ∧
      (X.setup u₀).side sign j u = (X.setup u).side sign j u := by
  filter_upwards [near u₀ h₀, Ioi_mem_nhds h₀] with u agree late sign j
  have under : X.roomLow floor sign j u < (X.setup u).good sign j u := by
    have h := X.roomLow_lt floorPos sign j late
    have c := (X.setup u).cw_pos j late
    linarith
  refine contours_congr (X.setup u) (X.setup u₀) rfl rfl rfl sign j late late under fun t low high i hi => ?_
  exact ((agree sign j t ⟨low, high⟩).2 i hi).eq_of_nhds.trans
    (((near u late).self_of_nhds sign j t ⟨low, high⟩).2 i hi).eq_of_nhds.symm

theorem Near.good_continuousOn {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P} (near : X.Near floor S)
    (floorPos : ∀ sign u, 0 < floor sign u) (sign : Bool) (j : Fin m) :
    ContinuousOn (fun u => (X.setup u).good sign j u) (Ioi start) := fun u₀ h₀ =>
  ((((X.setup u₀).good_cont sign j).continuousAt (Ioi_mem_nhds h₀)).congr
    ((near.contours floorPos h₀).mono fun _ h => (h sign j).1)).continuousWithinAt

theorem Near.side_continuousOn {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P} (near : X.Near floor S)
    (floorPos : ∀ sign u, 0 < floor sign u) (sign : Bool) (j : Fin m) :
    ContinuousOn (fun u => (X.setup u).side sign j u) (Ioi start) := fun u₀ h₀ =>
  ((((X.setup u₀).side_cont sign j).continuousAt (Ioi_mem_nhds h₀)).congr
    ((near.contours floorPos h₀).mono fun _ h => (h sign j).2)).continuousWithinAt

theorem Near.lowerF_continuousOn {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P}
    (near : X.Near floor S) (floorPos : ∀ sign u, 0 < floor sign u) (sign : Bool) (j : Fin m) :
    ContinuousOn (fun u => (X.setup u).lowerF sign j u) (Ioi start) := fun u₀ h₀ =>
  ((((X.setup u₀).lowerF_cont sign j).continuousAt (Ioi_mem_nhds h₀)).congr
    ((near.contours floorPos h₀).mono fun u h => by
      simp only [Setup.lowerF, (h sign _).1]
      rfl)).continuousWithinAt

theorem Near.lower_continuousOn {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P}
    (near : X.Near floor S) (floorPos : ∀ sign u, 0 < floor sign u) (floorCont : ∀ sign, Continuous (floor sign))
    (sign : Bool) (j : Fin m) : ContinuousOn (fun u => X.roomLow floor sign j u) (Ioi start) := by
  have lower := near.lowerF_continuousOn floorPos sign j
  unfold ColumnEstimates.roomLow
  by_cases h : j.val = 0
  · simp only [h, if_true]
    exact lower.sup (floorCont sign).neg.continuousOn
  · simp only [h, if_false]
    exact lower

variable (X)

theorem width_continuousOn (j : Fin m) (v : ℝ) : ContinuousOn ((X.setup v).sw j) (Ioi start) := by
  unfold Setup.sw
  refine continuousOn_const.div ((continuousOn_const.mul (rate_continuous P j).continuousOn).mul
    ((continuousOn_const.add (refLog_continuous P j).continuousOn).pow 8)) fun u hu => ?_
  have rate := ((X.setup v).reg hu).rate_pos' j
  have log := ((X.setup v).reg hu).f_ge j
  have constant := (X.setup v).Cg_ge.1
  positivity

variable {X}

/-- A determination which agrees near the rooms of the columns with determinations with regular path estimates has an
angular geometry with the contours of the columns.
Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/
theorem Near.exists_geometry {floor : Bool → ℝ → ℝ} {S : Bool → Fin m → BandDetermination P} (near : X.Near floor S)
    (floorPos : ∀ sign u, 0 < floor sign u) (floorCont : ∀ sign, Continuous (floor sign)) {s : ℝ} (late : start < s)
    (pathStart : P.start ≤ start)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    (horizontal : ∀ sign j, ∃ b U : ℝ, ∀ z : ℂ, s < z.re → signedHeight sign z ∈ X.room floor sign j z.re → U < z.re →
      |fderiv ℝ (fun w => ((S sign j).logarithm j w).im) z 1| ≤ Real.exp (b * P.referenceLog j z.re)) :
    ∃ G : AngularGeometry P, G.commonStart = s ∧ G.determination = S ∧ G.sideWeight = c.weight ∧
      G.sidePower = c.power ∧ G.epsilon = c.join ∧ G.constant = c.constant + 104 ∧ G.bufferPower = 8 ∧
      G.error = X.error ∧ G.jetOrder = N ∧ G.polylogPower = c.polylog ∧
      ∀ sign j u, s < u → (G.room sign j).lower u = X.roomLow floor sign j u ∧
        (G.room sign j).good u = (X.setup u).good sign j u ∧ (G.room sign j).side u = (X.setup u).side sign j u ∧
        (G.room sign j).upper u = (X.setup u).side sign j u + 2 * (X.setup u).sw j u ∧
        (G.room sign j).collarWidth u = (X.setup u).cw j u ∧ (G.room sign j).sideWidth u = (X.setup u).sw j u := by
  let B (sign : Bool) (j : Fin m) : BandRoom sign := {
    start := s
    lower := frz (fun u => X.roomLow floor sign j u) s
    good := frz (fun u => (X.setup u).good sign j u) s
    side := frz (fun u => (X.setup u).side sign j u) s
    upper := frz (fun u => (X.setup u).side sign j u + 2 * (X.setup s).sw j u) s
    collarWidth := (X.setup s).cw j
    sideWidth := (X.setup s).sw j
    continuous_lower := frz_continuous (near.lower_continuousOn floorPos floorCont sign j) late
    continuous_good := frz_continuous (near.good_continuousOn floorPos sign j) late
    continuous_side := frz_continuous (near.side_continuousOn floorPos sign j) late
    continuous_upper := frz_continuous ((near.side_continuousOn floorPos sign j).add
      (continuousOn_const.mul (X.width_continuousOn j s))) late
    smooth_good := fun u₀ h₀ => by
      have started : start < u₀ := late.trans h₀
      have smooth := ((X.setup u₀).good_contDiffOn sign j).contDiffAt (Ioi_mem_nhds started)
      refine (smooth.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [near.contours floorPos started, Ioi_mem_nhds h₀] with u h past
      rw [frz_of_le (le_of_lt past), (h sign j).1]
    collar_positive := fun u hu => (X.setup s).cw_pos j (late.trans hu)
    side_positive := fun u hu => (X.setup s).sw_pos j (late.trans hu)
    collar_small := fun u hu => by
      have started : start < u := late.trans hu
      rw [frz_of_le hu.le]
      have positive := (X.setup u).good_pos sign j started
      have small : (X.setup s).cw j u ≤ (X.setup u).good sign j u / 100 := (X.setup u).cw_small sign j started
      exact ⟨positive, by linarith⟩
    ordered := fun u hu => by
      have started : start < u := late.trans hu
      simp only [frz_of_le hu.le]
      refine ⟨X.roomLow_lt floorPos sign j started, ?_, ?_⟩
      · have h₁ : (X.setup u).good sign j u + (X.setup s).cw j u + (X.setup s).sw j u < _ :=
          (X.setup u).v1_sub_good sign j started
        have h₂ := ((X.setup u).side_spec sign j started).1
        linarith
      · have h := (X.setup s).sw_pos j started
        linarith }
  have value (sign : Bool) (j : Fin m) (u : ℝ) (hu : s < u) : (B sign j).lower u = X.roomLow floor sign j u ∧
      (B sign j).good u = (X.setup u).good sign j u ∧ (B sign j).side u = (X.setup u).side sign j u ∧
      (B sign j).upper u = (X.setup u).side sign j u + 2 * (X.setup u).sw j u := by
    exact ⟨frz_of_le (g := fun u => X.roomLow floor sign j u) hu.le,
      frz_of_le (g := fun u => (X.setup u).good sign j u) hu.le,
      frz_of_le (g := fun u => (X.setup u).side sign j u) hu.le,
      frz_of_le (g := fun u => (X.setup u).side sign j u + 2 * (X.setup s).sw j u) hu.le⟩
  have heights {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) :
      s < z.re ∧ signedHeight sign z ∈ X.room floor sign j z.re := by
    obtain ⟨past, low, high⟩ := hz
    obtain ⟨lo, _, _, hi⟩ := value sign j z.re past
    rw [lo] at low
    rw [hi] at high
    exact ⟨past, low, high⟩
  have reach (u : ℝ) (hu : s < u) : start < (start + u) / 2 ∧ (start + u) / 2 < u := by
    constructor <;> linarith
  let G (u : ℝ) (hu : s < u) : AngularGeometry P :=
    (X.setup u).geometry (X.compatible u) (reach u hu).1 (pathStart.trans (reach u hu).1.le) dominance X.error (X.control u)
  obtain ⟨G₁, room, commonStart, determination, weight, power, join, constant, buffer, error, jet, polylog⟩ :=
    AngularGeometry.exists_glued (G (s + 1) (lt_add_one s)) S G (fun u hu => (reach u hu).2) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (pathStart.trans late.le) B (fun _ _ => rfl)
      (fun sign j u hu => by
        obtain ⟨lo, good, side, hi⟩ := value sign j u hu
        obtain ⟨lo', good', side', hi'⟩ := (X.setup u).room_eq (X.compatible u) (reach u hu).1 (σ := sign) (j := j)
          (reach u hu).2.le
        refine ⟨lo'.trans_le ((X.lowerF_le_roomLow floor sign j u).trans_eq lo.symm), good.trans good'.symm,
          side.trans side'.symm, ?_, rfl, rfl⟩
        rw [hi]
        refine le_trans ?_ hi'.ge
        have h₁ := setup_upper_room (X.setup u) sign j (late.trans hu)
        have h₂ := ((X.setup u).side_spec sign j (late.trans hu)).2.1
        linarith)
      (fun sign j u hu => by
        obtain ⟨lo, -, -, -⟩ := value sign j u hu
        obtain ⟨lo', -, -, -⟩ := (X.setup u).room_eq (X.compatible u) (reach u hu).1 (σ := sign) (j := j)
          (reach u hu).2.le
        refine ⟨fun h => lo.trans ((X.roomLow_eq h u).trans lo'.symm), fun h => ?_⟩
        rw [lo]
        exact X.roomLow_neg floorPos h (late.trans hu))
      (fun sign j z hz => by
        obtain ⟨past, height⟩ := heights hz
        have h := ((near z.re (late.trans past)).self_of_nhds sign j _ height).1
        rwa [atHeight_signedHeight] at h)
      (fun sign j z hz past i hi => by
        have h := ((near z.re (late.trans past)).self_of_nhds sign j _ (heights hz).2).2 i hi
        rwa [atHeight_signedHeight] at h)
      (fun sign j => by
        obtain ⟨b, U, bound⟩ := horizontal sign j
        exact ⟨b, U, fun z hz far => bound z (heights hz).1 (heights hz).2 far⟩)
  refine ⟨G₁, commonStart, determination, weight, power, join, constant.trans ?_, buffer, error, jet, polylog,
    fun sign j u hu => ?_⟩
  · change c.constant + 4 + 100 = _
    ring
  · rw [room]
    obtain ⟨lo, good, side, hi⟩ := value sign j u hu
    exact ⟨lo, good, side, hi, rfl, rfl⟩

#print axioms Near.exists_geometry

end ColumnEstimates

end Hilbert16.CleanRoom
