import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryBandRooms
import Hilbert16.ChartRoomContinuation.AuxiliaryChartRooms
import Hilbert16.ChartRoomContinuation.AuxiliaryGeometry
import Hilbert16.FlagContours.Buffered
import Hilbert16.FlagContours.Geometry
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
/-! # Auxiliary chart rooms with a common range of angles -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped Topology

/-- The same finite order, strip, and late range serve all auxiliary angles
in a fixed positive interval. Source: `02-flags.tex:581–630` and `04-calculus.tex:46–77`. -/
theorem ChartPathContext.exists_auxiliaryChartGeometryFamily
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} {P : FreePath F} {f : ℂ → ComplexSpace n}
    (X : ChartPathContext E P f) (old : AngularGeometry P)
    (N : ℕ) (floor weight δ θ : ℝ) (hδ : 0 < δ) (positive : 0 < θ) (half : θ ≤ 1 / 2) :
    ∃ (S w Cg : ℝ) (p : ℕ) (ω : VanishingModulus), floor ≤ S ∧ weight ≤ w ∧
      ∀ eps : Fin m → ℝ, (∀ j, θ ≤ eps j ∧ eps j ≤ 1 / 2) →
        ∃ G : AngularGeometry P,
          G.commonStart = S ∧
          (∀ sign j, G.determination sign j =
            chartDetermination E P f X.region X.region_open X.analytic) ∧
          G.sideWeight = w ∧ G.sidePower = old.sidePower ∧
          G.epsilon = (fun j => 2 * eps j) ∧ G.constant = Cg ∧ G.error = ω ∧
          G.jetOrder = N ∧ G.polylogPower = p ∧ G.bufferPower = 8 ∧
          (∀ sign j u, S < u →
            (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
            (G.room sign j).sideWidth u ≤
              2 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower)) ∧
          (∀ sign (j : Fin m), j.val = 0 → ∀ u, S < u → -(1 / P.rate j u) ≤ (G.room sign j).lower u) ∧
          (∀ sign j z, z ∈ (G.room sign j).domain → ChartLogRegion P j z) ∧
          ∀ sign j z, z ∈ (G.room sign j).domain →
            z ∈ angularRange P j X.width floor ∧ |z.im| < δ := by
  obtain ⟨s, hs, ⟨H⟩⟩ := X.estimates N floor
  let w := max weight (dominanceWeight F)
  have wFloor : weight ≤ w := le_max_left _ _
  have wTwo : 2 ≤ w := (dominanceWeight_ge F).trans (le_max_right _ _)
  obtain ⟨cut, hcut⟩ := Filter.eventually_atTop.mp
    (eventually_regime H (w := w) H.constant_positive.le (by linarith) positive H.polylogPower)
  let start := max cut s
  let M := requestError H H.constant H.polylogPower H.constant_positive.le
  have narrow : ∀ᶠ u in atTop, ∀ j, X.width / δ < P.rate j u :=
    Filter.eventually_all.mpr fun j => (H.rate_diverges j).eventually (eventually_gt_atTop _)
  have fast : ∀ᶠ u in atTop, ∀ j, 4 < P.rate j u :=
    Filter.eventually_all.mpr fun j => (H.rate_diverges j).eventually (eventually_gt_atTop _)
  have small : ∀ᶠ u in atTop, M.value u < 1 / 4 :=
    M.tends_zero.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨far, hfar⟩ := Filter.eventually_atTop.mp (narrow.and (fast.and small))
  let S := max far (max P.start start) + 1
  have startS : start < S := by dsimp [S]; linarith [le_max_right P.start start, le_max_right far (max P.start start)]
  have past : P.start ≤ S := by dsimp [S]; linarith [le_max_left P.start start, le_max_right far (max P.start start)]
  have floorS : floor ≤ S := hs.trans ((le_max_right cut s).trans startS.le)
  refine ⟨S, w, H.constant + X.width + 100, H.polylogPower, M, floorS, wFloor, ?_⟩
  intro eps bounds
  let T : Setup H :=
    { C := H.constant, Pw := H.polylogPower, w := w, K := old.sidePower, ε := eps,
      εmin := θ, S0 := start,
      hC := le_rfl, hP := le_rfl, hw := X.width_large, hwt := wTwo,
      hK2 := old.sidePower_lower, hK4 := old.sidePower_upper,
      hεmin := positive, hεh := half, hε := bounds,
      hS0 := le_max_right _ _, regime := fun u hu => hcut u ((le_max_left _ _).trans hu.le) }
  have compatible : BandCompatible H T.S0 := by
    intro sign j hj u hu t ht _
    have gap := (T.reg hu).rate_le (show j ≤ (⟨j.val + 1, hj⟩ : Fin m) from Nat.le_succ _)
    change th _ sign ⟨j.val + 1, hj⟩ u t ≤ th _ sign ⟨j.val + 1, hj⟩ u t + _
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg ht (sub_nonneg.mpr gap)) (by norm_num))
  have err : ErrorControl T M := by
    constructor
    · intro u _
      change H.error.value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower P u
      linarith [(H.exceptional_error 8).nonnegative u, gapSum_nonneg H.constant H.polylogPower P u]
    · intro u _
      change (H.exceptional_error 8).value u ≤ H.error.value u + (H.exceptional_error 8).value u +
        gapSum H.constant H.polylogPower P u
      linarith [H.error.nonnegative u, gapSum_nonneg H.constant H.polylogPower P u]
    · intro u _ i l hil
      change gapRatio H.constant H.polylogPower (P.referenceLog i u - P.referenceLog l u) ≤
        H.error.value u + (H.exceptional_error 8).value u + gapSum H.constant H.polylogPower P u
      linarith [H.error.nonnegative u, (H.exceptional_error 8).nonnegative u,
        gapRatio_le_gapSum H.constant H.polylogPower P u hil]
  have dom : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ T.w :=
    fun r j h _ => (dominanceWeight_dom F r j h).trans (le_max_right _ _)
  obtain ⟨G, common, det, weightEq, powerEq, angles, constant, error, orderEq, polylog, bufferEq,
    rooms, dimensions, rootLower⟩ := T.exists_auxiliaryChartGeometry compatible startS past dom M err
  have farLe : far ≤ S := by dsimp [S]; linarith [le_max_left far (max P.start start)]
  have logs (sign : Bool) (j : Fin m) (z : ℂ) (hz : z ∈ (G.room sign j).domain) :
      ChartLogRegion P j z := by
    have late : S < z.re := (G.common_start sign j).trans common ▸ hz.1
    have lower (sgn : Bool) (l : Fin m) (hl : l.val = 0) (u : ℝ) (hu : G.commonStart < u) :=
      rootLower sgn l hl u (common ▸ hu)
    exact chartRooms_logRegion_of G (fun sgn l => congrFun (congrFun det sgn) l) lower S
      (fun u hu => by
        have h := (hfar u (farLe.trans hu.le)).2
        exact ⟨⟨error.symm ▸ h.2, fun l => (h.1 l).le⟩, common.symm ▸ hu⟩) sign j z hz late
  refine ⟨G, common, fun sign j => congrFun (congrFun det sign) j, weightEq, powerEq, angles,
    constant, error, orderEq, polylog, bufferEq, dimensions, rootLower, logs, ?_⟩
  intro sign j z hz
  have h := T.auxiliaryRoom_angularRange compatible startS ((rooms sign j).2.2.2 hz)
  have late : S < z.re := (G.common_start sign j).trans common ▸ hz.1
  have widthLe := (div_lt_iff₀ hδ).mp ((hfar z.re (farLe.trans late.le)).1 j)
  have rate : 0 < P.rate j z.re := (H.positive j z.re
    ((le_max_right cut s).trans_lt (startS.trans late))).2
  have thin : X.width / P.rate j z.re < δ :=
    (div_lt_iff₀ rate).mpr (by simpa only [mul_comm] using widthLe)
  exact ⟨⟨floorS.trans_lt late, h.2⟩, h.2.trans thin⟩

#print axioms ChartPathContext.exists_auxiliaryChartGeometryFamily

end Hilbert16.OneRateLayers.PathSupply
