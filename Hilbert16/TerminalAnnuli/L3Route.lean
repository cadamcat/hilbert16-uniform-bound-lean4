import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L3CoverCell
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Frame
import Hilbert16.TerminalAnnuli.L3FrameRates
import Hilbert16.TerminalAnnuli.L3FwdBwd
import Hilbert16.TerminalAnnuli.L3GridM
import Hilbert16.TerminalAnnuli.L3GridO
import Hilbert16.TerminalAnnuli.L3Index
import Hilbert16.TerminalAnnuli.L3LayerFit
import Hilbert16.TerminalAnnuli.L3MCell
import Hilbert16.TerminalAnnuli.L3MxBase
import Hilbert16.TerminalAnnuli.L3NRoute
import Hilbert16.TerminalAnnuli.L3NTuple
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathData
import Hilbert16.TerminalAnnuli.L3PathEst
import Hilbert16.TerminalAnnuli.L3PathFull
import Hilbert16.TerminalAnnuli.L3Rep
import Hilbert16.TerminalAnnuli.L3RouteFacts
import Hilbert16.TerminalAnnuli.L3RouteSingle
import Hilbert16.TerminalAnnuli.L3SpecData
import Hilbert16.TerminalAnnuli.L3TopData
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.RoomFit
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The small-slope catalog near one ordinary center

Near an ordinary center, for a fixed sign of the amplitude, finitely many
letters represent every increasing subarc with small slope: short subarcs
by short straightened letters, long subarcs with bounded main clock length
by mixed-trimmed one-rate letters of a finite one-rate grid, and the
remaining long subarcs by trimmed mixed letters of a finite slope grid when
the slope is not too small, and otherwise by chained mixed letters made of
a slope cell and two one-rate cells. The slope grid fixes a common
clock-ratio length `Δ_W` and the largest main clock length of the one-rate
grid; the one-rate grid fixes a common trim length and the largest one-rate
threshold; these fix the slope threshold between the last two kinds, the
bound for trim clock lengths of trimmed mixed letters and the length
threshold of the short letters.

The statement is generic over the cell data; numeric facts of the cell are
hypotheses, discharged for frame cells separately.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-! Heartbeat budget: see `L3CoverCell`. -/
set_option maxHeartbeats 4000000 in

/-- Increasing small-slope subarcs near an ordinary center, with a fixed
amplitude sign, are represented by finitely many letters. -/
theorem l3_center_generic (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F)
    (Z : L3CellData C N) (q : Space N.factor.ordinaryCount)
    (hT0 : Z.T.o0 = complexify q)
    {κ : ℚ} (R : L3Rates Z.S0 (l3aq C N) N.profiles.statePower κ)
    (sl : ℝ) (hsl : 0 < sl) (hRslope : R.slope = sl) (hRam : R.am = frameAlphaMin F)
    (hsl32 : sl ≤ frameDelta F / 32) (hslAmax : sl + frameDelta F / 4 ≤ frameAmax F)
    (hAmax0 : |(0 : ℝ)| + frameDelta F / 4 ≤ frameAmax F)
    (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀)
    (hRβ : R.βmax = Z.T.βmax)
    (hry : (N.profiles.count : ℝ) * Z.y0 < Z.T.rF)
    (hy0r : Z.y0 < Z.T.rF)
    (hsmallK : R.βmax * R.slope * (Z.T.fastK * Z.y0) ≤ R.am / 4)
    (ho0r : ‖complexify q - Z.T.o0‖ ≤ Z.T.δ / 4)
    (hδ : frameDelta F ≤ Z.T.δ)
    (hr0 : frameR0 F ≤ Z.T.r0) (hrF : frameRF F ≤ Z.T.rF)
    (hβm : Z.T.βmax = frameBetaMax F)
    (hρη : frameDelta F / 4 ≤ Z.T.δ / 4)
    (hρX : frameRhoX3 F * Real.exp (Z.T.βmax * 1) ≤ min Z.T.r0 Z.T.rF)
    (hcount : (N.profiles.count : ℝ) ≤ F.profileCountBound)
    (hFb : Z.T.field.bound ≤ 4 * F.analyticBound / 3)
    (hsm : L3Small N F)
    (hS0 : ∀ j, j ∈ Z.S0 ↔ l3aq C N j = 0)
    (hβmin : ∀ j ∈ Z.S0, frameBetaMin F ≤ |(N.profiles.statePower j : ℝ)|)
    (hbig2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) ≤ frameBigC F * ε / 2)
    (Lit : L3LiteralSystems C N) :
    ∃ rad > 0, ∃ letters : List TerminalLetter, ∀ V, V.DegreeLE d →
      ∀ curve start finish, ScalarSubarc P V curve start finish →
      ‖N.factor.ordinary (A.parameter V) - q‖ < rad →
      0 < (κ : ℝ) * signedAmpD C N (A.parameter V) →
      |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ sl →
      (C.sign : ℝ) * logClockAlong P V curve start <
        (C.sign : ℝ) * logClockAlong P V curve finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish) := by
  classical
  have hδ0 := frameDelta_pos F
  have hbigpos : 0 < frameBigC F * ε := by
    have hE : 0 < frameBigC F := by unfold frameBigC l3E0; positivity
    exact mul_pos hE hsm.eps_pos
  have hy0 : 0 ≤ Z.y0 := by
    unfold L3CellData.y0; exact mul_nonneg hs.pos.le (Real.exp_pos _).le
  have hZb0 : 0 ≤ Z.Zb R.slope R.am := by
    unfold L3CellData.Zb
    have h1 := R.slope_nonneg
    have h2 := Z.T.fastK_nonneg
    have h3 : 0 ≤ (2 : ℝ) / (R.am / 2) := by have := R.am_pos; positivity
    have h4 : 0 ≤ 2 * ((N.profiles.count : ℝ) * Z.y0) := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h4) h3
  have hβR : 0 ≤ R.βmax := by rw [hRβ, hβm]; exact (frameBetaMax_pos F).le
  have hbig : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < frameBigC F * ε := by
    linarith
  -- short and trim rooms at the center
  obtain ⟨M1, M2, -, -, h1, h2, hp1, hm1, hp2, hm2, -, -, -, hf1, hf2⟩ :=
    l3_m_cell_rooms C N F hfit Z R sl hRslope hRam q 0 ho0r hρη hρX hAmax0 hcount hFb hsm
  have hamp1 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M1.amp :=
    lt_of_lt_of_le hbig h1
  have hamp2 : Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am)) < M2.amp :=
    lt_of_lt_of_le hbig h2
  have hampS : Z.y0 * Real.exp (R.βmax * Z.Zb R.slope R.am) < M1.amp := by
    refine lt_of_le_of_lt ?_ hamp1
    apply mul_le_mul_of_nonneg_left _ hy0
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmax1 : R.slope < M1.maxSlope := by linarith [hm1]
  have hmax2 : R.slope < M2.maxSlope := by linarith [hm2]
  have hpc1 : |(0 : ℝ)| + R.slope < M1.pSlack := by rw [abs_zero]; linarith [hp1]
  have hpc2 : |(0 : ℝ)| + R.slope < M2.pSlack := by rw [abs_zero]; linarith [hp2]
  -- slope grid and the largest main clock length
  obtain ⟨cellsM, hcovM⟩ := l3_grid_m C N F hfit Z q hT0 R sl hsl hRslope hRam hδ hρη hρX
    hcount hFb hsm hslAmax
  obtain ⟨ΔWs, hΔWsd⟩ : ∃ ΔWs : ℝ, ΔWs = (cellsM.map (fun B => B.ΔW)).foldr max 0 + 1 :=
    ⟨_, rfl⟩
  have hΔWs : 0 < ΔWs := by
    rw [hΔWsd]; linarith [foldr_max_nonneg (fun B => B.ΔW) cellsM]
  obtain ⟨Wmax, hWmaxd⟩ : ∃ Wmax : ℝ, Wmax = 2 * ΔWs + 1 := ⟨_, rfl⟩
  have hWmax0 : 0 ≤ Wmax := by rw [hWmaxd]; linarith
  -- one-rate index and weights
  obtain ⟨Da, hDa, w, hw, hwpos⟩ := exists_charge_weights (l3aq C N)
  have hκI : |((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).κ : ℝ)| ≤ 1 := by
    show |(κ : ℝ)| ≤ 1
    rw [R.κ_abs]
  have hτL : ∀ i, (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inl i) ∉ Z.S0 ∧
      l3aq C N ((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inl i)) < 0 :=
    fun i => ⟨fun hmem => (ne_of_lt (l3Idx_left _ _ hS0 _ κ i)) ((hS0 _).mp hmem),
      l3Idx_left _ _ hS0 _ κ i⟩
  have hτR : ∀ i, (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inr (.inl i)) ∉
      Z.S0 ∧ ¬ l3aq C N ((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ
        (.inr (.inl i))) < 0 :=
    fun i => ⟨fun hmem => (ne_of_gt (l3Idx_right _ _ hS0 _ κ i)) ((hS0 _).mp hmem),
      not_lt.mpr (l3Idx_right _ _ hS0 _ κ i).le⟩
  have hslowI : ∀ s, l3aq C N ((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ
      (.inr (.inr s))) = 0 :=
    fun s => (hS0 _).mp ((Z.S0.orderIsoOfFin rfl) s).2
  have hIs : ∀ s, (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inr (.inr s)) ∈
      Z.S0 := fun s => ((Z.S0.orderIsoOfFin rfl) s).2
  -- one-rate grid and the common trim length
  obtain ⟨cellsO, hcovO⟩ := l3_grid_o C N F Z q hT0 hδ hr0 hrF hβm
    (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ) Z.hβ hκI (fun _ => rfl)
    (fun i => w ((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inl i)))
    (fun i => hwpos _ (ne_of_lt (l3Idx_left _ _ hS0 _ κ i)))
    (fun i => w ((l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ).τ (.inr (.inl i))))
    (fun i => hwpos _ (ne_of_gt (l3Idx_right _ _ hS0 _ κ i)))
    Da hDa sl hsl R.am R.am_pos (Z.y0 * Real.exp (R.βmax * (4 * Z.Zb R.slope R.am)))
    (by positivity) (Z.y0 * Real.exp (R.βmax * (2 * Z.Zb R.slope R.am))) Wmax
    (by positivity) (by linarith [hsm.big_profile]) hWmax0
  obtain ⟨ΔO, hΔOd⟩ : ∃ ΔO : ℝ, ΔO = (cellsO.map (fun B => B.Δ)).foldr max 0 + 1 :=
    ⟨_, rfl⟩
  have hΔOpos : 0 < ΔO := by
    rw [hΔOd]; linarith [foldr_max_nonneg (fun B => B.Δ) cellsO]
  have hΔO0 : 0 ≤ ΔO := hΔOpos.le
  obtain ⟨Lmax, hLmaxd⟩ : ∃ Lmax : ℝ,
      Lmax = (cellsO.map (fun B => (Da : ℝ) * B.M.thr)).foldr max 0 + 2 * ΔO + 1 :=
    ⟨_, rfl⟩
  have hLmax : 0 < Lmax := by
    rw [hLmaxd]; linarith [foldr_max_nonneg (fun B => (Da : ℝ) * B.M.thr) cellsO]
  -- slope threshold between chained and trimmed mixed letters
  obtain ⟨Θ, hΘd⟩ : ∃ Θ : ℝ, Θ = (cellsO.map (fun B => (Da : ℝ) * B.M.thr)).foldr max 0 :=
    ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘd]; exact foldr_max_nonneg _ _
  obtain ⟨s1, hs1d⟩ : ∃ s1 : ℝ, s1 = min (ΔWs / (2 * (Θ + 1))) (1 / (2 * (ΔO + 1))) :=
    ⟨_, rfl⟩
  have hs1 : 0 < s1 := by
    rw [hs1d]; exact lt_min (by positivity) (by positivity)
  obtain ⟨Tmax, hTmaxd⟩ : ∃ Tmax : ℝ, Tmax = ΔWs / s1 + 1 := ⟨_, rfl⟩
  have hTmax : 0 < Tmax := by rw [hTmaxd]; positivity
  -- short letters
  obtain ⟨radS, hradS, lettersS, hS⟩ := l3_short_cell_generic C N Z q hT0 R sl hRslope
    hm hc hε hs hε0 hRβ hry hy0r hsmallK ho0r 0 (frameAmax F) (frameAmax_pos F) 1
    (frameDelta F / 4) (frameRhoX3 F) one_pos (div_pos (frameDelta_pos F) four_pos)
    (frameRhoX3_pos F) hρη hρX hAmax0 M1 hampS (by rw [← hRslope]; exact hmax1)
    (by rw [← hRslope]; exact hpc1) Lmax hLmax hf1 Lit
  refine ⟨min radS (frameDelta F / 16), lt_min hradS (by linarith),
    lettersS ++ (cellsM.flatMap (fun B => l3MList C N Z κ
        (l3SpecData Z.T R Z.hβ B.o0r B.ho0r B.pc (frameAmax F)
          (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
          (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax)
        B.M1 B.M2 B.ΔW B.M Tmax B.lib B.ΔW_pos hTmax B.fit1 B.fit2 Lit) ++
      (cellsO.flatMap (fun B => l3OList C N Z
        (l3SpecData Z.T R Z.hβ q ho0r 0 (frameAmax F) (frameAmax_pos F) 1
          (frameDelta F / 4) (frameRhoX3 F) one_pos (div_pos (frameDelta_pos F) four_pos)
          (frameRhoX3_pos F) hρη hρX hAmax0) M1 M2 ΔO B.LO B.M B.hpos B.lib hΔOpos hf1 hf2 Lit) ++
      cellsM.flatMap (fun B => cellsO.flatMap (fun BU => cellsO.flatMap (fun BO =>
        l3NList C N Z κ
          (l3SpecData Z.T R Z.hβ B.o0r B.ho0r B.pc (frameAmax F)
            (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
            (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX B.hAmax)
          B.M1 B.M2 ΔO BU.LO BU.M B.M BO.LO BO.M ΔWs BU.hpos BO.hpos BU.lib B.lib BO.lib
          hΔOpos hΔWs B.fit1 B.fit2 Lit))))),
    fun V hV curve start finish h hclose hsgn hslope hinc => ?_⟩
  have hcloseS : ‖N.factor.ordinary (A.parameter V) - q‖ < radS :=
    lt_of_lt_of_le hclose (min_le_left _ _)
  have hclose16 : ‖N.factor.ordinary (A.parameter V) - q‖ < frameDelta F / 16 :=
    lt_of_lt_of_le hclose (min_le_right _ _)
  have hcloseδ : ‖N.factor.ordinary (A.parameter V) - q‖ < Z.T.δ / 2 := by linarith
  have hclose8 : ‖N.factor.ordinary (A.parameter V) - q‖ < frameDelta F / 4 / 2 := by
    linarith
  by_cases hL : (C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start < Lmax
  · obtain ⟨L, hL', hrep⟩ := hS V hV curve start finish h hcloseS hsgn hslope hinc hL
    exact ⟨L, List.mem_append_left _ hL', hrep⟩
  have hLge : Lmax ≤ (C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start := not_lt.mp hL
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  obtain ⟨i, hi⟩ := C.covered V h.degree (curve start) (h.admissible start hsI)
  obtain ⟨j, hj⟩ := C.covered V h.degree (curve finish) (h.admissible finish hfI)
  have hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    exact hcloseδ
  have hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4) := by
    have hsub : complexify (N.factor.ordinary (A.parameter V)) - complexify q
        = complexify (N.factor.ordinary (A.parameter V) - q) := by
      ext l
      simp [complexify, Pi.sub_apply, Complex.ofReal_sub]
    rw [hT0, mem_ball, dist_eq_norm, hsub, norm_complexify]
    linarith
  have hslope' : |signedAmpD C N (A.parameter V)| * (3 / 2) ≤ R.slope := by
    rw [hRslope]; exact hslope
  obtain ⟨PD⟩ := l3_path_data Z hm hc hε hs hε0 R hRβ hry hy0r hsmallK i j V hV curve
    h.ordered (fun s _ => h.solution s) (fun s hs' => h.admissible s hs') hinc hord hord4 hi hj
    hsgn hslope'
  by_cases hW : PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start) < Wmax
  · -- bounded main clock length: one-rate grid
    have hthr0 : 0 ≤ (cellsO.map (fun B => (Da : ℝ) * B.M.thr)).foldr max 0 :=
      foldr_max_nonneg _ _
    have hlen : 2 * ΔO ≤ (C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start := by linarith
    have hmem := l3_o_tuple_mem C F Z R (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ)
      rfl rfl hIs q sl hRslope Wmax ΔO hΔO0 PD (by linarith) hlen hW
    obtain ⟨B, hB, hdist⟩ := hcovO _ hmem
    have hΔB : B.Δ ≤ ΔO := by
      rw [hΔOd]; linarith [le_foldr_max (fun B => B.Δ) cellsO B hB]
    have hthrB : (Da : ℝ) * B.M.thr ≤
        (cellsO.map (fun B => (Da : ℝ) * B.M.thr)).foldr max 0 :=
      le_foldr_max (fun B => (Da : ℝ) * B.M.thr) cellsO B hB
    have hlong : (Da : ℝ) * B.M.thr + 2 * ΔO <
        (C.sign : ℝ) * logClockAlong P V curve finish -
          (C.sign : ℝ) * logClockAlong P V curve start := by linarith
    have hrep := l3_o_route C N Z q hT0 R hm hc hε hs hRβ q ho0r 0 (frameAmax F)
      (frameAmax_pos F) 1 (frameDelta F / 4) (frameRhoX3 F) one_pos
      (div_pos (frameDelta_pos F) four_pos) (frameRhoX3_pos F) hρη hρX hAmax0 M1 M2
      hamp1 hamp2 hmax1 hmax2 hpc1 hpc2 hf1 hf2
      (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ) rfl rfl (fun _ => rfl) hτL hτR
      (l3Idx_right _ _ hS0 _ κ) hslowI _ _ Da (fun i => hw _) (fun i => hw _) B ΔO hΔB Lit
      V curve start finish h i j PD hcloseδ (by rw [hp1]; exact hclose8)
      (by rw [hp2]; exact hclose8) hsgn hlong hdist
    refine ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨B, hB, l3OList_mem C N Z _ M1 M2 ΔO B.LO B.M B.hpos B.lib
        hΔOpos hf1 hf2 Lit i j⟩))), hrep⟩
  · -- large main clock length: slope grid
    have hWge : Wmax ≤ PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
        (C.sign : ℝ) * logClockAlong P V curve start) := not_lt.mp hW
    have hcmem : (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
        ((κ : ℝ) * PD.s) : Space (N.factor.ordinaryCount + 1)) ∈ l3SlopeSet F q sl := by
      refine ⟨?_, ?_⟩
      · show ‖Fin.init (Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
          ((κ : ℝ) * PD.s)) - q‖ ≤ frameDelta F / 8
        rw [Fin.init_snoc]
        linarith
      · show |Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
          ((κ : ℝ) * PD.s) (Fin.last _)| ≤ sl
        rw [Fin.snoc_last, abs_mul, R.κ_abs, one_mul, abs_of_pos PD.s_pos, ← hRslope]
        exact PD.s_le
    obtain ⟨B, hB, hdist⟩ := hcovM _ hcmem
    have hBW : B.ΔW ≤ ΔWs := by
      rw [hΔWsd]; linarith [le_foldr_max (fun B => B.ΔW) cellsM B hB]
    have hsP := PD.s_pos
    by_cases hsmall : PD.s < s1
    · -- small slope: chained letters
      have hs1a : s1 ≤ ΔWs / (2 * (Θ + 1)) := by rw [hs1d]; exact min_le_left _ _
      have hs1b : s1 ≤ 1 / (2 * (ΔO + 1)) := by rw [hs1d]; exact min_le_right _ _
      have hsΔO : PD.s * (2 * ΔO) < 1 := by
        have h1 : PD.s < 1 / (2 * (ΔO + 1)) := lt_of_lt_of_le hsmall hs1b
        rw [lt_div_iff₀ (by positivity)] at h1
        nlinarith
      have hrate : 2 * (Θ + 1) < ΔWs / PD.s := by
        have h1 : PD.s < ΔWs / (2 * (Θ + 1)) := lt_of_lt_of_le hsmall hs1a
        rw [lt_div_iff₀ (by positivity)] at h1
        rw [lt_div_iff₀ hsP]
        linarith
      have hsW : PD.s * (ΔWs / PD.s) = ΔWs := mul_div_cancel₀ _ hsP.ne'
      have hlongN : 2 * ΔO + 2 * (ΔWs / PD.s) <
          (C.sign : ℝ) * logClockAlong P V curve finish -
            (C.sign : ℝ) * logClockAlong P V curve start := by
        have hkey : PD.s * (2 * ΔO + 2 * (ΔWs / PD.s)) < PD.s *
            ((C.sign : ℝ) * logClockAlong P V curve finish -
              (C.sign : ℝ) * logClockAlong P V curve start) := by
          have e : PD.s * (2 * ΔO + 2 * (ΔWs / PD.s)) = PD.s * (2 * ΔO) + 2 * ΔWs := by
            rw [mul_add, show PD.s * (2 * (ΔWs / PD.s)) = 2 * (PD.s * (ΔWs / PD.s)) by ring,
              hsW]
          rw [e]
          linarith
        exact lt_of_mul_lt_mul_left hkey hsP.le
      have hq0 : 0 ≤ ΔWs / PD.s := (div_pos hΔWs hsP).le
      have hlenW : PD.s * (ΔWs / PD.s) ≤ Wmax := by rw [hsW, hWmaxd]; linarith
      have hmemU := l3_layer_tuple_mem C F Z R
        (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ) rfl rfl hIs q sl hRslope Wmax
        ((C.sign : ℝ) * logClockAlong P V curve start + ΔO)
        ((C.sign : ℝ) * logClockAlong P V curve start + ΔO + ΔWs / PD.s) PD (by linarith)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        (by rw [show (C.sign : ℝ) * logClockAlong P V curve start + ΔO + ΔWs / PD.s -
          ((C.sign : ℝ) * logClockAlong P V curve start + ΔO) = ΔWs / PD.s by ring]
            exact hlenW)
      have hmemO := l3_layer_tuple_mem C F Z R
        (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ) rfl rfl hIs q sl hRslope Wmax
        ((C.sign : ℝ) * logClockAlong P V curve finish - ΔO - ΔWs / PD.s)
        ((C.sign : ℝ) * logClockAlong P V curve finish - ΔO) PD (by linarith)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
        (by rw [show (C.sign : ℝ) * logClockAlong P V curve finish - ΔO -
          ((C.sign : ℝ) * logClockAlong P V curve finish - ΔO - ΔWs / PD.s) = ΔWs / PD.s by ring]
            exact hlenW)
      obtain ⟨BU, hBU, hdU⟩ := hcovO _ hmemU
      obtain ⟨BO, hBO, hdO⟩ := hcovO _ hmemO
      have hΔU : BU.Δ ≤ ΔO := by
        rw [hΔOd]; linarith [le_foldr_max (fun B => B.Δ) cellsO BU hBU]
      have hΔO' : BO.Δ ≤ ΔO := by
        rw [hΔOd]; linarith [le_foldr_max (fun B => B.Δ) cellsO BO hBO]
      have hrU : (Da : ℝ) * BU.M.thr < ΔWs / PD.s := by
        have := le_foldr_max (fun B => (Da : ℝ) * B.M.thr) cellsO BU hBU
        rw [← hΘd] at this
        linarith
      have hrO : (Da : ℝ) * BO.M.thr < ΔWs / PD.s := by
        have := le_foldr_max (fun B => (Da : ℝ) * B.M.thr) cellsO BO hBO
        rw [← hΘd] at this
        linarith
      have hrep := l3_n_route C N F Z q hT0 R hm hc hε hs hRβ sl hRslope hRam hsl32 hβmin
        hbig hρη hρX Lit B (l3Idx (l3aq C N) Z.S0 hS0 N.profiles.statePower κ) rfl rfl
        (fun _ => rfl) hτL hτR (l3Idx_right _ _ hS0 _ κ) hslowI _ _ Da (fun i => hw _)
        (fun i => hw _) BU BO ΔO hΔU hΔO' ΔWs hBW V curve start finish h i j PD hcloseδ hsgn
        hdist hrU hrO hdU hdO hlongN
      exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨B, hB, List.mem_flatMap.mpr ⟨BU, hBU,
          List.mem_flatMap.mpr ⟨BO, hBO, l3NList_mem C N Z κ _ B.M1 B.M2 ΔO BU.LO BU.M B.M
            BO.LO BO.M ΔWs BU.hpos BO.hpos BU.lib B.lib BO.lib hΔOpos hΔWs B.fit1 B.fit2
            Lit i j⟩⟩⟩))), hrep⟩
    · -- slope bounded below: trimmed mixed letters
      have hs1le : s1 ≤ PD.s := not_lt.mp hsmall
      have htmax : B.ΔW / PD.s < Tmax := by
        have h1 : B.ΔW / PD.s ≤ ΔWs / PD.s := div_le_div_of_nonneg_right hBW hsP.le
        have h2 : ΔWs / PD.s ≤ ΔWs / s1 := div_le_div_of_nonneg_left hΔWs.le hs1 hs1le
        rw [hTmaxd]; linarith
      have hΔW : 2 * B.ΔW + 1 ≤ Wmax := by rw [hWmaxd]; linarith
      have hlong : 2 * B.ΔW < PD.s * ((C.sign : ℝ) * logClockAlong P V curve finish -
          (C.sign : ℝ) * logClockAlong P V curve start) := by linarith
      have hrep := l3_m_route C N F Z q hT0 R hm hc hε hs hRβ sl hRslope hRam hsl32 hβmin
        hbig hρη hρX Lit B V curve start finish h i j PD hcloseδ hsgn hdist hlong Tmax hTmax
        htmax
      exact ⟨_, List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨B, hB, l3MList_mem C N Z κ _ B.M1 B.M2 B.ΔW B.M Tmax B.lib
          B.ΔW_pos hTmax B.fit1 B.fit2 Lit i j⟩)), hrep⟩

#print axioms l3_center_generic

end Hilbert16.TerminalAnnuli
