import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.FirstBandDepth
import Hilbert16.CleanRoom.Calculus.FirstBandSlack
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.GapBoundBands
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.ProvisionalFirstTube
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedBands
import Hilbert16.CleanRoom.Calculus.SolvedFarPoints
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-! # Close bands of the solved determinations of a provisional test

The solved determinations of a provisional test carry close bands to its Taylor determination, in its chart cut and
its narrower geometry, from some column on: when their gap jets are bounded by a power of the height at the far
upward points of its usable bands, and the logarithms of determinations close to the Taylor determination are close
to its logarithms. The rates, reference logarithms and rows of the curve path come from its regular columns. The
first band is read below the real ray within a tube given by the thin strip of the member, its good heights, its rate
and the depth of the real input; so the slack of the first band is at least a constant times the smaller of the
inverse rate and that depth.
Source: `02-flags.tex:288–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,795–855,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.UniformContours
open scoped Topology ContDiff

/-- The accuracy of the logarithms for the close bands of contour settings. -/
def logAccuracy {m : ℕ} (c : ContourSettings m) : ℝ := min (sideTolerance m c.weight) (c.least / 4)

theorem logAccuracy_pos {m : ℕ} (c : ContourSettings m) : 0 < logAccuracy c :=
  lt_min (sideTolerance_pos (by linarith [c.weight_large]) m) (by linarith [c.least_positive])

/-- The accuracy of the logarithms against the side tolerance and the joins, at a column with large rates. -/
theorem logAccuracy_le {m : ℕ} (c : ContourSettings m) (j : Fin m) {f r : ℝ} (f0 : 0 ≤ f) (r1 : 1 ≤ r) :
    logAccuracy c / ((1 + f) ^ 6 * r) ≤ min (sideTolerance m c.weight / (1 + f) ^ 6) (c.join j / (4 * r)) := by
  have pow1 : 1 ≤ (1 + f) ^ 6 := one_le_pow₀ (by linarith)
  have powPos : 0 < (1 + f) ^ 6 := by positivity
  have r0 : 0 < r := by linarith
  have acc0 := logAccuracy_pos c
  have accTol : logAccuracy c ≤ sideTolerance m c.weight := min_le_left _ _
  have accJoin : logAccuracy c ≤ c.join j / 4 := (min_le_right _ _).trans (by linarith [(c.joins j).1])
  refine le_min ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) powPos]
    calc logAccuracy c * (1 + f) ^ 6 ≤ sideTolerance m c.weight * (1 + f) ^ 6 :=
          mul_le_mul_of_nonneg_right accTol powPos.le
      _ ≤ sideTolerance m c.weight * ((1 + f) ^ 6 * r) := by
          have : (1 + f) ^ 6 ≤ (1 + f) ^ 6 * r := le_mul_of_one_le_right powPos.le r1
          exact mul_le_mul_of_nonneg_left this (by linarith)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc logAccuracy c * (4 * r) ≤ c.join j / 4 * (4 * r) := mul_le_mul_of_nonneg_right accJoin (by positivity)
      _ = c.join j * r := by ring
      _ ≤ c.join j * ((1 + f) ^ 6 * r) := by
          have hj : 0 ≤ c.join j := by linarith [(c.joins j).1, c.least_positive]
          have : r ≤ (1 + f) ^ 6 * r := le_mul_of_one_le_left r0.le pow1
          exact mul_le_mul_of_nonneg_left this hj

/-- The constant of the slack of the first band of a provisional member against the inverse rate and the depth. -/
def firstDepthConstant (K thin B F : ℝ) : ℝ :=
  min (min (1 / 12) (thin / 12)) (min (min 1 K / 3) (min (1 / (3 * max 1 (2 * B / thin))) F))

theorem firstDepthConstant_pos {K thin B F : ℝ} (K0 : 0 < K) (thin0 : 0 < thin) (F0 : 0 < F) :
    0 < firstDepthConstant K thin B F := by
  have M0 : 0 < max 1 (2 * B / thin) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold firstDepthConstant
  exact lt_min (lt_min (by norm_num) (by positivity))
    (lt_min (div_pos (lt_min one_pos K0) (by norm_num)) (lt_min (one_div_pos.mpr (mul_pos (by norm_num) M0)) F0))

/-- The slack of the first band of a provisional member is at least the constant times the smaller of the inverse rate
and the depth. -/
theorem firstDepthConstant_mul_le {K thin B F r d g₂ gw : ℝ} (K0 : 0 < K) (thin0 : 0 < thin) (F0 : 0 < F)
    (r0 : 0 < r) (d0 : 0 ≤ d) (d1 : d ≤ 1) (hg₂ : 1 / r ≤ g₂) (hgw : 1 / r ≤ gw) :
    firstDepthConstant K thin B F * min (1 / r) d ≤
      min (min (g₂ / 8) (min (min (thin / 4) (gw / 4)) (min (1 / max r (1 / K)) (d / max 1 (2 * B / thin))) / 3))
        (min F (1 / 3)) := by
  have M0 : 0 < max 1 (2 * B / thin) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have c0 := (firstDepthConstant_pos (B := B) K0 thin0 F0).le
  have k1 : firstDepthConstant K thin B F ≤ 1 / 12 := by
    unfold firstDepthConstant
    exact (min_le_left _ _).trans (min_le_left _ _)
  have k2 : firstDepthConstant K thin B F ≤ thin / 12 := by
    unfold firstDepthConstant
    exact (min_le_left _ _).trans (min_le_right _ _)
  have k3 : firstDepthConstant K thin B F ≤ min 1 K / 3 := by
    unfold firstDepthConstant
    exact (min_le_right _ _).trans (min_le_left _ _)
  have k4 : firstDepthConstant K thin B F ≤ 1 / (3 * max 1 (2 * B / thin)) := by
    unfold firstDepthConstant
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : firstDepthConstant K thin B F ≤ F := by
    unfold firstDepthConstant
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : firstDepthConstant K thin B F * (3 * max 1 (2 * B / thin)) ≤ 1 :=
    (le_div_iff₀ (mul_pos (by norm_num) M0)).mp k4
  set c := firstDepthConstant K thin B F
  set M := max 1 (2 * B / thin)
  have μ0 : 0 ≤ min (1 / r) d := le_min (by positivity) d0
  have μ1 : min (1 / r) d ≤ 1 := (min_le_right _ _).trans d1
  have μr : min (1 / r) d ≤ 1 / r := min_le_left _ _
  have μd : min (1 / r) d ≤ d := min_le_right _ _
  set μ := min (1 / r) d
  have cμ : c * μ ≤ c := mul_le_of_le_one_right c0 μ1
  have cμ12 : c * μ ≤ μ / 12 := by nlinarith
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · linarith
  · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    · linarith
    · linarith
    · rcases le_total r (1 / K) with h | h
      · rw [max_eq_right h, one_div_one_div]
        have h3 : c * 3 ≤ K := by linarith [k3, min_le_right 1 K]
        linarith [mul_le_mul_of_nonneg_left μ1 (by linarith : (0 : ℝ) ≤ c * 3)]
      · rw [max_eq_left h]
        have h3 : c * 3 ≤ 1 := by linarith [k3, min_le_left 1 K]
        linarith [mul_le_mul_of_nonneg_right h3 μ0]
    · rw [le_div_iff₀ M0]
      linarith [mul_le_mul_of_nonneg_right h4 μ0]
  · linarith
  · linarith

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- Close bands of the solved determinations of provisional tests: one rate level and one logarithm level for all
provisional members of given contour settings, and close bands from any column beyond which the rates, logarithms,
rows, gap jets and logarithms of the member are controlled.
Source: `02-flags.tex:288–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,795–855,905–1004`. -/
theorem exists_provisionalBandLevels {c : ContourSettings m} (cPos : 0 < c.constant + 4 + 100) {Cg : ℝ}
    (Cg0 : 0 ≤ Cg) {T : ℕ} (deep : 24 ≤ T) :
    ∃ X₀ Y : ℝ, 1 ≤ X₀ ∧ 1 ≤ Y ∧ ∀ {R : PacketRequest m n k b} {old : FreePath F}
    {rules : FollowsFreeRules old} {O : OrdinaryTest n b R.jetOrder} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {N : ℕ} {e M p₂ p₁ thin : ℝ} {error : VanishingModulus} {lower time : ℝ}
    (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    (lower₂ : c.power < p₂) {s₂ : ℝ} (later₂ : Pm.wide.commonStart ≤ s₂) {η : ℝ} (η0 : 0 < η)
    (rates : ∀ u, s₂ < u → ∀ i, X₀ ≤ Pm.test.path.rate i u)
    (refs : ∀ u, s₂ < u → ∀ i, Y ≤ Pm.test.path.referenceLog i u)
    (rows : ∀ u, s₂ < u → RowBounds F Pm.test.path (rowConst F) u)
    (up : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z →
      z ∈ (solvedDetermination G Pm.test sign j).domain ∧
        (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G Pm.test sign j).domain ∧
          (∀ s₁ s₃ : Bool, G.old Pm.test.path.freeLog s₁ S.context.firstBand =
            G.old Pm.test.path.freeLog s₃ S.context.firstBand) ∧
          ∀ l, Pm.test.input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand Pm.test.path.freeLog sign j) ∧
            liftedTagValue (solvedLogarithms G sign j l)
                (pathMark G.old S.context.firstBand Pm.test.path.freeLog sign j) (Pm.test.input ((z.re : ℝ) : ℂ)) =
              (solvedDetermination G Pm.test sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧ |z.im| ≤ 1 ∧
        ∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G Pm.test sign j)
          (curveDetermination old rules g smooth N) z.re l) z.im‖ ≤ Cg * |z.im| ^ (T - 1))
    (logs : ∀ sign j z, s₂ < z.re → z ∈ (Pm.test.geometry.room sign j).domain →
      ∀ D : BandDetermination Pm.test.path, z ∈ D.domain →
      (∀ l, j ≤ l → ‖D.background z l - (Pm.test.geometry.determination sign j).background z l‖ ≤
        Cg * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖D.logarithm l z - (Pm.test.geometry.determination sign j).logarithm l z‖ ≤
        logAccuracy c / ((1 + Pm.test.path.referenceLog j z.re) ^ 6 * Pm.test.path.rate j z.re)),
    ∃ σ : ℝ → ℝ, (∀ u, 0 < σ u) ∧ Continuous σ ∧
      (∀ u, s₂ + η / 2 ≤ u → firstDepthConstant (c.constant + 4 + 100) thin (ordinaryBound R.ordinary)
          (firstSlackSize Cg T) * min (1 / Pm.test.path.rate S.context.firstBand u)
            (G.firstBandDepth Pm.test.path.freeLog u (packetRealSourcePath Pm.test u)) ≤ σ u) ∧
      (∀ u, s₂ < u → 0 < G.firstBandDepth Pm.test.path.freeLog u (packetRealSourcePath Pm.test u)) ∧
      Nonempty (CloseBands c (curveDetermination old rules g smooth N) (s₂ + η) Pm.cut Pm.narrow
        (solvedDetermination G Pm.test) (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ)) (fun _ => σ)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign →
        (s₂ < z.re ∧ z ∈ usablePacketBand Pm.test sign j ∧ 0 < signedHeight sign z) ∨
          (j = S.context.firstBand ∧ s₂ < z.re ∧
            ∀ v ∈ uIcc 0 z.im, (z.re : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pm.test)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → ∀ i, j ≤ i →
        ‖(solvedDetermination G Pm.test sign j).background z i -
          (curveDetermination old rules g smooth N).background z i‖ ≤ Cg * |z.im| ^ (T - 1)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → 0 < signedHeight sign z →
        z ∈ usablePacketBand Pm.test sign j) ∧
      ∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → signedHeight sign z < 0 →
        j = S.context.firstBand ∧ z ∈ usablePacketBand Pm.test (!sign) j ∧
          z ∈ (solvedDetermination G Pm.test sign j).domain ∧
          ∀ s₁ s₃ : Bool, G.old Pm.test.path.freeLog s₁ S.context.firstBand =
            G.old Pm.test.path.freeLog s₃ S.context.firstBand := by
  classical
  have ε0 : ∀ j : Fin m, 0 < 2 * c.join j := fun j => by linarith [(c.joins j).1, c.least_positive]
  obtain ⟨X₀, Y, X₀1, Y1, levels⟩ := G.exists_solvedBandLevels (K := c.constant + 4 + 100)
    (K₂ := c.constant + 4 + 100) (ε := fun j => 2 * c.join j) (buffer := 8) (T := T) cPos cPos ε0 Cg0 (by omega) (by omega)
  refine ⟨X₀, Y, X₀1, Y1, ?_⟩
  intro R old rules O g smooth N e M p₂ p₁ thin error lower time Pm dominance lower₂ s₂ later₂ η η0 rates refs rows
    up logs
  set D₀ := curveDetermination old rules g smooth N with hD₀
  -- the data of the member
  have anchorEq : Pm.test.workingAnchor - R.backstep = Pm.wide.commonStart := add_sub_cancel_right _ _
  have pathStart : Pm.test.path.start ≤ Pm.wide.commonStart := by
    have h := Pm.test.path_backstep
    rw [anchorEq] at h
    exact h
  have detEq (sign : Bool) (j : Fin m) : Pm.test.geometry.determination sign j = D₀ := by
    show Pm.cut.determination sign j = D₀
    rw [Pm.cut_determination, Pm.wide_determination]
  have nested : ∀ u, Pm.wide.commonStart < u → ∀ sign j,
      (Pm.narrow.room sign j).side u + 2 * (Pm.narrow.room sign j).sideWidth u ≤ (Pm.test.geometry.room sign j).side u ∧
        (Pm.test.geometry.room sign j).good u + (Pm.narrow.room sign j).collarWidth u ≤
          (Pm.narrow.room sign j).good u := by
    intro u hu sign j
    have h := Pm.nested u hu sign j
    change (Pm.narrow.room sign j).side u + 2 * (Pm.narrow.room sign j).sideWidth u ≤ (Pm.cut.room sign j).side u ∧
      (Pm.cut.room sign j).good u + (Pm.narrow.room sign j).collarWidth u ≤ (Pm.narrow.room sign j).good u
    rw [(Pm.cut_contours sign j).1, (Pm.cut_rooms sign j).1]
    exact h
  have small : ∀ u, s₂ < u → Pm.narrow.error.value u ≤ 1 / 100 := by
    intro u hu
    rw [Pm.narrow_error, ← Pm.columns_error]
    exact Pm.columns.small u (Pm.start_lt.trans (later₂.trans_lt hu))
  have logs' : ∀ sign j z, s₂ < z.re → z ∈ (Pm.test.geometry.room sign j).domain →
      z ∈ (solvedDetermination G Pm.test sign j).domain →
      (∀ l, j ≤ l → ‖(solvedDetermination G Pm.test sign j).background z l - D₀.background z l‖ ≤ Cg * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖(solvedDetermination G Pm.test sign j).logarithm l z - D₀.logarithm l z‖ ≤
        min (sideTolerance m c.weight / (1 + Pm.test.path.referenceLog j z.re) ^ 6)
          (c.join j / (4 * Pm.test.path.rate j z.re)) := by
    intro sign j z late room hz bg l jl
    have h := logs sign j z late room _ hz (fun l' jl' => by rw [detEq]; exact bg l' jl') l jl
    rw [detEq] at h
    exact h.trans (logAccuracy_le c j (by linarith [refs z.re late j]) (X₀1.trans (rates z.re late j)))
  -- the real ray, and the depth of the first band along it
  have fb0 : S.context.firstBand.val = 0 := S.context.firstBand_zero
  have ray : ∀ t : ℝ, s₂ < t → (t : ℂ) ∈ G.firstBandRoom Pm.test :=
    G.firstBandRoom_ray Pm.test (Pm.cut_start.le.trans later₂) fun sign z far usable upward =>
      have h := (up sign S.context.firstBand z far usable upward).2.1 fb0
      ⟨h.1, fun l => (h.2.2 l).1⟩
  have thin0 : 0 < thin := Pm.thin_pos fb0
  have realDomain : ∀ t : ℝ, (t : ℂ) ∈ Pm.test.ordinary.domain := fun t =>
    (Pm.ordinary_range (t : ℂ) (by simpa using thin0)).1
  have φCont : Continuous Pm.test.path.freeLog := by
    have h := Pm.test.path.freeLog_analytic.continuousOn
    rw [show Pm.test.path.domain = univ from curvePath_domain] at h
    exact continuousOn_univ.mp h
  have depthCont := G.firstBandDepth_realSource_continuous Pm.test realDomain Pm.test.path.freeLog
  have depthPos : ∀ u, s₂ < u → 0 < G.firstBandDepth Pm.test.path.freeLog u (packetRealSourcePath Pm.test u) :=
    fun u hu => G.firstBandDepth_pos φCont (G.firstBandInputs_of_room Pm.test (ray u hu))
  -- the tube of the first band, frozen before a column
  have M0 : 0 < max 1 (2 * ordinaryBound R.ordinary / thin) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have K0 : (0 : ℝ) < 1 / (c.constant + 4 + 100) := one_div_pos.mpr cPos
  obtain ⟨raw, hraw⟩ : ∃ raw : ℝ → ℝ, raw = fun t =>
      min (min (thin / 4) (min ((Pm.wide.room true S.context.firstBand).good t)
          ((Pm.wide.room false S.context.firstBand).good t) / 4))
        (min (1 / max (Pm.test.path.rate S.context.firstBand t) (1 / (c.constant + 4 + 100)))
          (G.firstBandDepth Pm.test.path.freeLog t (packetRealSourcePath Pm.test t) /
            max 1 (2 * ordinaryBound R.ordinary / thin))) := ⟨_, rfl⟩
  have rawEq : ∀ t, raw t = min (min (thin / 4) (min ((Pm.wide.room true S.context.firstBand).good t)
          ((Pm.wide.room false S.context.firstBand).good t) / 4))
        (min (1 / max (Pm.test.path.rate S.context.firstBand t) (1 / (c.constant + 4 + 100)))
          (G.firstBandDepth Pm.test.path.freeLog t (packetRealSourcePath Pm.test t) /
            max 1 (2 * ordinaryBound R.ordinary / thin))) := fun t => by rw [hraw]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ → ℝ, δ = fun t => raw (max t (s₂ + η / 2)) := ⟨_, rfl⟩
  have δEq : ∀ t, s₂ + η / 2 ≤ t → δ t = raw t := fun t ht => by rw [hδ]; simp only [max_eq_left ht]
  have rawCont : Continuous raw := by
    rw [hraw]
    have rateCont := Hilbert16.PackageProofs.RetainedContours.rate_continuous Pm.test.path S.context.firstBand
    exact (continuous_const.min ((((Pm.wide.room true S.context.firstBand).continuous_good).min
      (Pm.wide.room false S.context.firstBand).continuous_good).div_const 4)).min
      ((continuous_const.div (rateCont.max continuous_const)
        (fun t => (lt_of_lt_of_le K0 (le_max_right _ _)).ne')).min (depthCont.div_const _))
  have δCont : Continuous δ := by
    rw [hδ]
    exact rawCont.comp (continuous_id.max continuous_const)
  have δPos : ∀ t, 0 < δ t := by
    intro t
    obtain ⟨u, hu⟩ : ∃ u, u = max t (s₂ + η / 2) := ⟨_, rfl⟩
    have e : δ t = raw u := by rw [hδ, hu]
    have late : s₂ + η / 2 ≤ u := by rw [hu]; exact le_max_right _ _
    have past (sign : Bool) : (Pm.wide.room sign S.context.firstBand).start < u := by
      rw [Pm.wide.common_start]
      linarith
    rw [e, rawEq]
    exact lt_min (lt_min (by linarith) (div_pos (lt_min ((Pm.wide.room true _).collar_small u (past true)).1
      ((Pm.wide.room false _).collar_small u (past false)).1) (by norm_num)))
      (lt_min (one_div_pos.mpr (lt_of_lt_of_le K0 (le_max_right _ _))) (div_pos (depthPos u (by linarith)) M0))
  have tube : ∀ t v : ℝ, s₂ + η < t → |v| < δ t → (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pm.test := by
    intro t v ht hv
    rw [δEq t (by linarith), rawEq] at hv
    have late : Pm.wide.commonStart < t := by linarith
    refine G.firstBandRoom_of_member Pm (norm_le_ordinaryBound R.ordinary) late ?_ (fun sign => ?_) ?_
    · exact (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    · rw [Pm.wide_constant]
      refine lt_min ?_ (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have h1 := hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      cases sign
      · linarith [min_le_right ((Pm.wide.room true S.context.firstBand).good t)
          ((Pm.wide.room false S.context.firstBand).good t)]
      · linarith [min_le_left ((Pm.wide.room true S.context.firstBand).good t)
          ((Pm.wide.room false S.context.firstBand).good t)]
    · exact hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨σ, σPos, σCont, σEq, rest⟩ := levels Pm.test (c := c) (D₀ := D₀) (G₂ := Pm.narrow)
    (s := Pm.wide.commonStart) Pm.cut_constant Pm.narrow_constant Pm.narrow_join Pm.narrow_buffer Pm.columns.domain
    pathStart dominance lower₂ Pm.cut_start Pm.narrow_start Pm.narrow_determination Pm.narrow_weight Pm.narrow_power
    Pm.narrow_join nested Pm.large later₂ η0 small rates refs up logs' (rowConst_nonneg F) rows δ δCont δPos tube
  refine ⟨σ, σPos, σCont, fun u hu => ?_, depthPos, rest⟩
  have late : Pm.wide.commonStart < u := by linarith
  rw [σEq u hu, δEq u hu, rawEq]
  exact firstDepthConstant_mul_le cPos thin0 (firstSlackSize_pos Cg0 T)
    (lt_of_lt_of_le one_pos (X₀1.trans (rates u (by linarith) S.context.firstBand)))
    (G.firstBandDepth_nonneg _ _ _) (G.firstBandDepth_le_one _ _ _)
    (le_min (Pm.goods u late true _).2 (Pm.goods u late false _).2)
    (le_min (Pm.goods u late true _).1 (Pm.goods u late false _).1)

end SheetGraph

#print axioms firstDepthConstant_mul_le
#print axioms SheetGraph.exists_provisionalBandLevels

end Hilbert16.CleanRoom
