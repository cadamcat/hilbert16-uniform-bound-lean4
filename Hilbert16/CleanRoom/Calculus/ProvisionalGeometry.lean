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
import Hilbert16.CleanRoom.Calculus.ProvisionalBands
import Hilbert16.CleanRoom.Calculus.ProvisionalFirstTube
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.SetupNesting
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedGeometry
import Hilbert16.CleanRoom.Calculus.SolvedPhaseRegion
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialColumnClose
import Hilbert16.CleanRoom.Calculus.TrialPointReads
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
import Hilbert16.PackageProofs.UniformContours.SourceInputs.UniformRows
/-! # The geometry of the solved determinations of a provisional member

One constant of the columns and one rate and logarithm level serve all provisional members of given contour settings.
Beyond a column after which the rates, logarithms, rows, gap jets and logarithms of a member are controlled, and with
the horizontal phase of its solved determinations bounded at the far upward points of its usable bands, the solved
determinations of the member are the
determinations of an angular geometry with the side weight, side power and joins of the settings. Its rooms lie in
regions of far upward points of usable bands and of the first-band tube, on which the solved and Taylor
determinations are close, and it reads a point as every determination close to the Taylor one does.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,795–855,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.UniformContours
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The constant of the depth of the first rooms of the geometries of provisional members. -/
def memberDepthConstant (K thin B F : ℝ) : ℝ := 1 / min (1 / 4) (firstDepthConstant K thin B F)

theorem memberDepthConstant_pos {K thin B F : ℝ} (K0 : 0 < K) (thin0 : 0 < thin) (F0 : 0 < F) :
    0 < memberDepthConstant K thin B F :=
  one_div_pos.mpr (lt_min (by norm_num) (firstDepthConstant_pos K0 thin0 F0))

/-- A first lower edge below a quarter of the inverse rate and a slack above the constant times the smaller of the
inverse rate and a depth lies below that smaller quantity over the constant of the members. -/
theorem neg_min_le_memberDepth {K thin B F r d σ : ℝ} (K0 : 0 < K) (thin0 : 0 < thin) (F0 : 0 < F) (r0 : 0 < r)
    (d0 : 0 ≤ d) (hσ : firstDepthConstant K thin B F * min (1 / r) d ≤ σ) :
    -min (1 / r / 4) σ ≤ -(min (1 / r) d / memberDepthConstant K thin B F) := by
  have c0 := firstDepthConstant_pos (B := B) K0 thin0 F0
  unfold memberDepthConstant
  rw [div_div_eq_mul_div, div_one, neg_le_neg_iff]
  have μ0 : 0 ≤ min (1 / r) d := le_min (by positivity) d0
  have μr : min (1 / r) d ≤ 1 / r := min_le_left _ _
  have x4 : min (1 / 4) (firstDepthConstant K thin B F) ≤ 1 / 4 := min_le_left _ _
  have xc : min (1 / 4) (firstDepthConstant K thin B F) ≤ firstDepthConstant K thin B F := min_le_right _ _
  refine le_min ?_ ?_
  · have := mul_le_mul_of_nonneg_left x4 μ0
    linarith
  · have := mul_le_mul_of_nonneg_left xc μ0
    linarith

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The solved determinations of every provisional member, beyond a column of control and with their horizontal
phase bounded at the far upward points of the usable bands, are the determinations of an angular geometry with the settings, whose rooms lie in the
close-band regions and which reads a point as every determination close to the Taylor one does.
Source: `02-flags.tex:288–407,581–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,795–855,905–1004`. -/
theorem exists_memberGeometries : ∃ κ : ℝ, 1 ≤ κ ∧ ∀ {c : ContourSettings m} (_ : 0 < c.constant + 4 + 100)
    {Cg : ℝ} (_ : 0 ≤ Cg) {T : ℕ} (_ : 24 ≤ T),
    ∃ X₀ Y : ℝ, 1 ≤ X₀ ∧ 1 ≤ Y ∧ ∀ {R : PacketRequest m n k b} {old : FreePath F}
    {rules : FollowsFreeRules old} {O : OrdinaryTest n b R.jetOrder} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {N : ℕ} {e M p₂ p₁ thin : ℝ} {error : VanishingModulus} {lower time : ℝ}
    (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time), κ ≤ e →
    (∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight) →
    c.power < p₂ → ∀ {s₂ : ℝ}, Pm.wide.commonStart ≤ s₂ → ∀ {η : ℝ}, 0 < η →
    (∀ u, s₂ < u → ∀ i, X₀ ≤ Pm.test.path.rate i u) →
    (∀ u, s₂ < u → ∀ i, Y ≤ Pm.test.path.referenceLog i u) →
    (∀ u, s₂ < u → RowBounds F Pm.test.path (rowConst F) u) →
    (∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z →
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
          (curveDetermination old rules g smooth N) z.re l) z.im‖ ≤ Cg * |z.im| ^ (T - 1)) →
    (∀ sign j z, s₂ < z.re → z ∈ (Pm.test.geometry.room sign j).domain →
      ∀ D : BandDetermination Pm.test.path, z ∈ D.domain →
      (∀ l, j ≤ l → ‖D.background z l - (Pm.test.geometry.determination sign j).background z l‖ ≤
        Cg * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖D.logarithm l z - (Pm.test.geometry.determination sign j).logarithm l z‖ ≤
        logAccuracy c / ((1 + Pm.test.path.referenceLog j z.re) ^ 6 * Pm.test.path.rate j z.re)) →
    (∀ sign j, ∃ b U : ℝ, ∀ z : ℂ, s₂ < z.re → z ∈ usablePacketBand Pm.test sign j → 0 < signedHeight sign z →
      U < z.re → |fderiv ℝ (fun w => ((solvedDetermination G Pm.test sign j).logarithm j w).im) z 1| ≤
        Real.exp (b * Pm.test.path.referenceLog j z.re)) →
    ∃ (σ : ℝ → ℝ) (G' : AngularGeometry (curvePath old rules g smooth)),
      G'.commonStart = s₂ + 2 * η ∧
      (∀ sign j z l, (G'.determination sign j).background z l =
        (solvedDetermination G Pm.test sign j).background z l) ∧
      (∀ sign j z l, (G'.determination sign j).logarithm l z =
        (solvedDetermination G Pm.test sign j).logarithm l z) ∧
      G'.sideWeight = c.weight ∧ G'.sidePower = c.power ∧ G'.epsilon = c.join ∧ G'.constant = c.constant + 104 ∧
      G'.bufferPower = 8 ∧ G'.error = error ∧ G'.jetOrder = N ∧ G'.polylogPower = c.polylog ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, s₂ + 2 * η < u → (G'.room sign j).lower u ≤
        -(min (1 / Pm.test.path.rate j u) (G.firstBandDepth Pm.test.path.freeLog u (packetRealSourcePath Pm.test u)) /
          memberDepthConstant (c.constant + 4 + 100) thin (ordinaryBound R.ordinary) (firstSlackSize Cg T))) ∧
      (∀ u, s₂ < u → 0 < G.firstBandDepth Pm.test.path.freeLog u (packetRealSourcePath Pm.test u)) ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (solvedDetermination G Pm.test sign j).domain ∩
        heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign) ∧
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
      (∀ sign j z, z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
          (Pm.cut.room sign j).side (s₂ + η) sign → signedHeight sign z < 0 →
        j = S.context.firstBand ∧ z ∈ usablePacketBand Pm.test (!sign) j ∧
          z ∈ (solvedDetermination G Pm.test sign j).domain ∧
          ∀ s₁ s₃ : Bool, G.old Pm.test.path.freeLog s₁ S.context.firstBand =
            G.old Pm.test.path.freeLog s₃ S.context.firstBand) ∧
      ∀ (sign : Bool) (j : Fin m) (z : ℂ) (passed : Set (Fin m)) (join : Fin m → ℝ), s₂ + 2 * η < z.re →
        0 ≤ signedHeight sign z → (∀ i, join i ≤ c.join i) →
        (∀ p, (p = j ∨ p ∈ passed) → ∀ D : BandDetermination (curvePath old rules g smooth),
          CloseOff (curveDetermination old rules g smooth N) (solvedDetermination G Pm.test sign p)
            (heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign p)
              (Pm.cut.room sign p).side (s₂ + η) sign) p D →
          TrialReads D c.weight c.power join sign j z passed) →
        (z ∈ (G'.room sign j).domain ∧ signedHeight sign z ≤ (G'.room sign j).side z.re) ∧
          ∀ p ∈ passed, (G'.room sign p).good z.re + (G'.room sign p).collarWidth z.re < signedHeight sign z := by
  obtain ⟨κ, κ1, geometry⟩ := exists_solvedGeometry
  refine ⟨κ, κ1, fun {c} cPos {Cg} Cg0 {T} deep => ?_⟩
  obtain ⟨X₀, Y, X₀1, Y1, levels⟩ := G.exists_provisionalBandLevels cPos Cg0 deep
  refine ⟨X₀, Y, X₀1, Y1, ?_⟩
  intro R old rules O g smooth N e M p₂ p₁ thin error lower time Pm κe dominance lower₂ s₂ later₂ η η0 rates refs
    rows up logs horizontal
  obtain ⟨σ, -, -, σLow, depthPos, ⟨B⟩, classify, gaps, posUsable, negFlip⟩ :=
    levels Pm dominance lower₂ later₂ η0 rates refs rows up logs
  have startLe : Pm.start ≤ s₂ + η := by
    have := Pm.start_lt
    linarith
  have late : s₂ + η < s₂ + 2 * η := by linarith
  have inSolved (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
        (Pm.cut.room sign j).side (s₂ + η) sign) :
      z ∈ (solvedDetermination G Pm.test sign j).domain := by
    rcases classify sign j z hz with ⟨far, usable, upward⟩ | ⟨j0, -, segment⟩
    · exact (up sign j z far usable upward).1
    · subst j0
      have h := segment z.im right_mem_uIcc
      rw [vertical_line_eq] at h
      exact (mem_iInter.mp h sign).1
  have positive (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ heightRegion (nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
        (Pm.cut.room sign j).side (s₂ + η) sign) :
      0 ≤ Pm.test.path.referenceLog j z.re :=
    le_trans (by linarith) (refs z.re (by linarith [hz.1]) j)
  have region := G.horizontal_on_region Pm.test
    (low := fun sign j => nestLow Pm.cut (fun _ => σ) (firstSlack Pm.narrow σ) sign j)
    (high := fun sign j => (Pm.cut.room sign j).side) (start := s₂ + η) (s := s₂)
    (fun sign j => B.low_continuous sign j) (fun sign j => (Pm.cut.room sign j).continuous_side)
    (by linarith) positive inSolved posUsable negFlip
    (fun sign j z far usable upward => (up sign j z far usable upward).1) horizontal
  obtain ⟨G', commonStart, determination, weightEq, powerEq, joinEq, constantEq, bufferEq, errorEq, jetEq, polylogEq,
    rooms, firstLower, reads⟩ := geometry (Pm.columns_from (s₂ + η) startLe) B κe late dominance (fun sign j => by
      obtain ⟨b', U, bound⟩ := region sign j
      exact ⟨b', U, fun z _ hz far => bound z hz far⟩)
  refine ⟨σ, G', commonStart, fun sign j z l => ?_, fun sign j z l => ?_, weightEq, powerEq, joinEq, constantEq,
    bufferEq, errorEq.trans (Pm.columns_from_error _ _), jetEq, polylogEq, fun sign j hj u hu => ?_, depthPos, rooms,
    classify, gaps, posUsable, negFlip, reads⟩
  rotate_left 2
  · have j0 : j = S.context.firstBand := Fin.ext (hj.trans S.context.firstBand_zero.symm)
    subst j0
    have low : (G'.room sign S.context.firstBand).lower u ≤
        -min (1 / Pm.test.path.rate S.context.firstBand u / 4) (σ u) := firstLower sign _ hj u hu
    exact low.trans (neg_min_le_memberDepth cPos (Pm.thin_pos hj) (firstSlackSize_pos Cg0 T)
      (lt_of_lt_of_le one_pos (X₀1.trans (rates u (by linarith) S.context.firstBand)))
      (G.firstBandDepth_nonneg _ _ _) (σLow u (by linarith)))
  · rw [determination]
    rfl
  · rw [determination]
    rfl

end SheetGraph

end Hilbert16.CleanRoom
