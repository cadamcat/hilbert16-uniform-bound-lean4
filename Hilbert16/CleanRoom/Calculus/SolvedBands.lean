import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.AxisGaps
import Hilbert16.CleanRoom.Calculus.CloseBandsSupply
import Hilbert16.CleanRoom.Calculus.CloseColumns
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.ColumnDetermination
import Hilbert16.CleanRoom.Calculus.FirstBandSlack
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.GapBoundBands
import Hilbert16.CleanRoom.Calculus.GapJets
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetHeights
import Hilbert16.CleanRoom.Calculus.SolvedBandJets
import Hilbert16.CleanRoom.Calculus.SolvedBelowRay
import Hilbert16.CleanRoom.Calculus.TagValue
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.UniformContours.SourceInputs.Compat
/-! # Close bands of the solved determinations of one test

The solved determinations of a test carry close bands to a Taylor determination from some later start on, when their
gap jets are bounded by a power of the height at the far upward points of the usable bands and the logarithms follow
the backgrounds. The first band is read below the real ray to a depth of three times a slack which is at most a third
of the depth of a tube about the ray where the solved determinations of both signs are defined; there the gaps of one
sign are those of the other.
Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,905–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.UniformContours
open scoped Topology

theorem signedHeight_ofReal (sign : Bool) (u : ℝ) : signedHeight sign (u : ℂ) = 0 := by
  simp [signedHeight]

theorem abs_signedHeight (sign : Bool) (z : ℂ) : |signedHeight sign z| = |z.im| := by
  rw [signedHeight, abs_mul, lateralSign_abs, one_mul]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- The real ray lies in the first band of both signs of a test past a column from which the far upward points of the
first usable bands of both signs are read at their real columns. -/
theorem firstBandRoom_ray {Q : PacketRequest m n k b} (Tt : PacketTest F n b Q) {s₂ : ℝ}
    (later : Tt.geometry.commonStart ≤ s₂)
    (up : ∀ sign z, s₂ < z.re → z ∈ usablePacketBand Tt sign S.context.firstBand → 0 < signedHeight sign z →
      ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G Tt sign S.context.firstBand).domain ∧
        ∀ l, Tt.input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
          (pathMark G.old S.context.firstBand Tt.path.freeLog sign S.context.firstBand)) :
    ∀ t : ℝ, s₂ < t → (t : ℂ) ∈ G.firstBandRoom Tt := by
  intro t ht
  have fb0 : S.context.firstBand.val = 0 := S.context.firstBand_zero
  refine mem_iInter.mpr fun sign => ?_
  have cut : Tt.workingAnchor - Q.backstep < t := by
    rw [← Tt.geometry_backstep]
    exact later.trans_lt ht
  obtain ⟨z, hre, usable, upward⟩ := exists_usable_above Tt sign fb0 cut
  have h := up sign z (by rw [hre]; exact ht) usable upward
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.1
    rwa [hre] at h1
  · have past : (Tt.geometry.room sign S.context.firstBand).start < t := by
      rw [Tt.geometry.common_start]
      exact later.trans_lt ht
    exact Tt.geometry.root_ray _ fb0 sign t past
  · show Tt.input (t : ℂ) ∈ ⋂ l, liftedTagDomain (solvedLogarithms G sign S.context.firstBand l)
      (pathMark G.old S.context.firstBand Tt.path.freeLog sign S.context.firstBand)
    refine mem_iInter.mpr fun l => ?_
    have hl := h.2 l
    rwa [hre] at hl

/-- Close bands of the solved determinations of one test from a bound of their gap jets at the far upward points of
its usable bands. Source: `02-flags.tex:352–407,581–697,729–774`; `03-separation.tex:114–147,276–277`;
`04-calculus.tex:46–77,675–687,905–1004`. -/
theorem exists_solvedBandLevels {K K₂ Cg : ℝ} {ε : Fin m → ℝ} {buffer T : ℕ} (K0 : 0 < K) (K₂0 : 0 < K₂)
    (ε0 : ∀ j, 0 < ε j) (Cg0 : 0 ≤ Cg) (deep : 2 * (buffer + 1) + 6 ≤ T) (ten : 10 ≤ T) :
    ∃ X₀ Y : ℝ, 1 ≤ X₀ ∧ 1 ≤ Y ∧ ∀ {Q : PacketRequest m n k b} (Tt : PacketTest F n b Q) {c : ContourSettings m}
    {D₀ : BandDetermination Tt.path} {G₂ : AngularGeometry Tt.path} {s : ℝ},
    Tt.geometry.constant = K → G₂.constant = K₂ → G₂.epsilon = ε → G₂.bufferPower = buffer →
    ∀ (whole : D₀.domain = univ) (pathStart : Tt.path.start ≤ s)
    (dominance : ∀ r j, 0 < F.coefficient r j → (∀ l, l < j → F.coefficient r l = 0) →
      2 + (∑ l, |F.coefficient r l|) / F.coefficient r j ≤ c.weight)
    {p₂ : ℝ} (lower₂ : c.power < p₂) (commonG : Tt.geometry.commonStart = s) (common₂ : G₂.commonStart = s)
    (det₂ : G₂.determination = fun _ _ => D₀) (weight₂ : G₂.sideWeight = c.weight) (power₂ : G₂.sidePower = p₂)
    (join₂ : G₂.epsilon = fun j => 2 * c.join j)
    (nested : ∀ u, s < u → ∀ sign j,
      (G₂.room sign j).side u + 2 * (G₂.room sign j).sideWidth u ≤ (Tt.geometry.room sign j).side u ∧
        (Tt.geometry.room sign j).good u + (G₂.room sign j).collarWidth u ≤ (G₂.room sign j).good u)
    (large₂ : ∀ u, s < u → ∀ l, sideFloor m c.weight c.power p₂ ≤ Tt.path.referenceLog l u)
    {s₂ : ℝ} (later₂ : s ≤ s₂) {η : ℝ} (η0 : 0 < η) (small : ∀ u, s₂ < u → G₂.error.value u ≤ 1 / 100)
    (rates : ∀ u, s₂ < u → ∀ i, X₀ ≤ Tt.path.rate i u) (refs : ∀ u, s₂ < u → ∀ i, Y ≤ Tt.path.referenceLog i u)
    (up : ∀ sign j z, s₂ < z.re → z ∈ usablePacketBand Tt sign j → 0 < signedHeight sign z →
      z ∈ (solvedDetermination G Tt sign j).domain ∧
        (j.val = 0 → ((z.re : ℝ) : ℂ) ∈ (solvedDetermination G Tt sign j).domain ∧
          (∀ s₁ s₃ : Bool, G.old Tt.path.freeLog s₁ S.context.firstBand =
            G.old Tt.path.freeLog s₃ S.context.firstBand) ∧
          ∀ l, Tt.input ((z.re : ℝ) : ℂ) ∈ liftedTagDomain (solvedLogarithms G sign j l)
              (pathMark G.old S.context.firstBand Tt.path.freeLog sign j) ∧
            liftedTagValue (solvedLogarithms G sign j l) (pathMark G.old S.context.firstBand Tt.path.freeLog sign j)
                (Tt.input ((z.re : ℝ) : ℂ)) =
              (solvedDetermination G Tt sign j).logarithm l ((z.re : ℝ) : ℂ)) ∧ |z.im| ≤ 1 ∧
        ∀ l, ∀ r ≤ 2, ‖iteratedDeriv r (backgroundGap (solvedDetermination G Tt sign j) D₀ z.re l) z.im‖ ≤
          Cg * |z.im| ^ (T - 1))
    (logs : ∀ sign j z, s₂ < z.re → z ∈ (Tt.geometry.room sign j).domain →
      z ∈ (solvedDetermination G Tt sign j).domain →
      (∀ l, j ≤ l → ‖(solvedDetermination G Tt sign j).background z l - D₀.background z l‖ ≤ Cg * |z.im| ^ 9) →
      ∀ l, j ≤ l → ‖(solvedDetermination G Tt sign j).logarithm l z - D₀.logarithm l z‖ ≤
        min (sideTolerance m c.weight / (1 + Tt.path.referenceLog j z.re) ^ 6)
          (c.join j / (4 * Tt.path.rate j z.re)))
    {A : ℝ} (hA : 0 ≤ A) (rows : ∀ u, s₂ < u → RowBounds F Tt.path A u)
    (δ : ℝ → ℝ) (δCont : Continuous δ) (δPos : ∀ u, 0 < δ u)
    (tube : ∀ t v : ℝ, s₂ + η < t → |v| < δ t → (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Tt),
    ∃ σ : ℝ → ℝ, (∀ u, 0 < σ u) ∧ Continuous σ ∧
      (∀ u, s₂ + η / 2 ≤ u → σ u = min (min (min ((G₂.room true S.context.firstBand).good u)
        ((G₂.room false S.context.firstBand).good u) / 8) (δ u / 3)) (min (firstSlackSize Cg T) (1 / 3))) ∧
      Nonempty (CloseBands c D₀ (s₂ + η) Tt.geometry G₂ (solvedDetermination G Tt)
        (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ)) (fun _ => σ)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
          (Tt.geometry.room sign j).side (s₂ + η) sign →
        (s₂ < z.re ∧ z ∈ usablePacketBand Tt sign j ∧ 0 < signedHeight sign z) ∨
          (j = S.context.firstBand ∧ s₂ < z.re ∧
            ∀ v ∈ uIcc 0 z.im, (z.re : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Tt)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
          (Tt.geometry.room sign j).side (s₂ + η) sign → ∀ i, j ≤ i →
        ‖(solvedDetermination G Tt sign j).background z i - D₀.background z i‖ ≤ Cg * |z.im| ^ (T - 1)) ∧
      (∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
          (Tt.geometry.room sign j).side (s₂ + η) sign → 0 < signedHeight sign z → z ∈ usablePacketBand Tt sign j) ∧
      ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
          (Tt.geometry.room sign j).side (s₂ + η) sign → signedHeight sign z < 0 →
        j = S.context.firstBand ∧ z ∈ usablePacketBand Tt (!sign) j ∧
          z ∈ (solvedDetermination G Tt sign j).domain ∧
          ∀ s₁ s₃ : Bool, G.old Tt.path.freeLog s₁ S.context.firstBand = G.old Tt.path.freeLog s₃ S.context.firstBand := by
  obtain ⟨X₀, Y, X₀1, Y1, levels⟩ := exists_gapBoundLevels (F := F) K0 K₂0 ε0 Cg0 deep
  refine ⟨X₀, Y, X₀1, Y1, ?_⟩
  intro Q Tt c D₀ G₂ s hK hK₂ hε hq whole pathStart dominance p₂ lower₂ commonG common₂ det₂ weight₂ power₂ join₂
    nested large₂ s₂ later₂ η η0 small rates refs up logs A hA rows δ δCont δPos tube
  classical
  have fb0 : S.context.firstBand.val = 0 := S.context.firstBand_zero
  -- the real ray lies in the first band of both signs
  have ray : ∀ t : ℝ, s₂ < t → (t : ℂ) ∈ G.firstBandRoom Tt :=
    G.firstBandRoom_ray Tt (by rw [commonG]; exact later₂) fun sign z far usable upward =>
      have h := (up sign S.context.firstBand z far usable upward).2.1 fb0
      ⟨h.1, fun l => (h.2.2 l).1⟩
  -- a cap below an eighth of the good height of the first band of both signs, frozen before the start
  have past₂ (sign : Bool) {u : ℝ} (late : s < u) : (G₂.room sign S.context.firstBand).start < u := by
    rw [G₂.common_start, common₂]
    exact late
  obtain ⟨cap, hcap⟩ : ∃ cap : ℝ → ℝ, cap = fun u =>
      min ((G₂.room true S.context.firstBand).good (max u (s₂ + η / 2)))
        ((G₂.room false S.context.firstBand).good (max u (s₂ + η / 2))) / 8 := ⟨_, rfl⟩
  have capPos : ∀ u, 0 < cap u := by
    intro u
    subst hcap
    have late : s < max u (s₂ + η / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact div_pos (lt_min ((G₂.room true S.context.firstBand).collar_small _ (past₂ true late)).1
      ((G₂.room false S.context.firstBand).collar_small _ (past₂ false late)).1) (by norm_num)
  have capCont : Continuous cap := by
    subst hcap
    have mx : Continuous fun u : ℝ => max u (s₂ + η / 2) := continuous_id.max continuous_const
    exact (((G₂.room true S.context.firstBand).continuous_good.comp mx).min
      ((G₂.room false S.context.firstBand).continuous_good.comp mx)).div_const 8
  have capLe (sign : Bool) {u : ℝ} (late : s₂ + η / 2 ≤ u) :
      cap u ≤ (G₂.room sign S.context.firstBand).good u / 8 := by
    subst hcap
    simp only [max_eq_left late]
    cases sign
    · linarith [min_le_right ((G₂.room true S.context.firstBand).good u)
        ((G₂.room false S.context.firstBand).good u)]
    · linarith [min_le_left ((G₂.room true S.context.firstBand).good u)
        ((G₂.room false S.context.firstBand).good u)]
  -- the slack of the first band
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ → ℝ, σ = fun u =>
      min (min (cap u) (δ u / 3)) (min (firstSlackSize Cg T) (1 / 3)) :=
    ⟨_, rfl⟩
  have σle (u : ℝ) : σ u ≤ cap u ∧ σ u ≤ δ u / 3 ∧ σ u ≤ firstSlackSize Cg T ∧ σ u ≤ 1 / 3 := by
    subst hσ
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have σPos : ∀ u, 0 < σ u := by
    intro u
    subst hσ
    exact lt_min (lt_min (capPos u) (div_pos (δPos u) (by norm_num)))
      (lt_min (firstSlackSize_pos Cg0 T) (by norm_num))
  have σCont : Continuous σ := by
    subst hσ
    exact (capCont.min (δCont.div_const 3)).min continuous_const
  have σSize : ∀ u, σ u ≤ firstSlackSize Cg T := fun u => (σle u).2.2.1
  have σEq : ∀ u, s₂ + η / 2 ≤ u → σ u = min (min (min ((G₂.room true S.context.firstBand).good u)
      ((G₂.room false S.context.firstBand).good u) / 8) (δ u / 3)) (min (firstSlackSize Cg T) (1 / 3)) := by
    intro u hu
    subst hσ hcap
    simp only [max_eq_left hu]
  -- three slacks are below the side of the first band of either sign
  have shortOf (sign : Bool) {u : ℝ} (late : s₂ + η / 2 < u) :
      3 * σ u ≤ (Tt.geometry.room sign S.context.firstBand).side u := by
    have late₁ : s < u := by linarith
    have st₂ := past₂ sign late₁
    have o := (G₂.room sign S.context.firstBand).ordered u st₂
    have cp := (G₂.room sign S.context.firstBand).collar_positive u st₂
    have sw := (G₂.room sign S.context.firstBand).side_positive u st₂
    have gp := ((G₂.room sign S.context.firstBand).collar_small u st₂).1
    have nest := (nested u late₁ sign S.context.firstBand).1
    have c1 := capLe sign late.le
    have s1 := (σle u).1
    linarith
  -- usable points
  have usableOf {sign : Bool} {j : Fin m} {z : ℂ} (late : s < z.re) (pos : 0 < signedHeight sign z)
      (hi : signedHeight sign z ≤ (Tt.geometry.room sign j).side z.re)
      (lo : (Tt.geometry.room sign j).lower z.re < signedHeight sign z) : z ∈ usablePacketBand Tt sign j := by
    have past : (Tt.geometry.room sign j).start < z.re := by rw [Tt.geometry.common_start, commonG]; exact late
    obtain ⟨-, -, upper⟩ := usable_side_positive Tt.geometry sign j past
    exact ⟨⟨past, lo, lt_of_le_of_lt hi upper⟩, hi⟩
  have rootLower {sign : Bool} {u : ℝ} (late : s < u) :
      (Tt.geometry.room sign S.context.firstBand).lower u < 0 := by
    have past : (Tt.geometry.room sign S.context.firstBand).start < u := by
      rw [Tt.geometry.common_start, commonG]; exact late
    have r : (Tt.geometry.room sign S.context.firstBand).lower ((u : ℂ)).re < signedHeight sign (u : ℂ) :=
      (Tt.geometry.root_ray _ fb0 sign u past).2.1
    rwa [Complex.ofReal_re, signedHeight_ofReal] at r
  -- the points of the regions: far upward points of a usable band, or points of the tube in the first band
  have classify {sign : Bool} {j : Fin m} {z : ℂ}
      (hz : z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
        (Tt.geometry.room sign j).side (s₂ + η) sign) :
      (z ∈ usablePacketBand Tt sign j ∧ 0 < signedHeight sign z) ∨
        (j = S.context.firstBand ∧ signedHeight sign z ≤ 0 ∧ z ∈ G.firstBandRoom Tt ∧ |z.im| < 3 * σ z.re ∧
          ∀ v ∈ uIcc 0 z.im, (z.re : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Tt) := by
    have zre : s₂ + η < z.re := hz.1
    have lo : nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j z.re < signedHeight sign z := hz.2.1
    have hi : signedHeight sign z < (Tt.geometry.room sign j).side z.re := hz.2.2
    have late : s < z.re := by linarith
    by_cases h : j.val = 0
    · have j0 : j = S.context.firstBand := Fin.ext (h.trans fb0.symm)
      rw [nestLow_first h] at lo
      rcases lt_or_ge 0 (signedHeight sign z) with pos | nonpos
      · left
        subst j0
        exact ⟨usableOf late pos hi.le (lt_trans (rootLower late) pos), pos⟩
      · right
        have habs : |z.im| < 3 * σ z.re := by
          rw [← abs_signedHeight sign z, abs_of_nonpos nonpos]
          linarith
        have deep : |z.im| < δ z.re := lt_of_lt_of_le habs (by linarith [(σle z.re).2.1])
        have t := tube z.re z.im zre deep
        rw [vertical_line_eq] at t
        refine ⟨j0, nonpos, t, habs, fun v hv => tube z.re v zre (lt_of_le_of_lt ?_ deep)⟩
        rcases le_total 0 z.im with h0 | h0
        · rw [uIcc_of_le h0] at hv
          rw [abs_of_nonneg hv.1, abs_of_nonneg h0]
          exact hv.2
        · rw [uIcc_of_ge h0] at hv
          rw [abs_of_nonpos hv.2, abs_of_nonpos h0]
          linarith [hv.1]
    · left
      rw [nestLow_later h] at lo
      have pos : 0 < signedHeight sign z :=
        (lower_pos_of_later Tt.geometry (sign := sign) h (by rw [commonG]; exact late)).trans lo
      exact ⟨usableOf late pos hi.le lo, pos⟩
  -- the gaps below the real ray in the first band
  have gaps : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign →
      (0 < signedHeight sign z ∨ (j.val = 0 ∧ signedHeight sign z < 0)) → ∀ i, j ≤ i → ∀ r ≤ 2,
        ‖iteratedDeriv r (backgroundGap (solvedDetermination G Tt sign j) D₀ z.re i) z.im‖ ≤
          Cg * |z.im| ^ (T - 1) := by
    intro sign j z hz side i _ r hr
    have zre : s₂ < z.re := by linarith [hz.1]
    rcases classify hz with ⟨usable, pos⟩ | ⟨j0, nonpos, room, small, -⟩
    · exact (up sign j z zre usable pos).2.2.2 i r hr
    · rcases side with pos | ⟨-, neg⟩
      · exact absurd pos (not_lt.mpr nonpos)
      subst j0
      have short : -signedHeight sign z ≤ (Tt.geometry.room (!sign) S.context.firstBand).side z.re := by
        have e := neg_le_abs (signedHeight sign z)
        rw [abs_signedHeight] at e
        linarith [shortOf (!sign) (show s₂ + η / 2 < z.re by linarith [hz.1])]
      exact G.firstBand_gap_below Tt D₀ (sign := sign)
        (fun z' hre usable' upward' =>
          ⟨(up (!sign) _ z' hre usable' upward').1, ((up (!sign) _ z' hre usable' upward').2.1 fb0).2.1,
            (up (!sign) _ z' hre usable' upward').2.2.2⟩)
        zre neg room short i r hr
  -- the solved first band agrees with the Taylor determination on the real ray
  have axisZero (sign : Bool) {u : ℝ} (late : s₂ < u) (l : Fin m) :
      (solvedDetermination G Tt sign S.context.firstBand).background (u : ℂ) l = D₀.background (u : ℂ) l := by
    have hS : (u : ℂ) ∈ (solvedDetermination G Tt sign S.context.firstBand).domain :=
      (mem_iInter.mp (ray u late) sign).1
    have past : (Tt.geometry.room sign S.context.firstBand).start < u := by
      rw [Tt.geometry.common_start, commonG]; linarith
    obtain ⟨-, side0, -⟩ := usable_side_positive Tt.geometry sign S.context.firstBand past
    have h := backgroundGap_axis_zero (solvedDetermination G Tt sign S.context.firstBand) D₀ whole hS sign l 0
      (C := Cg) (e := T - 1) (by omega) (by
        filter_upwards [Ioo_mem_nhdsGT side0] with t ht
        have zre : (atHeight sign u t).re = u := by simp [atHeight]
        have zim : (atHeight sign u t).im = lateralSign sign * t := by simp [atHeight]
        have sh : signedHeight sign (atHeight sign u t) = t := by
          cases sign <;> simp [signedHeight, atHeight, lateralSign]
        have usable : atHeight sign u t ∈ usablePacketBand Tt sign S.context.firstBand := by
          refine usableOf (by rw [zre]; linarith) (by rw [sh]; exact ht.1) (by rw [sh, zre]; exact ht.2.le) ?_
          rw [sh, zre]
          linarith [rootLower (sign := sign) (show s < u by linarith), ht.1]
        have bd := (up sign _ (atHeight sign u t) (by rw [zre]; exact late) usable (by rw [sh]; exact ht.1)).2.2.2
          l 0 (by norm_num)
        rw [zre, zim, abs_mul, lateralSign_abs, one_mul, abs_of_pos ht.1] at bd
        exact bd)
    simp only [iteratedDeriv_zero] at h
    rw [backgroundGap_zero] at h
    exact sub_eq_zero.mp h
  -- the backgrounds in the regions
  have background : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign → ∀ l, j ≤ l →
      ‖(solvedDetermination G Tt sign j).background z l - D₀.background z l‖ ≤ Cg * |z.im| ^ 9 := by
    intro sign j z hz l jl
    have zre : s₂ < z.re := by linarith [hz.1]
    have gapEq : (solvedDetermination G Tt sign j).background z l - D₀.background z l =
        iteratedDeriv 0 (backgroundGap (solvedDetermination G Tt sign j) D₀ z.re l) z.im := by
      rw [iteratedDeriv_zero]
      simp only [backgroundGap, vertical_line_eq]
    have lower : ∀ x : ℝ, |x| ≤ 1 → Cg * |x| ^ (T - 1) ≤ Cg * |x| ^ 9 := fun x hx =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg x) hx (by omega)) Cg0
    rcases classify hz with ⟨usable, pos⟩ | ⟨j0, nonpos, -, small, -⟩
    · have h := up sign j z zre usable pos
      rw [gapEq]
      exact (h.2.2.2 l 0 (by norm_num)).trans (lower _ h.2.2.1)
    · have one : |z.im| ≤ 1 := by linarith [(σle z.re).2.2.2]
      rcases nonpos.lt_or_eq with neg | zero
      · rw [gapEq]
        exact (gaps sign j z hz (Or.inr ⟨by rw [j0]; exact fb0, neg⟩) l jl 0 (by norm_num)).trans (lower _ one)
      · have im0 : z.im = 0 := by
          have e := abs_signedHeight sign z
          rw [zero, abs_zero] at e
          exact abs_eq_zero.mp e.symm
        have real : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [im0])
        subst j0
        rw [real, axisZero sign zre l, sub_self, norm_zero]
        exact mul_nonneg Cg0 (pow_nonneg (abs_nonneg _) _)
  -- the logarithms in the regions
  have logsAll : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign → ∀ i, j ≤ i →
      ‖(solvedDetermination G Tt sign j).logarithm i z - D₀.logarithm i z‖ ≤
        min (sideTolerance m c.weight / (1 + Tt.path.referenceLog j z.re) ^ 6)
          (c.join j / (4 * Tt.path.rate j z.re)) := by
    intro sign j z hz
    have zre : s₂ < z.re := by linarith [hz.1]
    rcases classify hz with ⟨usable, pos⟩ | ⟨j0, -, room, -, -⟩
    · exact logs sign j z zre usable.1 (up sign j z zre usable pos).1 (background sign j z hz)
    · have mem := mem_iInter.mp room sign
      subst j0
      exact logs sign _ z zre mem.2.1 mem.1 (background sign _ z hz)
  have inside : ∀ sign j, heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign ⊆ (solvedDetermination G Tt sign j).domain := by
    intro sign j z hz
    have zre : s₂ < z.re := by linarith [hz.1]
    rcases classify hz with ⟨usable, pos⟩ | ⟨j0, -, room, -, -⟩
    · exact (up sign j z zre usable pos).1
    · subst j0
      exact (mem_iInter.mp room sign).1
  have closeRegion : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign → ∀ i, j ≤ i →
      ‖(solvedDetermination G Tt sign j).background z i - D₀.background z i‖ ≤ Cg * |z.im| ^ (T - 1) := by
    intro sign j z hz i hi
    have zre : s₂ < z.re := by linarith [hz.1]
    have fromGap (side : 0 < signedHeight sign z ∨ (j.val = 0 ∧ signedHeight sign z < 0)) :
        ‖(solvedDetermination G Tt sign j).background z i - D₀.background z i‖ ≤ Cg * |z.im| ^ (T - 1) := by
      have h := gaps sign j z hz side i hi 0 (Nat.zero_le _)
      rw [iteratedDeriv_zero, backgroundGap, vertical_line_eq] at h
      exact h
    rcases lt_trichotomy (signedHeight sign z) 0 with neg | zero | pos
    · rcases classify hz with ⟨-, pos'⟩ | ⟨j0, -, -, -, -⟩
      · exact absurd pos' (not_lt.mpr neg.le)
      · exact fromGap (Or.inr ⟨by rw [j0]; exact fb0, neg⟩)
    · rcases classify hz with ⟨-, pos'⟩ | ⟨j0, -, -, -, -⟩
      · exact absurd pos' (by rw [zero]; exact lt_irrefl 0)
      · subst j0
        have im0 : z.im = 0 := by
          have h := abs_signedHeight sign z
          rw [zero, abs_zero] at h
          exact abs_eq_zero.mp h.symm
        have real : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [im0])
        rw [real, axisZero sign zre i, sub_self, norm_zero]
        positivity
    · exact fromGap (Or.inl pos)
  have posUsable : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign → 0 < signedHeight sign z → z ∈ usablePacketBand Tt sign j := by
    intro sign j z hz pos
    rcases classify hz with ⟨usable, -⟩ | ⟨-, nonpos, -, -, -⟩
    · exact usable
    · exact absurd pos (not_lt.mpr nonpos)
  have negFlip : ∀ sign j z, z ∈ heightRegion (nestLow Tt.geometry (fun _ => σ) (firstSlack G₂ σ) sign j)
      (Tt.geometry.room sign j).side (s₂ + η) sign → signedHeight sign z < 0 →
      j = S.context.firstBand ∧ z ∈ usablePacketBand Tt (!sign) j ∧
        z ∈ (solvedDetermination G Tt sign j).domain ∧
        ∀ s₁ s₃ : Bool, G.old Tt.path.freeLog s₁ S.context.firstBand =
          G.old Tt.path.freeLog s₃ S.context.firstBand := by
    intro sign j z hz neg
    have zre : s₂ < z.re := by linarith [hz.1]
    rcases classify hz with ⟨-, pos⟩ | ⟨j0, -, room, small, -⟩
    · exact absurd pos (not_lt.mpr neg.le)
    subst j0
    have short : -signedHeight sign z ≤ (Tt.geometry.room (!sign) S.context.firstBand).side z.re := by
      have e := neg_le_abs (signedHeight sign z)
      rw [abs_signedHeight] at e
      linarith [shortOf (!sign) (show s₂ + η / 2 < z.re by linarith [hz.1])]
    have flipHeight : signedHeight (!sign) z = -signedHeight sign z := by
      cases sign <;> simp [signedHeight, lateralSign]
    have usable' : z ∈ usablePacketBand Tt (!sign) S.context.firstBand :=
      ⟨(mem_iInter.mp room (!sign)).2.1, by rw [flipHeight]; exact short⟩
    have upward' : 0 < signedHeight (!sign) z := by rw [flipHeight]; linarith
    exact ⟨rfl, usable', (mem_iInter.mp room sign).1,
      ((up (!sign) S.context.firstBand z zre usable' upward').2.1 fb0).2.1⟩
  refine ⟨σ, σPos, σCont, σEq, ?_, fun sign j z hz => ?_, closeRegion, posUsable, negFlip⟩
  swap
  · have zre : s₂ < z.re := by linarith [hz.1]
    rcases classify hz with ⟨usable, pos⟩ | ⟨j0, -, -, -, segment⟩
    · exact Or.inl ⟨zre, usable, pos⟩
    · exact Or.inr ⟨j0, zre, segment⟩
  exact levels (P := Tt.path) (c := c) (D₀ := D₀) (G := Tt.geometry) (G₂ := G₂) hK hK₂ hε hq
    whole pathStart dominance lower₂ commonG common₂ det₂ weight₂ power₂ join₂ nested large₂ (s₁ := s₂ + η)
    (by linarith) (fun u hu => small u (by linarith)) (fun u hu => rates u (by linarith))
    (fun u hu => refs u (by linarith)) σPos σCont σSize (solvedDetermination G Tt) inside gaps logsAll hA
    (fun u hu => rows u (by linarith))

end SheetGraph

end Hilbert16.CleanRoom
