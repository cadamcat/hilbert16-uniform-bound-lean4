import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.FirstBandDepth
import Hilbert16.CleanRoom.Calculus.FirstBandTube
import Hilbert16.CleanRoom.Calculus.OrdinaryStripDrift
import Hilbert16.CleanRoom.Calculus.ProvisionalMember
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # A tube of the first band of a provisional test

The first room of a provisional test reaches below the real ray to a quarter of the good height of its wider geometry,
capped by the inverse rate, and above it beyond the good height. Its ordinary test lies on a strip with bounded values,
so it drifts linearly. Hence every point above a far column within these heights, within a quarter of the width of the
strip and within the depth of the real input up to the drift lies in the first band of both signs.
Source: `02-flags.tex:581–634`; `03-separation.tex:276–277`; `04-calculus.tex:46–52,675–687,905–922`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {c : ContourSettings m} {R : PacketRequest m n k b} {old : FreePath F} {rules : FollowsFreeRules old}
  {O : OrdinaryTest n b R.jetOrder} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g} {N : ℕ} {e M p₂ p₁ thin : ℝ}
  {error : VanishingModulus} {lower time : ℝ}

/-- The larger ordinary box of a request is bounded. -/
theorem exists_ordinaryBound {b : Space n} (O : OrdinaryRoom n b) : ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ O.larger, ‖y‖ ≤ B := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (O.larger_compact_closure.isBounded.subset subset_closure)
  exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩

/-- A bound of the norms on the larger ordinary box of a request. -/
def ordinaryBound {b : Space n} (O : OrdinaryRoom n b) : ℝ := Classical.choose (exists_ordinaryBound O)

theorem ordinaryBound_nonneg {b : Space n} (O : OrdinaryRoom n b) : 0 ≤ ordinaryBound O :=
  (Classical.choose_spec (exists_ordinaryBound O)).1

theorem norm_le_ordinaryBound {b : Space n} (O : OrdinaryRoom n b) : ∀ y ∈ O.larger, ‖y‖ ≤ ordinaryBound O :=
  (Classical.choose_spec (exists_ordinaryBound O)).2

namespace ProvisionalMember

/-- The ordinary strip of a provisional member has positive width: the real ray past the start lies in its rooms. -/
theorem thin_pos (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) {j : Fin m}
    (hj : j.val = 0) : 0 < thin := by
  have past : (Pm.wide.room true j).start < Pm.wide.commonStart + 1 := by
    rw [Pm.wide.common_start]
    linarith
  have h := Pm.thin_rooms true j ((Pm.wide.commonStart + 1 : ℝ) : ℂ) (Pm.wide.root_ray j hj true _ past)
  simpa using h

/-- A point above a far column within a quarter of the good height of the wider geometry, and within the inverse
rate, lies in the first room of the provisional test. -/
theorem first_room (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time) (sign : Bool)
    {j : Fin m} (hj : j.val = 0) {t v : ℝ} (late : Pm.wide.commonStart < t)
    (small : |v| < min ((Pm.wide.room sign j).good t / 4)
      (1 / max ((curvePath old rules g smooth).rate j t) (1 / Pm.wide.constant))) :
    (t : ℂ) + Complex.I * (v : ℂ) ∈ (Pm.test.geometry.room sign j).domain := by
  rw [test_geometry]
  have started : (Pm.cut.room sign j).start < t := by
    rw [Pm.cut.common_start, Pm.cut_start]
    exact late
  have height : signedHeight sign ((t : ℂ) + Complex.I * (v : ℂ)) = lateralSign sign * v := by
    simp [signedHeight]
  have absHeight : |signedHeight sign ((t : ℂ) + Complex.I * (v : ℂ))| = |v| := by
    rw [height, abs_mul]
    cases sign <;> simp [lateralSign]
  have re : ((t : ℂ) + Complex.I * (v : ℂ)).re = t := by simp
  refine ⟨by rw [re]; exact started, ?_, ?_⟩
  · rw [re, Pm.cut_lower sign j t, if_pos hj, Pm.wide_first sign j hj t late]
    have h := neg_abs_le (signedHeight sign ((t : ℂ) + Complex.I * (v : ℂ)))
    rw [absHeight] at h
    refine max_lt ?_ ?_
    · have := small.trans_le (min_le_left _ _)
      linarith
    · have := small.trans_le (min_le_right _ _)
      linarith
  · rw [re]
    have good : (Pm.cut.room sign j).good t = (Pm.wide.room sign j).good t := congrFun (Pm.cut_rooms sign j).1 t
    have ordered := (Pm.cut.room sign j).ordered t started
    have collar := (Pm.cut.room sign j).collar_positive t started
    have sideW := (Pm.cut.room sign j).side_positive t started
    have goodPos := ((Pm.cut.room sign j).collar_small t started).1
    have h := le_abs_self (signedHeight sign ((t : ℂ) + Complex.I * (v : ℂ)))
    rw [absHeight] at h
    have hv := small.trans_le (min_le_left _ _)
    rw [← good] at hv
    linarith [ordered.1, ordered.2.1, ordered.2.2]

end ProvisionalMember

namespace SheetGraph

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ} (G : SheetGraph X L weight)

/-- A point above a far column of a provisional test on a strip with bounded values, within the first rooms of both
signs, a quarter of the width and the depth of its real input up to the drift, lies in the first band of both signs.
Source: `03-separation.tex:276–277`; `04-calculus.tex:46–52,675–687,905–922`. -/
theorem firstBandRoom_of_provisional
    (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time)
    {width B : ℝ} (w0 : 0 < width) (strip : O.domain = interpolationStrip width)
    (bounded : ∀ z ∈ interpolationStrip width, ‖O.value z‖ ≤ B) {t v : ℝ} (late : Pm.wide.commonStart < t)
    (narrowV : |v| ≤ width / 4)
    (rooms : ∀ sign, |v| < min ((Pm.wide.room sign S.context.firstBand).good t / 4)
      (1 / max ((curvePath old rules g smooth).rate S.context.firstBand t) (1 / Pm.wide.constant)))
    (deep : |v| < G.firstBandDepth Pm.test.path.freeLog t (packetRealSourcePath Pm.test t) / max 1 (2 * B / width)) :
    (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pm.test := by
  have drift := OrdinaryTest.drift_of_strip O w0 strip bounded t v narrowV
  refine G.firstBandRoom_of_depth Pm.test (le_max_left _ _) ?_ ?_ (fun sign => ?_) deep
  · rw [Pm.test_ordinary]
    exact drift.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · rw [Pm.test_ordinary, strip]
    show |((t : ℂ) + Complex.I * (v : ℂ)).im| < width
    have : ((t : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
    rw [this]
    linarith
  · exact Pm.first_room sign S.context.firstBand_zero late (rooms sign)

/-- A point above a far column of a provisional test, within the first rooms of both signs, a quarter of the thin strip
of its ordinary test and the depth of its real input up to the drift on that strip, lies in the first band of both
signs. Source: `03-separation.tex:276–277`; `04-calculus.tex:46–52,675–687,905–922`. -/
theorem firstBandRoom_of_member
    (Pm : ProvisionalMember c R old rules O g smooth N e M p₂ p₁ thin error lower time)
    {B : ℝ} (bound : ∀ y ∈ R.ordinary.larger, ‖y‖ ≤ B) {t v : ℝ} (late : Pm.wide.commonStart < t)
    (narrowV : |v| ≤ thin / 4)
    (rooms : ∀ sign, |v| < min ((Pm.wide.room sign S.context.firstBand).good t / 4)
      (1 / max ((curvePath old rules g smooth).rate S.context.firstBand t) (1 / Pm.wide.constant)))
    (deep : |v| < G.firstBandDepth Pm.test.path.freeLog t (packetRealSourcePath Pm.test t) / max 1 (2 * B / thin)) :
    (t : ℂ) + Complex.I * (v : ℂ) ∈ G.firstBandRoom Pm.test := by
  have thin0 : 0 < thin := by
    have past : (Pm.wide.room true S.context.firstBand).start < t := by
      rw [Pm.wide.common_start]
      exact late
    have h := Pm.thin_rooms true S.context.firstBand (t : ℂ)
      (Pm.wide.root_ray _ S.context.firstBand_zero true t past)
    simpa using h
  have strip : ∀ z : ℂ, |z.im| < thin → z ∈ O.domain ∧ ‖O.value z‖ ≤ B := fun z hz =>
    ⟨(Pm.ordinary_range z hz).1, bound _ (Pm.ordinary_range z hz).2⟩
  have drift := OrdinaryTest.drift_of_bounded O thin0 strip t v narrowV
  refine G.firstBandRoom_of_depth Pm.test (le_max_left _ _) ?_ ?_
    (fun sign => Pm.first_room sign S.context.firstBand_zero late (rooms sign)) deep
  · rw [Pm.test_ordinary]
    exact drift.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
  · rw [Pm.test_ordinary]
    refine (strip _ ?_).1
    have : ((t : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
    rw [this]
    linarith

end SheetGraph

#print axioms ProvisionalMember.first_room
#print axioms SheetGraph.firstBandRoom_of_provisional
#print axioms SheetGraph.firstBandRoom_of_member
#print axioms ProvisionalMember.thin_pos
#print axioms norm_le_ordinaryBound

end Hilbert16.CleanRoom
