import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.PreparedFreeClockOrder
import Hilbert16.CleanRoom.Calculus.PreparedNativeFamilyEstimates
import Hilbert16.CleanRoom.Calculus.PreparedStageGlobalPaths
import Hilbert16.CleanRoom.Calculus.PrescribedFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
/-! # Free paths of the explicit construction

The explicit free logarithms follow their rules at every complex argument, with small tunings, from a column before the
worked domain on. Their path estimates hold at every order, with constants and thresholds which are chosen for each
order. So later finite requests with more derivatives run over the same free path.
Source: `02-flags.tex:288–407,429–552,793–835`; `03-separation.tex:91–112`; `04-calculus.tex:46–77`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n₀ n₁ k : ℕ} {F : FlagSignature m k} {b₀ : Space n₀} {b₁ : Space n₁}
  {C₀ : PacketCore Tag F n₀ b₀} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

namespace ExplicitPath

variable {P Q : FreePath F} {cut cut' : ℝ}

/-- A path with the free logarithms, the anchor and the marks of a selected explicit path.
Source: `02-flags.tex:288–336,429–487`. -/
theorem of_flagPaths {S : FlagSequence F} {B : ℝ} (X : ExplicitFlagPaths S B) (q : ℕ)
    (free : P.freeLog = (X.path q).freeLog) (anchor : P.anchor = (X.path q).anchor)
    (marks : P.uncappedAnchor = (X.path q).uncappedAnchor)
    (rules : ∀ l, GlobalFreeNodeRule S (X.subsequence q) (X.path q) B (X.tuning q) l) (small : ∀ l, F.SmallTuning (X.tuning q l))
    (start : P.start < P.anchor - B) (column : P.anchor - B ≤ cut) : ExplicitPath P cut :=
  have rules' (l : Fin k) : GlobalFreeNodeRule S (X.subsequence q) P B (X.tuning q) l :=
    ExplicitFlagPaths.globalRule_of_matching_freeData X q P l (rules l) free anchor marks start
  ⟨S, X.subsequence q, B, X.tuning q, rules', small,
    fun i dependent => by rw [marks]; exact X.dependent_uncapped q i dependent,
    fun l u after forward =>
      FreePath.monotoneOn_freeReferenceLog P ⟨S, X.subsequence q, B, X.tuning q, rules'⟩ l start after forward,
    column⟩

/-- The free rules pass to a path with the same free logarithms, anchor and marks whose free scales agree at the column. -/
private theorem globalRule_of_columnScale {S : FlagSequence F} {q : ℕ} {B : ℝ} {η : Fin k → ℝ} {l : Fin k}
    (global : GlobalFreeNodeRule S q P B η l) (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (mark : ∀ r, Q.uncappedAnchor (F.freeNode r) = P.uncappedAnchor (F.freeNode r))
    (scale : ∀ c : Fin k, Q.scale (F.freeNode c) (P.anchor - B) = P.scale (F.freeNode c) (P.anchor - B)) :
    GlobalFreeNodeRule S q Q B η l := by
  simpa only [GlobalFreeNodeRule, free, mark, anchor, scale] using global

/-- Another path over the same free logarithms, with the same anchor and marks, which starts no later, follows the rules
down to the same cut when the first path starts before the cut. After the start of the first path the free reference
logarithms of the two paths agree, and by continuity at that start; the column is raised to that start when it lies
before it, where the free reference logarithms increase. Source: `02-flags.tex:286–336`. -/
theorem of_same (h : ExplicitPath P cut) (free : Q.freeLog = P.freeLog) (anchor : Q.anchor = P.anchor)
    (marks : Q.uncappedAnchor = P.uncappedAnchor) (start : Q.start ≤ P.start) (started : P.start ≤ cut) :
    ExplicitPath Q cut := by
  obtain ⟨S, q, B, tuning, rules, small, dependent, low, column⟩ := h
  have rising (l : Fin k) : MonotoneOn (P.referenceLog (F.freeNode l)) (Ioi P.start) :=
    FreePath.monotoneOn_freeReferenceLog P ⟨S, q, B, tuning, rules⟩ l
  have limit (R : FreePath F) (l : Fin k) : Tendsto (R.referenceLog (F.freeNode l)) (𝓝[>] P.start)
      (𝓝 (R.referenceLog (F.freeNode l) P.start)) :=
    ((R.referenceLog_smooth _).continuous.tendsto P.start).mono_left nhdsWithin_le_nhds
  have far (l : Fin k) (w : ℝ) (past : P.start < w) :
      Q.referenceLog (F.freeNode l) w = P.referenceLog (F.freeNode l) w := by
    rw [Q.free_agreement l w (start.trans_lt past), P.free_agreement l w past, free]
  have agree (l : Fin k) (u : ℝ) (after : P.start ≤ u) :
      Q.referenceLog (F.freeNode l) u = P.referenceLog (F.freeNode l) u := by
    rcases after.eq_or_lt with same | later
    · subst same
      exact tendsto_nhds_unique ((limit Q l).congr'
        (eventually_nhdsWithin_of_forall (s := Ioi P.start) fun w hw => far l w hw)) (limit P l)
    · exact far l u later
  have fromStart (l : Fin k) (u : ℝ) (after : P.start ≤ u) :
      P.referenceLog (F.freeNode l) P.start ≤ P.referenceLog (F.freeNode l) u := by
    rcases after.eq_or_lt with same | later
    · subst same
      exact le_rfl
    refine le_of_tendsto (limit P l) ?_
    filter_upwards [Ioo_mem_nhdsGT later] with w hw
    exact rising l hw.1 later hw.2.le
  obtain ⟨c, hc⟩ : ∃ c, c = max (P.anchor - B) P.start := ⟨_, rfl⟩
  have startC : P.start ≤ c := by
    rw [hc]
    exact le_max_right _ _
  have raised (l : Fin k) : P.referenceLog (F.freeNode l) (P.anchor - B) ≤ P.referenceLog (F.freeNode l) c := by
    rcases le_total (P.anchor - B) P.start with before | after
    · rw [hc, max_eq_right before]
      refine ge_of_tendsto (limit P l) ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact low l w hw (before.trans hw.le)
    · exact le_of_eq (by rw [hc, max_eq_left after])
  have moved : P.anchor - (P.anchor - c) = c := sub_sub_cancel _ _
  refine ⟨S, q, P.anchor - c, tuning, fun l => globalRule_of_columnScale
      (GlobalFreeNodeRule.raiseColumn (rules l) fun r => by rw [moved]; exact raised r) free anchor
      (fun r => congrFun marks _) (fun r => by unfold FreePath.scale; rw [moved, agree r c startC]), small,
    fun i notFree => (congrFun marks i).trans (dependent i notFree), fun l u _ forward => ?_, ?_⟩
  · rw [anchor, moved] at forward
    rw [anchor, moved, agree l c startC, agree l u (startC.trans forward)]
    rcases startC.eq_or_lt with same | after
    · rw [← same] at forward ⊢
      exact fromStart l u forward
    · exact rising l after (after.trans_le forward) forward
  · rw [anchor, moved, hc]
    exact max_le column started

theorem tuned (h : ExplicitPath P cut) : TunedFreeRules P := by
  obtain ⟨S, q, B, tuning, rules, small, _⟩ := h
  exact ⟨S, q, B, tuning, rules, fun l => (small l).le_one⟩

/-- An explicit path follows the explicit rules down to its cut: the two are one notion. -/
theorem rulesTo (h : ExplicitPath P cut) : ExplicitRulesTo P cut := h

/-- Only the free nodes carry marks. -/
theorem free_marks (h : ExplicitPath P cut) : freeMarks P = P.uncappedAnchor := by
  obtain ⟨_, _, _, _, _, _, marks, _⟩ := h
  funext i
  unfold freeMarks
  split_ifs with free
  · rfl
  · exact (marks i free).symm

/-- A path following the rules with small tunings is explicit from a later column on. The comparison of a positive tuning
with a scale of the path holds at all late columns, because the scales diverge along the path.
Source: `02-flags.tex:305–336,793–835`. -/
theorem of_tuned (h : ∃ (S : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
      (∀ l, GlobalFreeNodeRule S q P B tuning l) ∧ ∀ l, F.SmallTuning (tuning l)) (marks : ∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none)
    (diverges : ∀ j, Tendsto (P.referenceLog j) atTop atTop) : ∃ cut, ExplicitPath P cut := by
  obtain ⟨S, q, B, tuning, rules, small⟩ := h
  have paid (l c : Fin k) (positive : 0 < tuning l) :
      ∀ᶠ u in atTop, Real.rpow (P.scale (F.freeNode c) u) (-(1 / 4 : ℝ)) ≤ tuning l := by
    have zero : Tendsto (fun u => Real.rpow (P.scale (F.freeNode c) u) (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp (Real.tendsto_exp_atTop.comp (diverges _))
    exact (zero.eventually (Iio_mem_nhds positive)).mono fun u hu => le_of_lt hu
  have all : ∀ᶠ u in atTop, ∀ l c : Fin k, 0 < tuning l →
      Real.rpow (P.scale (F.freeNode c) u) (-(1 / 4 : ℝ)) ≤ tuning l := by
    refine eventually_all.mpr fun l => eventually_all.mpr fun c => ?_
    by_cases positive : 0 < tuning l
    · exact (paid l c positive).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h positive
  obtain ⟨u, late, past⟩ := (all.and (eventually_gt_atTop P.start)).exists
  have column : P.anchor - (P.anchor - u) = u := by ring
  refine ⟨u, S, q, P.anchor - u, tuning, fun l => ?_, small, marks, fun l v after forward => ?_, column.le⟩
  rcases rules l with last | ⟨next, order, free | ⟨d, child, owner, positive, gap, _, unmarked, cap⟩⟩ | chain
  · exact Or.inl last
  · exact Or.inr (Or.inl ⟨next, order, Or.inl free⟩)
  · exact Or.inr (Or.inl ⟨next, order, Or.inr ⟨d, child, owner, positive, gap,
      by rw [column]; exact late l child positive, unmarked, cap⟩⟩)
  · exact Or.inr (Or.inr chain)
  · rw [column] at forward ⊢
    exact FreePath.monotoneOn_freeReferenceLog P ⟨S, q, B, tuning, rules⟩ l past after forward

end ExplicitPath

/-- A path which follows the explicit rules down to a cut follows them from a column after its start at every later
point after the start: the rules move their column to that point, where the free scales are at least those at the old
column. So the native jets, which read the rules at a column after the start, run at every such point.
Source: `02-flags.tex:286–336`. -/
theorem _root_.Hilbert16.Blueprint.ExplicitRulesTo.pathFrom {P : FreePath F} {cut : ℝ} (h : ExplicitRulesTo P cut)
    {u : ℝ} (after : P.start < u) (late : cut ≤ u) :
    ∃ (S : FlagSequence F) (q : ℕ) (B : ℝ) (tuning : Fin k → ℝ),
      (∀ l, GlobalFreeNodeRule S q P B tuning l) ∧ (∀ l, tuning l ≤ 1) ∧
        (∀ i, i ∉ range F.freeNode → P.uncappedAnchor i = none) ∧ P.start < P.anchor - B ∧ P.anchor - B ≤ u := by
  obtain ⟨S, q, B, tuning, rules, small, marks, low, column⟩ := h
  have moved : P.anchor - (P.anchor - u) = u := sub_sub_cancel _ _
  refine ⟨S, q, P.anchor - u, tuning, fun l => ?_, fun l => (small l).le_one, marks, by rw [moved]; exact after,
    moved.le⟩
  rcases rules l with last | ⟨next, order, free | ⟨d, child, owner, positive, gap, cap, unmarked, rest⟩⟩ | chain
  · exact Or.inl last
  · exact Or.inr (Or.inl ⟨next, order, Or.inl free⟩)
  · refine Or.inr (Or.inl ⟨next, order, Or.inr ⟨d, child, owner, positive, gap, ?_, unmarked, rest⟩⟩)
    have positiveScale : 0 < P.scale (F.freeNode child) (P.anchor - B) := by
      unfold FreePath.scale
      exact Real.exp_pos _
    have scale : P.scale (F.freeNode child) (P.anchor - B) ≤ P.scale (F.freeNode child) (P.anchor - (P.anchor - u)) := by
      unfold FreePath.scale
      rw [moved]
      exact Real.exp_le_exp.mpr (low child u after (column.trans late))
    exact (Real.rpow_le_rpow_of_nonpos positiveScale scale (by norm_num)).trans cap
  · exact Or.inr (Or.inr chain)

/-- Explicit free paths have the path estimates of every order.
Source: `02-flags.tex:338–407,429–552,793–835`; `04-calculus.tex:46–57`. -/
theorem StripEstimates.of_explicit (anchors : PacketRegimeWitness C₀) (A : ControlledPacketTests F b₁ R₁ ι)
    (explicit : ∀ a, ExplicitPath (A.test a).path ((A.test a).workingAnchor - R₁.backstep)) (N : ℕ) {width : ℝ}
    (positive : 0 < width) : StripEstimates A N width := by
  intro M hM
  obtain ⟨H, clock, K, power, error, exceptional, common, kPositive, estimates⟩ :=
    controlledFamily_rulesToPathEstimates anchors A hM positive N
  refine ⟨H, clock, K, power, error, exceptional, common, kPositive, ?_⟩
  intro a Q D start over marks whole domain analytic bounded real late past ready
  have markEq : Q.uncappedAnchor = (A.test a).path.uncappedAnchor := marks.trans (explicit a).free_marks
  obtain ⟨S, q, B, tuning, rules, small, marks', low, column⟩ :=
    (explicit a).of_same over.free over.anchor markEq over.start.le (A.test a).path_backstep
  exact estimates a Q D start over.free over.start over.anchor markEq over.real whole domain analytic
    (fun u => Eventually.of_forall fun t i => real t i) over.value bounded S q B tuning rules
    (fun l => (small l).le_one) marks' low
    (over.start.le.trans ((A.test a).path_backstep.trans late)) (column.trans late) past late ready

#print axioms ExplicitPath.tuned
#print axioms ExplicitPath.free_marks
#print axioms ExplicitPath.of_tuned
#print axioms ExplicitPath.rulesTo
#print axioms ExplicitPath.of_same
#print axioms ExplicitRulesTo.pathFrom
#print axioms StripEstimates.of_explicit

end Hilbert16.CleanRoom
