import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DependentColumnJets
import Hilbert16.CleanRoom.Calculus.FreeColumnJets
import Hilbert16.CleanRoom.Calculus.PreparedNativeExceptionalRates
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Calculus.PreparedReferenceFloor
import Hilbert16.CleanRoom.Calculus.PreparedReferenceTail
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.StripTrialBackground
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialRealColumn
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.PackageProofs.PathEstimates.Construction.RealCalc
/-! # Path estimates of a trial on a tuned free path

A trial of a chart runs over a free path of a controlled family with another real background. The
marks of its free nodes are those of the path and its dependent nodes carry no mark. Beyond a common
numerical threshold its real columns, its finite jets and, for tuned caps, its entering costs give
the estimates which the contour construction reads.
Source: `02-flags.tex:289–336,352–407,409–552,793–835`; `04-calculus.tex:46–77,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.PackageProofs.PathEstimates
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- A path which runs over the free path of a member with bounded finite jets of its own real
background and without marks on its dependent nodes.
Source: `02-flags.tex:289–336,338–364`; `04-calculus.tex:46–57,795–812`. -/
structure RunsOver (old : FreePath F) (M : ℝ) (J : ℕ) (Q : FreePath F) : Prop where
  free : Q.freeLog = old.freeLog
  start : Q.start = old.start
  anchor : Q.anchor = old.anchor
  marks : ∀ l, Q.uncappedAnchor (F.freeNode l) = old.uncappedAnchor (F.freeNode l)
  dependent : ∀ i, i ∉ range F.freeNode → Q.uncappedAnchor i = none
  real : ∀ l, Q.referenceLog (F.freeNode l) = old.referenceLog (F.freeNode l)
  value : ∀ t i, |Q.referenceBackground t i| ≤ M ∧ |deriv (fun u => Q.referenceBackground u i) t| ≤ M
  jets : ∀ t i r, 1 ≤ r → r ≤ J → |iteratedDeriv r (fun u => Q.referenceBackground u i) t| ≤ M

/-- The part of these data which one real column reads. The dependent nodes may carry any marks.
Source: `02-flags.tex:289–336,338–364`; `04-calculus.tex:46–57,795–812`. -/
structure RunsAt (old : FreePath F) (M : ℝ) (Q : FreePath F) (t : ℝ) : Prop where
  free : Q.freeLog = old.freeLog
  start : Q.start = old.start
  anchor : Q.anchor = old.anchor
  marks : ∀ l, Q.uncappedAnchor (F.freeNode l) = old.uncappedAnchor (F.freeNode l)
  value : ∀ i, |Q.referenceBackground t i| ≤ M ∧ |deriv (fun u => Q.referenceBackground u i) t| ≤ M

/-- A path which runs over the free path of a member, with bounded finite jets of its own real background
beyond a start. Nothing is asked of the background at earlier columns.
Source: `02-flags.tex:289–336,338–364`; `04-calculus.tex:36–57,795–812`. -/
structure RunsBeyond (old : FreePath F) (M : ℝ) (J : ℕ) (Q : FreePath F) (s : ℝ) : Prop where
  free : Q.freeLog = old.freeLog
  start : Q.start = old.start
  anchor : Q.anchor = old.anchor
  marks : ∀ l, Q.uncappedAnchor (F.freeNode l) = old.uncappedAnchor (F.freeNode l)
  dependent : ∀ i, i ∉ range F.freeNode → Q.uncappedAnchor i = none
  real : ∀ l, Q.referenceLog (F.freeNode l) = old.referenceLog (F.freeNode l)
  value : ∀ t, s < t → ∀ i, |Q.referenceBackground t i| ≤ M ∧ |deriv (fun u => Q.referenceBackground u i) t| ≤ M
  jets : ∀ t, s < t → ∀ i r, 1 ≤ r → r ≤ J → |iteratedDeriv r (fun u => Q.referenceBackground u i) t| ≤ M

theorem RunsOver.beyond {old Q : FreePath F} {M : ℝ} {J : ℕ} (h : RunsOver old M J Q) (s : ℝ) :
    RunsBeyond old M J Q s :=
  ⟨h.free, h.start, h.anchor, h.marks, h.dependent, h.real, fun t _ => h.value t, fun t _ => h.jets t⟩

theorem RunsBeyond.at {old Q : FreePath F} {M : ℝ} {J : ℕ} {s : ℝ} (h : RunsBeyond old M J Q s) {t : ℝ}
    (past : s < t) : RunsAt old M Q t :=
  ⟨h.free, h.start, h.anchor, h.marks, h.value t past⟩

theorem RunsBeyond.tuned {old Q : FreePath F} {M : ℝ} {J : ℕ} {s : ℝ} (h : RunsBeyond old M J Q s)
    (t : TunedFreeRules old) : TunedFreeRules Q := t.of_same_free h.free h.anchor h.marks h.real

theorem RunsOver.at {old Q : FreePath F} {M : ℝ} {J : ℕ} (h : RunsOver old M J Q) (t : ℝ) : RunsAt old M Q t :=
  ⟨h.free, h.start, h.anchor, h.marks, h.value t⟩

theorem RunsOver.tuned {old Q : FreePath F} {M : ℝ} {J : ℕ} (h : RunsOver old M J Q) (t : TunedFreeRules old) :
    TunedFreeRules Q := t.of_same_free h.free h.anchor h.marks h.real

/-- The real column of a path which runs over a member of a family with a given common bound and polylog exponent, at
every column beyond a common threshold; the constants of the column are fixed by the bounds before the family.
Source: `02-flags.tex:366–387,409–505,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_runsAt_column_uniform (anchors : PacketRegimeWitness C) {M : ℝ} (hM : 0 < M) (common : ℝ)
    (polylog : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ common ≤ K ∧ polylog ≤ p ∧
      ∀ {n : ℕ} {b : Space n} {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι),
      2 ≤ R.jetOrder → A.commonBound ≤ common → A.polylogBound ≤ polylog →
      ∀ floor : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ Q : FreePath F, RunsAt (A.test a).path M Q t → TrialColumn Q t floor K p := by
  classical
  obtain ⟨K, p, K1, KA, pA, columnsAll⟩ := controlledFamily_trialColumn_uniform (F := F) anchors hM common polylog
  refine ⟨K, p, K1, KA, pA, fun {n b R ι} A order commonLe polylogLe floor => ?_⟩
  have columns := columnsAll A order commonLe polylogLe
  have rows (i : Fin m) : ∃ x : ℝ, i ∉ range F.freeNode → ∃ c : Fin m, LeadingChild F i c ∧
      ∀ (P : FreePath F) (t : ℝ), P.start < t → ReferenceTailBounds P i t x →
        |P.referenceBackground t i| ≤ M → |deriv (fun u => P.referenceBackground u i) t| ≤ M →
          P.rate i t ≤ 3 * F.coefficient i c * (P.scale c t * P.rate c t) / 2 := by
    by_cases free : i ∈ range F.freeNode
    · exact ⟨0, fun h => absurd free h⟩
    · obtain ⟨c, later, positive, previous⟩ := F.leading i free
      have child : LeadingChild F i c := ⟨free, later, positive, previous⟩
      obtain ⟨x, serve⟩ := dependentRow_of_referenceTailBounds child hM one_pos
      exact ⟨x, fun _ => ⟨c, child, fun P t started tail bg dbg => (serve P t started tail bg dbg).2.2.2⟩⟩
  choose cut rows using rows
  let T := max floor (max 2 (2 * ∑ i, |cut i|))
  obtain ⟨H, common, serve⟩ := columns T
  refine ⟨H, common, fun a t late ready Q over => ?_⟩
  let old := (A.test a).path
  let P := FreePath.withReferenceBackground old Q.referenceBackground Q.referenceBackground_smooth
  have started : old.start < t := (A.test a).path_backstep.trans_lt late
  have startedQ : Q.start < t := over.start ▸ started
  have column : TrialColumn P t T K p := serve a t late ready Q.referenceBackground Q.referenceBackground_smooth
    (fun l => over.value l)
  have germ (i : Fin m) : Q.referenceLog i =ᶠ[𝓝 t] P.referenceLog i := by
    filter_upwards [Ioi_mem_nhds started, Ioi_mem_nhds startedQ] with u hp hq
    exact FreePath.referenceLog_eq_of_commonRay Q P over.free rfl hq hp i
  have rateGerm (i : Fin m) : Q.rate i =ᶠ[𝓝 t] P.rate i := by
    filter_upwards [(germ i).eventually_nhds] with v same
    exact Filter.EventuallyEq.deriv_eq same
  have f (i : Fin m) : Q.referenceLog i t = P.referenceLog i t := (germ i).eq_of_nhds
  have r (i : Fin m) : Q.rate i t = P.rate i t := (rateGerm i).eq_of_nhds
  have d (i : Fin m) : deriv (Q.rate i) t = deriv (P.rate i) t := (rateGerm i).deriv_eq
  have s (i : Fin m) : Q.scale i t = P.scale i t := congrArg Real.exp (f i)
  have le : floor ≤ T := le_max_left _ _
  have two : 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have sum : 2 * ∑ i, |cut i| ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have own (i : Fin m) : cut i ≤ ∑ j, |cut j| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |cut j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have tail (i : Fin m) : ReferenceTailBounds Q i t (cut i) := by
    have total : 0 ≤ ∑ j, |cut j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have o := own i
    refine ⟨fun l _ => ?_, fun l j _ ord => ?_⟩
    · rw [f, r]
      have v := column.column.value l
      have w := column.speed l
      constructor <;> linarith only [v, w, sum, o, total]
    · rw [f, f, r, r]
      have v := column.column.gap l j ord
      have w := column.gap_lower l j ord
      constructor <;> linarith only [v, w, sum, o, total]
  exact {
    column := {
      free := {
        started := startedQ
        value := fun l => by rw [f]; exact le.trans (column.column.free.value l)
        gap := fun l l' o => by rw [f, f]; exact le.trans (column.column.free.gap l l' o)
        rate := fun l => by rw [f, r]; exact column.column.free.rate l
        order := fun l l' o => by rw [r, r]; exact column.column.free.order l l' o
        curve := fun l => by rw [d, r]; exact column.column.free.curve l
        gapJets := fun l l' step => by
          have h := column.column.free.gapJets l l' step
          simp only [f, r, d]
          exact h }
      value := fun i => by rw [f]; exact le.trans (column.column.value i)
      gap := fun i j o => by rw [f, f]; exact le.trans (column.column.gap i j o)
      rate := fun i => by rw [f, r]; exact column.column.rate i
      order := fun i j o => by rw [r, r]; exact column.column.order i j o
      lead := fun i c child => by rw [f, s]; exact column.column.lead i c child
      adjacent := fun i j step => by
        have h := column.column.adjacent i j step
        simpa only [PreparedAdjacentGapScale, f, r, s] using h }
    speed := fun i => by rw [r]; exact le.trans (column.speed i)
    rate_upper := fun i => by rw [f, r]; exact column.rate_upper i
    gap_lower := fun i j o => by rw [f, f, r, r]; exact column.gap_lower i j o
    gap_upper := fun i j o => by rw [f, f, r, r]; exact column.gap_upper i j o
    adjacent_speed := fun i h => by rw [f, f, r, r]; exact column.adjacent_speed i h
    source := fun i j step => by
      by_cases free : i ∈ range F.freeNode
      · rcases column.source i j step with ⟨dep, _⟩ | both | ⟨x, mark, positive, low, high⟩
        · exact absurd free dep
        · exact Or.inr (Or.inl both)
        · refine Or.inr (Or.inr ⟨x, ?_, positive, ?_, ?_⟩)
          · obtain ⟨l, rfl⟩ := free
            exact (over.marks l).trans mark
          · rw [r, over.anchor]; exact low
          · rw [r, f, over.anchor]; exact high
      · obtain ⟨c, child, row⟩ := rows i free
        refine Or.inl ⟨free, c, ?_, child, row Q t startedQ (tail i) (over.value i).1 (over.value i).2⟩
        have := Fin.lt_def.mp child.2.1
        exact Fin.le_def.mpr (by omega) }

/-- The real column of a path which runs over a member, at every column beyond a common threshold.
Source: `02-flags.tex:366–387,409–505,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_runsAt_column (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) {M : ℝ} (hM : 0 < M) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ A.commonBound ≤ K ∧ A.polylogBound ≤ p ∧
      ∀ floor : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ Q : FreePath F, RunsAt (A.test a).path M Q t → TrialColumn Q t floor K p := by
  obtain ⟨K, p, K1, KA, pA, columns⟩ :=
    controlledFamily_runsAt_column_uniform (F := F) anchors hM A.commonBound A.polylogBound
  exact ⟨K, p, K1, KA, pA, columns A order le_rfl le_rfl⟩

/-- The real column of a path which runs over a member, at every column beyond a common threshold.
Source: `02-flags.tex:366–387,409–505,793–835`; `04-calculus.tex:46–77,795–812`. -/
theorem controlledFamily_runsOver_column (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) {M : ℝ} (hM : 0 < M) (J : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ A.commonBound ≤ K ∧ A.polylogBound ≤ p ∧
      ∀ floor : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ a t, (A.test a).workingAnchor - R.backstep < t → H.Ready (A.test a).path t →
        ∀ Q : FreePath F, RunsOver (A.test a).path M J Q → TrialColumn Q t floor K p := by
  obtain ⟨K, p, K1, KA, pA, columns⟩ := controlledFamily_runsAt_column anchors A order hM
  refine ⟨K, p, K1, KA, pA, fun floor => ?_⟩
  obtain ⟨H, common, serve⟩ := columns floor
  exact ⟨H, common, fun a t late ready Q over => serve a t late ready Q (over.at t)⟩

#print axioms controlledFamily_runsAt_column_uniform
#print axioms controlledFamily_runsAt_column
#print axioms controlledFamily_runsOver_column

end Hilbert16.CleanRoom
