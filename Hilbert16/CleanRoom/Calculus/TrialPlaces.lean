import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.RootChartServed
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # The sizes of the bands at the points of the trials

A served trial runs over the free path of a member of the new family. At its point the rooms of the old test leave every collar of an
earlier band, and a point of the fringe of the new band lies in the fringe of the old one. The old exceptional constants are at most
one more than the new ones. When the two tests have the same logarithms at the point, the old size of the band is at most one more
than the new one, and the defects are the same.
Source: `02-flags.tex:581–634,793–805`; `03-separation.tex:91–172`; `04-calculus.tex:46–77,95–127,223–241`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The inner edges of the collars lie below the lower contours of all later bands. Source: `02-flags.tex:581–634`. -/
theorem collar_edge_le {P : FreePath F} (G : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : G.commonStart < u) {p j : Fin m} (lt : p < j) :
    (G.room sign p).good u - (G.room sign p).collarWidth u ≤ (G.room sign j).lower u := by
  have step (e : ℕ) (he : p.val + e + 1 < m) : (G.room sign p).good u - (G.room sign p).collarWidth u ≤
      (G.room sign ⟨p.val + e, by omega⟩).good u - (G.room sign ⟨p.val + e, by omega⟩).collarWidth u := by
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      refine (ih (by omega)).trans ?_
      let i : Fin m := ⟨p.val + e, by omega⟩
      have hi : (G.room sign i).start < u := by rw [G.common_start]; exact hu
      have nested := G.contours_nested sign i (show i.val + 1 < m by change p.val + e + 1 < m; omega) u hu
      have order := (G.room sign i).ordered u hi
      have collar := (G.room sign i).collar_positive u hi
      have side := (G.room sign i).side_positive u hi
      change (G.room sign i).good u - (G.room sign i).collarWidth u ≤
        (G.room sign ⟨i.val + 1, _⟩).good u - (G.room sign ⟨i.val + 1, _⟩).collarWidth u
      linarith [order.2.1]
  have lt' := Fin.lt_def.mp lt
  rw [G.entering_boundary sign j (by omega) u hu]
  have h := step (j.val - 1 - p.val) (by have := j.isLt; omega)
  have e : (⟨p.val + (j.val - 1 - p.val), by have := j.isLt; omega⟩ : Fin m) = ⟨j.val - 1, by have := j.isLt; omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e] at h
  exact h

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

/-- The point of a trial lies in no earlier collar of the served test. Source: `03-separation.tex:114–147,174–205`. -/
theorem FrameServing.off_collars (S : FrameServing C mark power W X) (i : ι) :
    OffCollars (S.actual.test i).geometry (X.sign i) (X.band i) (X.point i) := by
  intro p lt inside
  have room := (X.usable i).1
  have start : (A.test i).geometry.commonStart < (X.point i).re := by
    rw [← (A.test i).geometry.common_start (X.sign i) (X.band i)]
    exact room.1
  have clear := S.clear i p ((collar_edge_le _ (X.sign i) start lt).trans_lt room.2.1)
  linarith [(abs_lt.mp inside.2).2]

/-- A trial point on the fringe of the new band is on the fringe of the served one. Source: `03-separation.tex:114–147`. -/
theorem FrameServing.fringe (S : FrameServing C mark power W X) (i : ι)
    (h : X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe) :
    X.point i ∈ ((S.actual.test i).geometry.room (X.sign i) (X.band i)).fringe := by
  have started : ((S.actual.test i).geometry.room (X.sign i) (X.band i)).start < (X.point i).re := (S.usable i).1.1
  exact ⟨(S.usable i).1, by linarith [S.clear i _ h.2.1, ((S.actual.test i).geometry.room (X.sign i) (X.band i)).collar_positive _ started],
    (S.usable i).2⟩

/-- The exceptional constants of the served test are at most one more than those of the member. Source: `02-flags.tex:793–805`. -/
theorem FrameServing.exceptional_le (S : FrameServing C mark power W X) (i : ι) (j : Fin m) :
    (S.actual.test i).path.enteringExceptional j ≤ (A.test i).path.enteringExceptional j + 1 := by
  classical
  have one (p : Fin m) : (S.actual.test i).path.exceptional p ≤ (A.test i).path.exceptional p + 1 := by
    have nonneg : 0 ≤ (A.test i).path.exceptional p := by
      unfold FreePath.exceptional
      split
      · exact zero_le_one
      · next x hx => exact Real.log_nonneg (by linarith [(A.test i).path.uncapped_positive p x hx])
    have marks : (S.actual.test i).path.uncappedAnchor p = freeMarks (A.test i).path p := congrFun (S.marks i) p
    by_cases free : p ∈ range F.freeNode
    · have same : (S.actual.test i).path.exceptional p = (A.test i).path.exceptional p := by
        unfold FreePath.exceptional
        rw [marks, freeMarks, ite_eq_left free]
      linarith
    · have same : (S.actual.test i).path.exceptional p = 1 := by
        unfold FreePath.exceptional
        rw [marks, freeMarks, ite_eq_right free]
      linarith
  unfold FreePath.enteringExceptional
  split
  · exact one _
  · linarith

/-- A common threshold holds for the member and for the served test at the column of the trial. -/
theorem FrameServing.ready_iff (S : FrameServing C mark power W X) {late : RateThreshold m} (common : CommonFar S.actual late) (i : ι) :
    late.Ready (S.actual.test i).path (X.point i).re ↔ late.Ready (A.test i).path (X.point i).re := by
  have same (e) (he : e ∈ late.comparisons) := (common e he).eval_congr (P := (A.test i).path) (Q := (S.actual.test i).path)
    (u := (X.point i).re) fun l => ⟨S.logarithm_eq i l, S.rate_eq i l⟩
  exact ⟨fun h e he => (h e he).trans_eq (same e he), fun h e he => (h e he).trans_eq (same e he).symm⟩

/-- The point of a trial in the admitted region of the served test. Source: `03-separation.tex:91–119`. -/
theorem FrameServing.admitted (S : FrameServing C mark power W X) {late : RateThreshold m} (common : CommonFar S.actual late) (i : ι)
    (ready : late.Ready (A.test i).path (X.point i).re) :
    X.point i ∈ (S.actual.test i).admittedRegion late (X.sign i) (X.band i) .band := by
  have target := S.target_of_ready common i ready
  exact ⟨S.usable i, target.1, target.2.2⟩

/-- With the same logarithms at the point the served size of the band is at most one more than the new one.
Source: `03-separation.tex:149–172`; `04-calculus.tex:46–57,95–127`. -/
theorem FrameServing.ownSize_le (S : FrameServing C mark power W X) (i : ι)
    (same : ((S.actual.test i).geometry.determination (X.sign i) (X.band i)).logarithm (X.band i) (X.point i) =
      ((A.test i).geometry.determination (X.sign i) (X.band i)).logarithm (X.band i) (X.point i)) :
    ownSize (S.actual.test i) (X.sign i) (X.band i) (X.point i) ≤ ownSize (A.test i) (X.sign i) (X.band i) (X.point i) + 1 := by
  classical
  have scale : ((S.actual.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i) =
      ((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i) := congrArg Complex.exp same
  by_cases h : X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe
  · rw [ownSize_fringe _ (S.fringe i h), ownSize_fringe _ h, scale]
    linarith
  · have value : ownSize (A.test i) (X.sign i) (X.band i) (X.point i) =
        (((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re +
          (A.test i).path.enteringExceptional (X.band i) := by rw [ownSize, ite_eq_right h]
    rw [value, ownSize, scale]
    have le := S.exceptional_le i (X.band i)
    have pos := enteringExceptional_nonneg (S.actual.test i).path (X.band i)
    split_ifs <;> linarith

end Serving

#print axioms collar_edge_le
#print axioms FrameServing.off_collars
#print axioms FrameServing.exceptional_le
#print axioms FrameServing.ownSize_le

end Hilbert16.CleanRoom
