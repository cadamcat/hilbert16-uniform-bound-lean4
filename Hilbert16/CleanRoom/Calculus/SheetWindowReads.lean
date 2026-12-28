import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.NodeSizes
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TestComparison
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowServingReads
import Hilbert16.RequestRooms.AngularRooms
/-! # Band and fringe reads on the prepared trial family
Source: `02-flags.tex:389–404,581–634,793–805`;
`03-separation.tex:114–205`; `04-calculus.tex:46–77,95–127,795–855`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.ScaleLoss Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

section Serving

variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)} {order : ℕ}
  {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}

/-- The window serving keeps the tuned free path at its original anchor. -/
theorem WindowFrameServing.tuned (S : WindowFrameServing C mark power W X) (i : ι)
    (tuned : TunedFreeRules (A.test i).path) : TunedFreeRules (S.actual.test i).path :=
  tuned.of_freeMarks (S.free_log i) (S.anchor i) (S.marks i) (S.free_reference i)

/-- The point of a trial lies in no earlier collar of the served test. Source: `03-separation.tex:114–147,174–205`. -/
theorem WindowFrameServing.off_collars (S : WindowFrameServing C mark power W X) (i : ι) :
    OffCollars (S.actual.test i).geometry (X.sign i) (X.band i) (X.point i) := by
  intro p lt inside
  have room := (X.usable i).1
  have start : (A.test i).geometry.commonStart < (X.point i).re := by
    rw [← (A.test i).geometry.common_start (X.sign i) (X.band i)]
    exact room.1
  have clear := S.clear i p ((collar_edge_le _ (X.sign i) start lt).trans_lt room.2.1)
  linarith [(abs_lt.mp inside.2).2]

/-- A trial point on the fringe of the new band is on the fringe of the served one. Source: `03-separation.tex:114–147`. -/
theorem WindowFrameServing.fringe (S : WindowFrameServing C mark power W X) (i : ι)
    (h : X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe) :
    X.point i ∈ ((S.actual.test i).geometry.room (X.sign i) (X.band i)).fringe := by
  have started : ((S.actual.test i).geometry.room (X.sign i) (X.band i)).start < (X.point i).re := (S.usable i).1.1
  exact ⟨(S.usable i).1, by linarith [S.clear i _ h.2.1, ((S.actual.test i).geometry.room (X.sign i) (X.band i)).collar_positive _ started],
    (S.usable i).2⟩

/-- The exceptional constants of the served test are at most one more than those of the member. Source: `02-flags.tex:793–805`. -/
theorem WindowFrameServing.exceptional_le (S : WindowFrameServing C mark power W X) (i : ι) (j : Fin m) :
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

/-- The point of a trial in the admitted region of the served test. Source: `03-separation.tex:91–119`. -/
theorem WindowFrameServing.admitted (S : WindowFrameServing C mark power W X) {late : RateThreshold m} (common : CommonFar S.actual late) (i : ι)
    (ready : late.Ready (A.test i).path (X.point i).re) :
    X.point i ∈ (S.actual.test i).admittedRegion late (X.sign i) (X.band i) .band := by
  have target := S.target_of_ready common i ready
  exact ⟨S.usable i, target.1, target.2.2⟩

/-- With the same logarithms at the point the served size of the band is at most one more than the new one.
Source: `03-separation.tex:149–172`; `04-calculus.tex:46–57,95–127`. -/
theorem WindowFrameServing.ownSize_le (S : WindowFrameServing C mark power W X) (i : ι)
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

end Hilbert16.CleanRoom

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.Series
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}

section Serving

variable {Tag : Type} {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
  {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : WindowFrameTrials C near order A}

/-- A served test and its member have the same reference jets at the column of the trial. Source: `04-calculus.tex:46–77,795–803`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.shares (S : WindowFrameServing C mark power W X) (i : ι) :
    Shares (A.test i) (S.actual.test i) order (X.point i).re :=
  ⟨S.free_log i, S.logarithm_eq i, S.rate_eq i, fun l _ he => S.background_jets i l he⟩

variable (S : WindowFrameServing C mark power W X)

/-- A trial point on the fringe of its band lies below the side of the next band of the served test, off its earlier collars.
Source: `03-separation.tex:114–147`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.next (i : ι) (h : (X.band i).val + 1 < m)
    (hz : X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe) :
    X.point i ∈ ((S.actual.test i).geometry.room (X.sign i) ⟨(X.band i).val + 1, h⟩).belowSide ∧
      OffCollars (S.actual.test i).geometry (X.sign i) ⟨(X.band i).val + 1, h⟩ (X.point i) := by
  refine ⟨fringe_below_next _ h (S.fringe i hz), fun p lt inside => ?_⟩
  rcases (Nat.lt_succ_iff.mp (Fin.lt_def.mp lt)).eq_or_lt with eq | lt'
  · obtain rfl : p = X.band i := Fin.ext eq
    linarith [S.clear i _ hz.2.1, (abs_lt.mp inside.2).2]
  · exact S.off_collars i p (Fin.lt_def.mpr lt') inside

/-- The sizes of the next band in the served tests are small powers of the own exponential of the member, for large side weights of the
members. Source: `02-flags.tex:389–404,581–634,793–805`; `03-separation.tex:149–172`; `04-calculus.tex:46–57,95–127`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.exists_next_sizes (rooms : A.InAngularRooms) (deep : m + 6 ≤ order) (low : m + 6 ≤ R₁.taylorOrder)
    (low' : m + 6 ≤ W.taylorOrder) {κ δ : ℝ} (κ0 : 0 ≤ κ) (δ0 : 0 < δ) (weight : 24 * (κ + 1) / δ ≤ R₁.minimumSideWeight) :
    ∃ L K, 0 ≤ K ∧ ∀ i (h : (X.band i).val + 1 < m), X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe →
      Far (A.test i).path L (X.point i).re →
        κ * ownSize (S.actual.test i) (X.sign i) ⟨(X.band i).val + 1, h⟩ (X.point i) ≤
          δ * (((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re + K := by
  have k1 : 0 < κ + 1 := by linarith
  obtain ⟨L₁, ratio⟩ := exists_next_scale A rooms (by omega) (K := 24 * (κ + 1) / δ) (by positivity) weight
  obtain ⟨L₂, C₁, C0, exc⟩ := exists_next_exceptional A (δ := δ / (2 * (κ + 1))) (by positivity)
  obtain ⟨L₃, shared⟩ := exists_shared_scale A S.actual le_rfl low low'
  refine ⟨max L₁ (max L₂ L₃), κ * (C₁ + 1), by positivity, fun i h hz far => ?_⟩
  classical
  let j' : Fin m := ⟨(X.band i).val + 1, h⟩
  let s := (((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re
  let s' := (((A.test i).geometry.determination (X.sign i) j').scale j' (X.point i)).re
  have h₁ : 24 * (κ + 1) / δ * s' ≤ 6 * s := ratio i _ _ h _ hz (far.mono (le_max_left _ _))
  have h₂ : (A.test i).path.enteringExceptional j' ≤ δ / (2 * (κ + 1)) * s + C₁ :=
    exc i _ _ h _ hz (far.mono ((le_max_left _ _).trans (le_max_right _ _)))
  have h₃ := (shared i i (X.sign i) j' (X.point i) (fringe_below_next _ h hz) (S.next i h hz).1.1 ((S.shares i).mono deep)
    (far.mono ((le_max_right _ _).trans (le_max_right _ _)))).2
  have h₄ := S.exceptional_le i j'
  have e0 := enteringExceptional_nonneg (S.actual.test i).path j'
  have size : ownSize (S.actual.test i) (X.sign i) j' (X.point i) ≤ 2 * s' + ((A.test i).path.enteringExceptional j' + 1) := by
    unfold ownSize
    split_ifs <;> linarith
  have s0 : 0 < s' := (A.test i).geometry.scale_re_positive le_rfl (fringe_below_next _ h hz).1
  have t0 : 0 < s := (A.test i).geometry.scale_re_positive le_rfl hz.1
  have first : (κ + 1) * s' ≤ δ / 4 * s := by
    rw [div_mul_eq_mul_div, div_le_iff₀ δ0] at h₁
    nlinarith
  have second : κ * (δ / (2 * (κ + 1)) * s) ≤ δ / 2 * s := by
    have : κ * (δ / (2 * (κ + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this t0.le]
  calc κ * ownSize (S.actual.test i) (X.sign i) j' (X.point i) ≤ κ * (2 * s' + ((A.test i).path.enteringExceptional j' + 1)) :=
        mul_le_mul_of_nonneg_left size κ0
    _ ≤ κ * (2 * s' + (δ / (2 * (κ + 1)) * s + C₁ + 1)) := by gcongr
    _ = 2 * (κ * s') + κ * (δ / (2 * (κ + 1)) * s) + κ * (C₁ + 1) := by ring
    _ ≤ δ * s + κ * (C₁ + 1) := by nlinarith

/-- The defects of the next band in the served tests are below any power of the inverse own exponential of the member.
Source: `03-separation.tex:149–205`; `04-calculus.tex:95–127,455–489`. -/
theorem _root_.Hilbert16.CleanRoom.WindowFrameServing.exists_next_defects (deep : m + 6 ≤ order) (low : m + 6 ≤ R₁.taylorOrder)
    (low' : m + 6 ≤ W.taylorOrder) {p a : ℝ} (p0 : 0 < p) (a0 : 0 ≤ a) :
    ∃ L K, 0 ≤ K ∧ ∀ i (h : (X.band i).val + 1 < m), X.point i ∈ ((A.test i).geometry.room (X.sign i) (X.band i)).fringe →
      Far (A.test i).path L (X.point i).re →
        defectSize ((S.actual.test i).geometry.determination (X.sign i) ⟨(X.band i).val + 1, h⟩) ⟨(X.band i).val + 1, h⟩ p (X.point i) ≤
          K * Real.exp (-a * (((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re) := by
  obtain ⟨L₁, previous⟩ := exists_previous S.actual S.angular (by omega) (δ := p / (2 * (a + 1))) (by positivity)
  obtain ⟨L₂, shared⟩ := exists_shared_scale A S.actual le_rfl low low'
  refine ⟨max L₁ L₂, ∑ j, ((admissible F j).card : ℝ), Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _,
    fun i h hz far => ?_⟩
  let j' : Fin m := ⟨(X.band i).val + 1, h⟩
  let s := (((A.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re
  have h₂ := (shared i i (X.sign i) (X.band i) (X.point i) (BandRoom.fringe_subset_belowSide _ hz) (S.usable i).1 ((S.shares i).mono deep)
    (far.mono (le_max_right _ _))).1
  have each : ∀ x ∈ admissible F j', Real.exp (-p * cutoffCost ((S.actual.test i).geometry.determination (X.sign i) j') x.1 x.2 (X.point i)) ≤
      Real.exp (-a * s) := fun x hx => by
    have adm := mem_admissible.mp hx
    have cost := previous x.1 adm.dependent i (X.sign i) (X.band i) j' (X.point i) adm.earlier rfl adm.children (S.next i h hz).1.1
      (S.usable i).1 ((S.shares i).far (far.mono (le_max_left _ _))) x.2 adm.cosine
    refine Real.exp_le_exp.mpr ?_
    have base := cutoffCost_nonneg (S.actual.test i).geometry (S.next i h hz).1.1 x.1 adm.cosine
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at cost
    have t0 : 0 < s := (A.test i).geometry.scale_re_positive le_rfl hz.1
    have t1 : 0 < (((S.actual.test i).geometry.determination (X.sign i) (X.band i)).scale (X.band i) (X.point i)).re :=
      (S.actual.test i).geometry.scale_re_positive le_rfl (S.usable i).1
    change s ≤ 2 * _ at h₂
    nlinarith
  refine (Finset.sum_le_card_nsmul _ _ _ each).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j => ((admissible F j).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (Finset.mem_univ j')) (Real.exp_pos _).le

end Serving

#print axioms Hilbert16.CleanRoom.WindowFrameServing.next
#print axioms Hilbert16.CleanRoom.WindowFrameServing.exists_next_sizes
#print axioms Hilbert16.CleanRoom.WindowFrameServing.exists_next_defects

end Hilbert16.CleanRoom.ScaleLoss
