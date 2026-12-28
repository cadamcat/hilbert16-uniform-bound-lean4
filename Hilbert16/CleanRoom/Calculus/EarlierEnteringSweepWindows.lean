import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.FamilyCommonSafeColumns.Bounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.EnteringSweepWindows
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.CurveColumns
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
/-! # Safe windows on a trial through a detuned real column

A sweep owned by an active entering band changes by less than the spare
detuning throughout its window. A trial through a good column therefore
keeps the good windows at a smaller detuning, using the speed estimates on
its own real ray. Source: `02-flags.tex:842–917`; `03-separation.tex:149–172`;
`04-calculus.tex:101–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.FamilyCommonSafeColumns Hilbert16.CleanRoom.ScaleLoss

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {ι : Type}

/-- The good sets of the old list hold throughout the trial's own active
windows if the trial matches a detuned real column. The earlier family pays the sweep order and keeps the free paths
of the actual trials. Its start may precede the shorter window. -/
theorem GoodSweeps.goodWindows_of_column_withEarlier (S : GoodSweeps C) {δ len Cw : ℝ}
    (δ0 : 0 < δ) (len0 : 0 < len) (Cw0 : 0 ≤ Cw)
    (A : ControlledPacketTests F b₁ R ι)
    {n₀ : ℕ} {b₀ : Space n₀} {Q : PacketRequest m n₀ k b₀} {κ : Type}
    (B : ControlledPacketTests F b₀ Q κ) (select : ι → κ)
    (paths : ∀ i, (B.test (select i)).path = (A.test i).path)
    (starts : ∀ i, (B.test (select i)).geometry.commonStart ≤ (A.test i).geometry.commonStart)
    (jet : S.sweeps.order ≤ Q.jetOrder) (taylor : S.sweeps.order ≤ Q.taylorOrder)
    (tuned : ∀ i, TunedFreeRules (B.test i).path)
    (box : Set (ComplexSpace n)) (compact : IsCompact box) (inside : box ⊆ S.sweeps.near) (M : ℝ) :
    ∃ far : RateThreshold m, CommonFar A far ∧ ∀ i (x : ℝ → Space n) (u : ℝ),
      (A.test i).geometry.commonStart < u - 2 * len →
      (∀ t ∈ Icc (u - 2 * len) (u + 2 * len), far.Ready (A.test i).path t ∧
        RealCurveAt C (A.test i).path x box S.sweeps.order M t) →
      (∀ t ∈ Icc (u - len) (u + len), (A.test i).geometry.error.value t ≤ 1) →
      freePathInput (A.test i).path x u ∈ S.sets δ none →
      GoodWindows (A.test i) Cw (Icc (u - len) (u + len)) (freePathInput (A.test i).path x)
        (S.sets (δ / 2)) u := by
  obtain ⟨Cst, Cst0, hfar⟩ := S.sweeps.far B jet taylor tuned box compact inside M
  obtain ⟨H, common, sweep⟩ := hfar 1 1
  let G := max (Cst + 1) A.commonBound
  have GT : A.commonBound ≤ G := le_max_right _ _
  have GS : Cst ≤ G := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have G0 : 0 < G := A.commonBound_positive.trans_le GT
  obtain ⟨F₀, D₀, _, grows, floor, small⟩ :=
    exists_collar_bounds G A.startFloor Cw δ (2 * len) A.polylogBound δ0 (by positivity)
  let levels := farThreshold m F₀
  let far : RateThreshold m := ⟨H.comparisons ++ levels.comparisons⟩
  refine ⟨far, common.append (farThreshold_common A F₀), fun i x u start ready err detuned => ?_⟩
  change ∀ c : S.index, True → ∀ q : ℤ,
    2 * δ ≤ |S.sweeps.value c (freePathInput (A.test i).path x u) - (S.sweeps.offset c + S.sweeps.period c * q)| at detuned
  refine ⟨fun c _ q => (by linarith [detuned c trivial q]), fun j positive active t ht window c owns q => ?_⟩
  have before : (A.test i).geometry.commonStart < u - len := by linarith
  have target : (A.test i).geometry.commonStart < t := by linarith [ht.1]
  have ru := (ready u ⟨by linarith, by linarith⟩).1
  have level := (farThreshold_ready ((RateThreshold.ready_append H levels).mp ru).2).log j
  have curve (s : ℝ) (hs : s ∈ Icc (u - 2 * len) (u - 2 * len + 4 * len)) :
      H.Ready (A.test i).path s ∧ RealCurveAt C (A.test i).path x box S.sweeps.order M s := by
    obtain ⟨read, smooth⟩ := ready s ⟨hs.1, by linarith [hs.2]⟩
    exact ⟨((RateThreshold.ready_append H levels).mp read).1, smooth⟩
  have earlier (s : ℝ) (hs : s ∈ Icc (u - 2 * len) (u - 2 * len + 4 * len)) :
      H.Ready (B.test (select i)).path s ∧ RealCurveAt C (B.test (select i)).path x box S.sweeps.order M s := by
    rw [paths i]
    exact curve s hs
  obtain ⟨y, yd, _, values⟩ := sweep (select i) x (u - 2 * len) (4 * len) ((starts i).trans_lt start)
    earlier c (u - len) (u + len) (by linarith) (by linarith)
  have slope (s : ℝ) (hs : s ∈ Icc (u - len) (u - len + 2 * len)) :
      deriv y s ≤ Cst * (A.test i).path.scale j s * (A.test i).path.rate j s := by
    have h := (values s ⟨hs.1, by linarith [hs.2]⟩).2.2.2.2
    rw [paths i, owns] at h
    exact h
  have pos (s : ℝ) (hs : s ∈ Icc (u - len) (u - len + 2 * len)) : 0 < deriv y s :=
    zero_lt_one.trans_le (values s ⟨hs.1, by linarith [hs.2]⟩).2.2.1
  have err' (s : ℝ) (hs : s ∈ Icc (u - len) (u - len + 2 * len)) : (A.test i).geometry.error.value s ≤ 1 :=
    err s ⟨hs.1, by linarith [hs.2]⟩
  have moves := (CurveColumns.collar_change_owner A Cst j G Cw δ (2 * len) F₀ D₀ G0 GT GS Cw0 grows floor small
    i (u - len) u before ⟨by linarith, by linarith⟩ (by positivity) level err' y yd pos slope positive active t target window).2
  have uI : u ∈ Icc (u - len) (u + len) := ⟨by linarith, by linarith⟩
  rw [(values t ht).1, (values u uI).1, paths i] at moves
  let valueU := S.sweeps.value c (freePathInput (A.test i).path x u)
  let valueT := S.sweeps.value c (freePathInput (A.test i).path x t)
  let pole := S.sweeps.offset c + S.sweeps.period c * q
  have difference : |valueU - pole| - |valueT - pole| ≤ |valueT - valueU| := by
    calc
      _ ≤ |(valueU - pole) - (valueT - pole)| := abs_sub_abs_le_abs_sub _ _
      _ = _ := by rw [sub_sub_sub_cancel_right, abs_sub_comm]
  change |valueT - valueU| ≤ δ / 2 at moves
  change 2 * (δ / 2) ≤ |valueT - pole|
  have column : 2 * δ ≤ |valueU - pole| := detuned c trivial q
  linarith only [moves, difference, column, δ0]


#print axioms GoodSweeps.goodWindows_of_column_withEarlier

end Hilbert16.CleanRoom
