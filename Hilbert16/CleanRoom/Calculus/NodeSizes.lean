import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffModulus
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.TestComparison
import Hilbert16.CleanRoom.Calculus.TrialPlaces
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.Pending.EnteringExceptionalLog
import Hilbert16.RequestRooms.AngularRooms
/-! # The sizes at the points of the segments between two sheets

On the fringe of a band the trials through the segment between two adjacent sheets read the old raw functions of the next band. The
served tests and the new test share the real reference jets at the column, so their own scales agree up to a factor two. A large side
weight of the new family makes the scale of the next band small against the own scale of the node, and the exceptional constant which is
entered there grows at most as a logarithm. So the old sizes of the next band are small powers of the own exponential of the node, and
the old defects are any high power of its inverse.
Source: `02-flags.tex:389–404,581–634,793–805`; `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom.Series
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- Below the side the own scale is above a buffered exponential of the reference logarithm. Source: `03-separation.tex:114–147`. -/
theorem scale_buffer (A : ControlledPacketTests F b R ι) {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide) (x1 : 1 ≤ (A.test i).path.referenceLog j z.re) :
    Real.exp ((A.test i).path.referenceLog j z.re) / (bound A * (A.test i).path.referenceLog j z.re ^ 5) ≤
      (((A.test i).geometry.determination sign j).scale j z).re := by
  let T := A.test i
  let x := T.path.referenceLog j z.re
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have h := T.geometry.inward_buffer sign j z hz.1 hz.2
  have positive : 0 ≤ T.geometry.sideWeight * ∑ l ∈ Finset.univ.filter (j < ·), ((T.geometry.determination sign j).scale l z).re :=
    mul_nonneg T.geometry.sideWeight_positive.le (Finset.sum_nonneg fun l hl =>
      (T.geometry.scale_re_positive (Finset.mem_filter.mp hl).2.le hz.1).le)
  have power : Real.rpow x (T.geometry.sidePower + 1) ≤ x ^ 5 := by
    have : Real.rpow x (T.geometry.sidePower + 1) ≤ Real.rpow x (5 : ℕ) :=
      Real.rpow_le_rpow_of_exponent_le x1 (by have := T.geometry.sidePower_upper; push_cast; linarith)
    exact this.trans_eq (Real.rpow_natCast x 5)
  have rp : 0 < Real.rpow x (T.geometry.sidePower + 1) := Real.rpow_pos_of_pos x0 _
  have den : T.geometry.constant * Real.rpow x (T.geometry.sidePower + 1) ≤ bound A * x ^ 5 :=
    mul_le_mul (constant_le A i) power rp.le (bound_pos A).le
  have base : Real.exp x / (bound A * x ^ 5) ≤ T.path.scale j z.re / (T.geometry.constant * Real.rpow x (T.geometry.sidePower + 1)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le (mul_pos T.geometry.constant_positive rp) den
  linarith

/-- Far out and below the side the reference logarithm of a band is small against its own scale.
Source: `03-separation.tex:114–147`; `04-calculus.tex:95–127`. -/
theorem exists_log_small (A : ControlledPacketTests F b R ι) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ L, ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).belowSide → Far (A.test i).path L z.re →
      1 ≤ (A.test i).path.referenceLog j z.re ∧
        (A.test i).path.referenceLog j z.re ≤ δ * (((A.test i).geometry.determination sign j).scale j z).re := by
  have B0 := bound_pos A
  have small := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).eventually (eventually_le_nhds (div_pos δ0 B0))
  obtain ⟨X, hX⟩ := eventually_atTop.mp small
  refine ⟨max 1 X, fun i sign j z hz far => ?_⟩
  let x := (A.test i).path.referenceLog j z.re
  have x1 : 1 ≤ x := (far.mono (le_max_left _ _)).log j
  have x0 : 0 < x := zero_lt_one.trans_le x1
  have h := hX x ((far.mono (le_max_right _ _)).log j)
  refine ⟨x1, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scale_buffer A hz x1) δ0.le)
  change x ≤ δ * (Real.exp x / (bound A * x ^ 5))
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos x) B0] at h
  calc x * (bound A * x ^ 5) = x ^ 6 * bound A := by ring
    _ ≤ δ * Real.exp x := h

/-- Far out and on the fringe of a band the scale of the next band is small against the own one when the side weights are large.
Source: `02-flags.tex:389–404,581–634`; `03-separation.tex:114–147`. -/
theorem exists_next_scale (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder) {K : ℝ} (K0 : 0 ≤ K)
    (weight : K ≤ R.minimumSideWeight) :
    ∃ L, ∀ i sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe → Far (A.test i).path L z.re →
      K * (((A.test i).geometry.determination sign ⟨j.val + 1, h⟩).scale ⟨j.val + 1, h⟩ z).re ≤
        6 * (((A.test i).geometry.determination sign j).scale j z).re := by
  obtain ⟨L₁, ratio⟩ := exists_own_ratio A rooms K K0
  obtain ⟨L₂, two⟩ := exists_two_bands A order
  refine ⟨max L₁ L₂, fun i sign j h z hz far => ?_⟩
  let T := A.test i
  let l : Fin m := ⟨j.val + 1, h⟩
  have jl : j < l := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have next := (fringe_below_next T h hz).1
  have height : 0 ≤ signedHeight sign z := by
    have start := hz.1.1
    have collar := (T.geometry.room sign j).collar_small z.re start
    have width := (T.geometry.room sign j).collar_positive z.re start
    linarith [hz.2.1]
  have own := ratio i sign j z hz.1 (far.mono (le_max_left _ _)) (weight.trans T.side_weight_guard) l jl
  obtain ⟨cosine, size⟩ := two i sign j l z hz.1 next height (far.mono (le_max_right _ _))
  have compare : ((T.geometry.determination sign l).scale l z).re ≤ 6 * ((T.geometry.determination sign j).scale l z).re := by
    rw [scale_re, scale_re]
    have c0 := (cos_pos T.geometry next (le_refl l)).le
    calc _ ≤ 3 * Real.exp ((T.geometry.determination sign j).logarithm l z).re * (2 * Real.cos ((T.geometry.determination sign j).logarithm l z).im) :=
          mul_le_mul (size l jl.le).2 (cosine l jl).2 c0 (by positivity)
      _ = _ := by ring
  calc _ ≤ K * (6 * ((T.geometry.determination sign j).scale l z).re) := mul_le_mul_of_nonneg_left compare K0
    _ = 6 * (K * ((T.geometry.determination sign j).scale l z).re) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left own (by norm_num)

/-- Far out and on the fringe of a band the exceptional constant of the next band is small against the own scale, up to a constant.
Source: `02-flags.tex:793–805`; `03-separation.tex:149–172`. -/
theorem exists_next_exceptional (A : ControlledPacketTests F b R ι) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ L C, 0 ≤ C ∧ ∀ i sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe → Far (A.test i).path L z.re →
      (A.test i).path.enteringExceptional ⟨j.val + 1, h⟩ ≤ δ * (((A.test i).geometry.determination sign j).scale j z).re + C := by
  obtain ⟨C, C0, entering⟩ := controlled_enteringExceptional_le_log A
  have η0 : 0 < δ / (C + 1) := div_pos δ0 (by linarith)
  obtain ⟨L, small⟩ := exists_log_small A η0
  refine ⟨L, C, C0, fun i sign j h z hz far => ?_⟩
  obtain ⟨one, le⟩ := small i sign j z (BandRoom.fringe_subset_belowSide _ hz) far
  have enter := entering i ⟨j.val + 1, h⟩ (Nat.succ_pos _) z.re (after_start hz.1)
  have same : (⟨(⟨j.val + 1, h⟩ : Fin m).val - 1, by omega⟩ : Fin m) = j := Fin.ext (by simp)
  rw [same] at enter
  have log := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le one)
  have positive := ((A.test i).geometry.scale_re_positive le_rfl hz.1 (sign := sign) (j := j)).le
  calc _ ≤ C + C * Real.log ((A.test i).path.referenceLog j z.re) := enter
    _ ≤ C + C * (δ / (C + 1) * (((A.test i).geometry.determination sign j).scale j z).re) := by
        have := mul_le_mul_of_nonneg_left (log.trans ((sub_le_self _ zero_le_one).trans le)) C0
        linarith
    _ ≤ _ := by
        have : C * (δ / (C + 1)) ≤ δ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this positive]

section Serving

variable {Tag : Type} {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ} {near : Set (ComplexSpace n)}
  {order : ℕ} {W : PacketRequest m n k b} {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁}
  {A : ControlledPacketTests F b₁ R₁ ι} {X : FrameTrials C near order A}

/-- A served test and its member have the same reference jets at the column of the trial. Source: `04-calculus.tex:46–77,795–803`. -/
theorem _root_.Hilbert16.CleanRoom.FrameServing.shares (S : FrameServing C mark power W X) (i : ι) :
    Shares (A.test i) (S.actual.test i) order (X.point i).re :=
  ⟨S.free_log i, S.logarithm_eq i, S.rate_eq i, fun l _ he => S.background_jets i l he⟩

variable (S : FrameServing C mark power W X)

theorem Shares.mono {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {T : PacketTest F n b R} {T' : PacketTest F n' b' R'} {Ω Ω' : ℕ} {u : ℝ}
    (h : Shares T T' Ω u) (le : Ω' ≤ Ω) : Shares T T' Ω' u := ⟨h.free, h.logarithm, h.rate, fun l e he => h.jets l e (he.trans le)⟩

/-- A trial point on the fringe of its band lies below the side of the next band of the served test, off its earlier collars.
Source: `03-separation.tex:114–147`. -/
theorem _root_.Hilbert16.CleanRoom.FrameServing.next (i : ι) (h : (X.band i).val + 1 < m)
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
theorem _root_.Hilbert16.CleanRoom.FrameServing.exists_next_sizes (rooms : A.InAngularRooms) (deep : m + 6 ≤ order) (low : m + 6 ≤ R₁.taylorOrder)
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
theorem _root_.Hilbert16.CleanRoom.FrameServing.exists_next_defects (deep : m + 6 ≤ order) (low : m + 6 ≤ R₁.taylorOrder)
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

#print axioms exists_log_small
#print axioms exists_next_scale
#print axioms exists_next_exceptional
#print axioms Hilbert16.CleanRoom.FrameServing.next
#print axioms Hilbert16.CleanRoom.FrameServing.exists_next_sizes
#print axioms Hilbert16.CleanRoom.FrameServing.exists_next_defects

end Hilbert16.CleanRoom.ScaleLoss
