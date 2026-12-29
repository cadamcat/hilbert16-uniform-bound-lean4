import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.TestComparison
import Hilbert16.CleanRoom.Calculus.TrialPlaces
/-! # The sizes at the points of the segments between two sheets

On the fringe of a band the trials through the segment between two adjacent sheets read the old raw functions of the next band. The
served tests and the new test share the real reference jets at the column, so their own scales agree up to a factor two. A large side
weight of the new family makes the scale of the next band small against the own scale of the node, and the exceptional constant which is
entered there grows at most as a logarithm. So the old sizes of the next band are small powers of the own exponential of the node, and
the old defects are any high power of its inverse.
Source: `02-flags.tex:389–404,581–634,793–805`; `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,280–306,455–489`. -/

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

variable (S : FrameServing C mark power W X)

theorem Shares.mono {n' : ℕ} {b' : Space n'} {R' : PacketRequest m n' k b'} {T : PacketTest F n b R} {T' : PacketTest F n' b' R'} {Ω Ω' : ℕ} {u : ℝ}
    (h : Shares T T' Ω u) (le : Ω' ≤ Ω) : Shares T T' Ω' u := ⟨h.free, h.logarithm, h.rate, fun l e he => h.jets l e (he.trans le)⟩

end Serving

end Hilbert16.CleanRoom.ScaleLoss
