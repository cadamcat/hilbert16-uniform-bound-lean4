import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BandSeparation
import Hilbert16.CleanRoom.Calculus.CutoffModulus
import Hilbert16.CleanRoom.Calculus.DeterminationComparison
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CollarCosine
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FarAbsorption
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
/-! # The scales of every room at a cutoff source

On every controlled family in angular rooms, far out, the cost of a cutoff at a dependent node, whose children are retained
by its band, dominates the real parts and the logarithmic sizes of all retained scales of every room which contains the
point. No chart is assumed: the determinations of different bands are compared by their Taylor controls.
Source: `04-calculus.tex:407–489`; `03-separation.tex:174–205`; `08-mixed.tex:1185–1214`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory (owning_cosine_upper collar_cosine_ratio)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The cost of a cutoff at a dependent node, with an optional cosine of a retained node. -/
def cutoffCost {P : FreePath F} (D : BandDetermination P) (r : Fin m) (node : Option (Fin m)) (z : ℂ) : ℝ :=
  Real.exp (D.logarithm r z).re * node.elim 1 fun l => Real.cos (D.logarithm l z).im

theorem cutoff_baseline {Tag : Type} {C : PacketCore Tag F n b} {j : Fin m} (T : PacketTest F n b R) (sign : Bool)
    (c : C.Cutoff) (r : Fin m) (hr : r < j) (hd : r ∉ range F.freeNode) (hl : ∀ l, l < j → F.coefficient r l = 0)
    (node : Option (Fin m)) (hc : ∀ l, node = some l → j ≤ l) (z : ℂ) :
    (SourceMechanism.cutoff c r hr hd hl node hc).baseline sign T z =
      cutoffCost (T.geometry.determination sign j) r node z := by
  cases node with
  | none => simp only [SourceMechanism.baseline, cutoffCost, Option.elim, mul_one]
  | some l => rfl

theorem cutoffCost_nonneg {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (r : Fin m) {node : Option (Fin m)} (hc : ∀ l, node = some l → j ≤ l) :
    0 ≤ cutoffCost (G.determination sign j) r node z := by
  refine mul_nonneg (Real.exp_pos _).le ?_
  cases node with
  | none => exact zero_le_one
  | some l => exact (cos_pos G hz (hc l rfl)).le

/-! ### Two bands -/

/-- Far out, the cosines and the sizes of a node behind the earlier band agree in two determinations up to a factor two and
three. Source: `02-flags.tex:389–404`; `04-calculus.tex:141–173`. -/
theorem exists_two_bands (A : ControlledPacketTests F b R ι) (order : m + 3 ≤ R.taylorOrder) :
    ∃ L, ∀ i sign p j z, z ∈ ((A.test i).geometry.room sign p).domain → z ∈ ((A.test i).geometry.room sign j).domain →
      0 ≤ signedHeight sign z → Far (A.test i).path L z.re →
      (∀ l, p < l → Real.cos (((A.test i).geometry.determination sign p).logarithm l z).im ≤
          2 * Real.cos (((A.test i).geometry.determination sign j).logarithm l z).im ∧
        Real.cos (((A.test i).geometry.determination sign j).logarithm l z).im ≤
          2 * Real.cos (((A.test i).geometry.determination sign p).logarithm l z).im) ∧
      ∀ l, p ≤ l → Real.exp (((A.test i).geometry.determination sign p).logarithm l z).re ≤
          3 * Real.exp (((A.test i).geometry.determination sign j).logarithm l z).re ∧
        Real.exp (((A.test i).geometry.determination sign j).logarithm l z).re ≤
          3 * Real.exp (((A.test i).geometry.determination sign p).logarithm l z).re := by
  obtain ⟨L₁, h₁⟩ := exists_comparison A order
  obtain ⟨L₂, h₂⟩ := exists_cosine_margin A
  obtain ⟨L₃, h₃⟩ := exists_rate_le_sq A
  obtain ⟨L, hL1, hlevels⟩ := common_level [L₁, L₂, L₃, 24]
  refine ⟨L, fun i sign p j z hp hj height far => ?_⟩
  have level (q : ℝ) (hq : q ∈ [L₁, L₂, L₃, 24]) : Far (A.test i).path q z.re := far.mono (hlevels q hq)
  let P := (A.test i).path
  let X := ((A.test i).geometry.determination sign p)
  let Y := ((A.test i).geometry.determination sign j)
  let f := P.referenceLog p z.re
  have hf : 24 ≤ f := (level 24 (by simp)).log p
  have close (l : Fin m) (hl : p ≤ l) : ‖X.logarithm l z - Y.logarithm l z‖ ≤ 1 / f ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    exact h₁ i sign p j z hp hj (level L₁ (by simp)) l hl
  constructor
  · intro l hl
    have margin := h₂ i sign p z hp height (level L₂ (by simp)) l hl
    change 1 / (12 * P.rate l z.re) ≤ Real.cos (X.logarithm l z).im at margin
    have square : P.rate l z.re ≤ f ^ 2 :=
      ((A.test i).geometry.real_rate_order sign p p l z.re hp.1 hl).le.trans (h₃ i sign p z hp (level L₃ (by simp)) p)
    have small : 1 / f ^ 3 ≤ 1 / (12 * P.rate l z.re) / 2 := by
      rw [div_div]
      refine one_div_le_one_div_of_le (by have := rate_pos hp l; positivity) ?_
      nlinarith [sq_nonneg f]
    have im : |(X.logarithm l z).im - (Y.logarithm l z).im| ≤ 1 / f ^ 3 := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (close l hl.le)
    have cosine : |Real.cos (X.logarithm l z).im - Real.cos (Y.logarithm l z).im| ≤
        |(X.logarithm l z).im - (Y.logarithm l z).im| := by
      have h := Real.lipschitzWith_cos.dist_le_mul (X.logarithm l z).im (Y.logarithm l z).im
      simpa [Real.dist_eq] using h
    have both := abs_le.mp (cosine.trans im)
    change Real.cos (X.logarithm l z).im ≤ 2 * Real.cos (Y.logarithm l z).im ∧
      Real.cos (Y.logarithm l z).im ≤ 2 * Real.cos (X.logarithm l z).im
    constructor <;> linarith [both.1, both.2]
  · intro l hl
    have one : 1 / f ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by linarith)
    have re : |(X.logarithm l z).re - (Y.logarithm l z).re| ≤ 1 := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans ((close l hl).trans one)
    have both := abs_le.mp re
    have e1 : Real.exp (1 : ℝ) ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have step {x y : ℝ} (h : x ≤ 1 + y) : Real.exp x ≤ 3 * Real.exp y := by
      calc Real.exp x ≤ Real.exp (1 + y) := Real.exp_le_exp.mpr h
        _ = Real.exp 1 * Real.exp y := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
    exact ⟨step (by linarith [both.2]), step (by linarith [both.1])⟩

/-! ### The own scale of a room -/

/-- Far out, every retained scale of a room is bounded by the own scale of the room. Source: `04-calculus.tex:455–489`. -/
theorem exists_own_scale (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re → ∀ l, j ≤ l →
      |(((A.test i).geometry.determination sign j).scale l z).re| +
          logPlusNorm (((A.test i).geometry.determination sign j).scale l z) ≤
        2 * (((A.test i).geometry.determination sign j).scale j z).re + 1 := by
  obtain ⟨Y, hY1, hY⟩ := buffered_exp_dominates_sqrt A.bufferBound 1 0 2 0 zero_lt_one (by norm_num)
  obtain ⟨L₁, h₁⟩ := exists_error A (ε := 1) one_pos
  obtain ⟨L₂, h₂⟩ := exists_own_ratio A rooms 1 zero_le_one
  obtain ⟨L, hL1, hlevels⟩ := common_level [Y, L₁, L₂]
  refine ⟨L, fun i sign j z hz far l hl => ?_⟩
  have level (q : ℝ) (hq : q ∈ [Y, L₁, L₂]) : Far (A.test i).path q z.re := far.mono (hlevels q hq)
  let P := (A.test i).path
  let G := (A.test i).geometry
  let D := G.determination sign j
  have he1 := h₁ i sign j z hz (level L₁ (by simp))
  have hpos : 0 ≤ (D.scale l z).re := (scale_re_pos_on_band G hl hz).le
  let y := P.referenceLog l z.re
  have hyY : Y ≤ y := (level Y (by simp)).log l
  have hy1 : 1 ≤ y := hY1.trans hyY
  have hyexp : y ≤ 2 * Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have hdom : 2 * Real.exp (y / 2) ≤ Real.exp y / (1 + y) ^ A.bufferBound := by
    have h := hY y hyY
    rwa [add_zero, one_mul, sub_zero] at h
  have hpow : (1 + y) ^ G.bufferPower ≤ (1 + y) ^ A.bufferBound := pow_le_pow_right₀ (by linarith) (A.buffer_bound i)
  have hbuf : Real.exp y / (1 + y) ^ A.bufferBound ≤ (D.scale l z).re := by
    calc Real.exp y / (1 + y) ^ A.bufferBound ≤ Real.exp y / (1 + y) ^ G.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
      _ ≤ _ := G.retained_buffer sign j l z hl hz
  have hang := (abs_le.mp (G.angular_real sign j l z hl hz)).2
  have hlog : (D.logarithm l z).re ≤ (D.scale l z).re + 1 := by
    change (D.logarithm l z).re - y ≤ G.error.value z.re at hang
    change G.error.value z.re ≤ 1 at he1
    linarith
  have hlogPlus : logPlusNorm (D.scale l z) ≤ (D.scale l z).re + 1 := by
    rw [logPlusNorm]
    have hnorm : ‖D.scale l z‖ ≤ Real.exp ((D.scale l z).re + 1) := by
      rw [BandDetermination.scale, Complex.norm_exp]
      exact Real.exp_le_exp.mpr hlog
    calc Real.log (max 1 ‖D.scale l z‖) ≤ Real.log (Real.exp ((D.scale l z).re + 1)) :=
          Real.log_le_log (by positivity) (max_le (Real.one_le_exp (by linarith)) hnorm)
      _ = _ := Real.log_exp _
  have hle : (D.scale l z).re ≤ (D.scale j z).re := by
    rcases eq_or_lt_of_le hl with rfl | h
    · exact le_rfl
    · have := h₂ i sign j z hz (level L₂ (by simp)) (by linarith [G.sideWeight_large]) l h
      rwa [one_mul] at this
  change |(D.scale l z).re| + logPlusNorm (D.scale l z) ≤ 2 * (D.scale j z).re + 1
  rw [abs_of_nonneg hpos]
  linarith

/-! ### The cost against the own scales -/

/-- The own scale of the band of a cutoff is small against its cost. Source: `08-mixed.tex:1185–1214`. -/
theorem exists_current (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ (r : Fin m), r ∉ range F.freeNode → ∀ i sign (j : Fin m) z, r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      ∀ node : Option (Fin m), (∀ l, node = some l → j ≤ l) →
        (((A.test i).geometry.determination sign j).scale j z).re ≤
          δ * cutoffCost ((A.test i).geometry.determination sign j) r node z := by
  suffices each : ∀ r : {r : Fin m // r ∉ range F.freeNode}, ∃ L, ∀ i sign (j : Fin m) z, r.val < j →
      (∀ l, l < j → F.coefficient r.val l = 0) → z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      ∀ node : Option (Fin m), (∀ l, node = some l → j ≤ l) →
        (((A.test i).geometry.determination sign j).scale j z).re ≤
          δ * cutoffCost ((A.test i).geometry.determination sign j) r.val node z by
    obtain ⟨L, h⟩ := exists_level (fun r L L' le h i sign j z rj before hz far => h i sign j z rj before hz (far.mono le)) each
    exact ⟨L, fun r hr => h ⟨r, hr⟩⟩
  rintro ⟨r, hr⟩
  obtain ⟨s, _, ha, hzero⟩ := F.leading r hr
  obtain ⟨L₁, h₁⟩ := exists_modulus A rooms hr ha hzero hδ
  obtain ⟨L₂, h₂⟩ := exists_error A (ε := 1 / 2) (by norm_num)
  refine ⟨max L₁ L₂, fun i sign j z rj before hz far node hc => ?_⟩
  have hjs : j ≤ s := by
    by_contra h
    exact ha.ne' (before s (lt_of_not_ge h))
  let G := (A.test i).geometry
  have height : 0 ≤ signedHeight sign z := (signedHeight_positive_of_nonroot G (by have := Fin.lt_def.mp rj; omega) hz).le
  have he := h₂ i sign j z hz (far.mono (le_max_right _ _))
  have size := h₁ i sign j z hz height (far.mono (le_max_left _ _)) hjs j rj (angle_le hz)
    ((G.determination sign j).logarithm j z).re (by
      have := (abs_le.mp (G.angular_real sign j j z le_rfl hz)).2
      linarith)
  have cj := (cos_pos G hz (le_refl j)).le
  rw [scale_re]
  refine (mul_le_mul_of_nonneg_right size cj).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hδ.le
  cases node with
  | none => exact Real.cos_le_one _
  | some l => exact cos_later_ge_cos_earlier G hz le_rfl (hc l rfl) height (by linarith)

/-- The own scale of the preceding room is small against the cost of a cutoff. Source: `04-calculus.tex:455–489`. -/
theorem exists_previous (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ (r : Fin m), r ∉ range F.freeNode → ∀ i sign (p j : Fin m) z, r < j → p.val + 1 = j.val →
      (∀ l, l < j → F.coefficient r l = 0) → z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      ∀ node : Option (Fin m), (∀ l, node = some l → j ≤ l) →
        (((A.test i).geometry.determination sign p).scale p z).re ≤
          δ * cutoffCost ((A.test i).geometry.determination sign j) r node z := by
  suffices each : ∀ r : {r : Fin m // r ∉ range F.freeNode}, ∃ L, ∀ i sign (p j : Fin m) z, r.val < j → p.val + 1 = j.val →
      (∀ l, l < j → F.coefficient r.val l = 0) → z ∈ ((A.test i).geometry.room sign j).domain →
      z ∈ ((A.test i).geometry.room sign p).domain → Far (A.test i).path L z.re →
      ∀ node : Option (Fin m), (∀ l, node = some l → j ≤ l) →
        (((A.test i).geometry.determination sign p).scale p z).re ≤
          δ * cutoffCost ((A.test i).geometry.determination sign j) r.val node z by
    obtain ⟨L, h⟩ := exists_level
      (fun r L L' le h i sign p j z rj pj before hz hp far => h i sign p j z rj pj before hz hp (far.mono le)) each
    exact ⟨L, fun r hr => h ⟨r, hr⟩⟩
  rintro ⟨r, hr⟩
  obtain ⟨s, _, ha, hzero⟩ := F.leading r hr
  let M := bound A
  have hM : 0 < M := bound_pos A
  let B : ℝ := ∑ l : Fin m, max 0 (R.maximumJoinEpsilon l)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let C : ℝ := Real.pi / 2 + 3 / 2 * M
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ' := δ / 6
  have hδ' : 0 < δ' := by dsimp only [δ']; positivity
  obtain ⟨L₁, h₁⟩ := exists_modulus A rooms hr ha hzero hδ'
  obtain ⟨L₂, h₂⟩ := exists_error A (ε := 1 / 2) (by norm_num)
  obtain ⟨L₃, h₃⟩ := exists_two_bands A order
  obtain ⟨L, hL1, hlevels⟩ := common_level [L₁, L₂, L₃, C * B / δ', 6 * C * B * M / δ']
  refine ⟨L, fun i sign p j z rj pj before hz hp far node hc => ?_⟩
  have level (q : ℝ) (hq : q ∈ [L₁, L₂, L₃, C * B / δ', 6 * C * B * M / δ']) : Far (A.test i).path q z.re :=
    far.mono (hlevels q hq)
  have hjs : j ≤ s := by
    by_contra h
    exact ha.ne' (before s (lt_of_not_ge h))
  have pj' : p < j := Fin.lt_def.mpr (by omega)
  let P := (A.test i).path
  let G := (A.test i).geometry
  let X := G.determination sign p
  let Y := G.determination sign j
  have hj0 : 0 < j.val := by omega
  have height : 0 ≤ signedHeight sign z := (signedHeight_positive_of_nonroot G hj0 hz).le
  have he := h₂ i sign p z hp (level L₂ (by simp))
  obtain ⟨cosines, sizes⟩ := h₃ i sign p j z hp hz height (level L₃ (by simp))
  have cp := (cos_pos G hp (le_refl p)).le
  have ep := (Real.exp_pos (X.logarithm p z).re).le
  have er := (Real.exp_pos (Y.logarithm r z).re).le
  -- the cosine of the cost dominates that of the preceding band
  have cosine : Real.cos (X.logarithm p z).im ≤ 2 * node.elim 1 fun l => Real.cos (Y.logarithm l z).im := by
    cases node with
    | none =>
      change _ ≤ 2 * (1 : ℝ)
      linarith [Real.cos_le_one (X.logarithm p z).im]
    | some l =>
      have hl : p < l := pj'.trans_le (hc l rfl)
      exact (cos_later_ge_cos_earlier G hp le_rfl hl.le height (by linarith)).trans (cosines l hl).1
  have n0 : 0 ≤ node.elim 1 fun l => Real.cos (Y.logarithm l z).im := by linarith
  change (X.scale p z).re ≤ δ * (Real.exp (Y.logarithm r z).re * node.elim 1 fun l => Real.cos (Y.logarithm l z).im)
  rw [scale_re]
  rcases lt_or_eq_of_le (show r ≤ p from Fin.le_def.mpr (by have h : r.val < j.val := Fin.lt_def.mp rj; omega)) with rp | rfl
  · -- the node lies before the preceding band
    have size := h₁ i sign j z hz height (level L₁ (by simp)) hjs p rp (angle_le hp) (X.logarithm p z).re (by
      have := (abs_le.mp (G.angular_real sign p p z le_rfl hp)).2
      linarith)
    calc Real.exp (X.logarithm p z).re * Real.cos (X.logarithm p z).im
        ≤ (δ' * Real.exp (Y.logarithm r z).re) * (2 * node.elim 1 fun l => Real.cos (Y.logarithm l z).im) :=
          mul_le_mul size cosine cp (mul_nonneg hδ'.le er)
      _ = (2 * δ') * (Real.exp (Y.logarithm r z).re * node.elim 1 fun l => Real.cos (Y.logarithm l z).im) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [δ']; linarith) (mul_nonneg er n0)
  · -- the node is the preceding band
    have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp only; omega)
    have hlower := G.entering_boundary sign j hj0 z.re (after_start hz)
    rw [hprev] at hlower
    have hlow : (G.room sign r).good z.re - (G.room sign r).collarWidth z.re ≤ signedHeight sign z := by
      have h := hz.2.1
      change (G.room sign j).lower z.re < signedHeight sign z at h
      rw [hlower] at h
      exact h.le
    have hε : G.epsilon r ≤ B := by
      refine ((A.test i).join_epsilon_guard r).trans ((le_max_right 0 _).trans ?_)
      exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ r)
    have hKc : Real.pi / 2 + 3 / 2 * G.constant ≤ C := by
      have := constant_le A i
      dsimp only [C, M]
      linarith
    have hnum : (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon r ≤ C * B := mul_le_mul hKc hε (G.epsilon_positive r).le hC.le
    have hrate := rate_pos hp r
    have small : Real.cos (X.logarithm r z).im ≤ δ' * (2 * node.elim 1 fun l => Real.cos (Y.logarithm l z).im) := by
      cases node with
      | none =>
        have h := (div_le_iff₀ hδ').mp ((level (C * B / δ') (by simp)).rate r)
        have hupper := owning_cosine_upper G hp hlow he
        rw [← mul_div_assoc] at hupper
        refine hupper.trans ((div_le_iff₀ hrate).mpr ?_)
        change _ ≤ δ' * (2 * (1 : ℝ)) * P.rate r z.re
        have := mul_pos hδ' hrate
        change C * B ≤ P.rate r z.re * δ' at h
        linarith
      | some l =>
        have hl : r < l := pj'.trans_le (hc l rfl)
        have h := (div_le_iff₀ hδ').mp ((level (6 * C * B * M / δ') (by simp)).gap r l hl)
        have gap := (div_le_iff₀ G.constant_positive).mp (G.real_gap_bounds sign r r l z.re hp.1 hl).1
        have gap0 : 0 ≤ P.rate r z.re - P.rate l z.re := sub_nonneg.mpr (G.real_rate_order sign r r l z.re hp.1 hl).le
        have pay : 6 * (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon r ≤ δ' * (P.rate r z.re - P.rate l z.re) := by
          have h2 : P.referenceLog r z.re - P.referenceLog l z.re ≤ (P.rate r z.re - P.rate l z.re) * M :=
            gap.trans (mul_le_mul_of_nonneg_left (constant_le A i) gap0)
          have h3 := mul_le_mul_of_nonneg_right h2 hδ'.le
          have h4 : (6 * C * B) * M ≤ (δ' * (P.rate r z.re - P.rate l z.re)) * M := by
            change 6 * C * B * M ≤ (P.referenceLog r z.re - P.referenceLog l z.re) * δ' at h
            linarith
          have h5 := le_of_mul_le_mul_right h4 hM
          linarith
        exact (collar_cosine_ratio G hp hl hlow height he δ' hδ'.le pay).trans
          (mul_le_mul_of_nonneg_left (cosines l hl).1 hδ'.le)
    calc Real.exp (X.logarithm r z).re * Real.cos (X.logarithm r z).im
        ≤ (3 * Real.exp (Y.logarithm r z).re) * (δ' * (2 * node.elim 1 fun l => Real.cos (Y.logarithm l z).im)) :=
          mul_le_mul (sizes r le_rfl).1 small cp (by positivity)
      _ = (6 * δ') * (Real.exp (Y.logarithm r z).re * node.elim 1 fun l => Real.cos (Y.logarithm l z).im) := by ring
      _ = _ := by dsimp only [δ']; ring

/-- Every retained scale of every room which contains the point of a cutoff source is small against its cost.
Source: `04-calculus.tex:407–489`; `03-separation.tex:174–205`. -/
theorem exists_scale_loss (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L, ∀ (r : Fin m), r ∉ range F.freeNode → ∀ i sign (j : Fin m) z, r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      ∀ node : Option (Fin m), (∀ l, node = some l → j ≤ l) → ∀ sign' (j' l : Fin m), j' ≤ l →
        z ∈ ((A.test i).geometry.room sign' j').domain →
          |(((A.test i).geometry.determination sign' j').scale l z).re| +
              logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤
            δ * cutoffCost ((A.test i).geometry.determination sign j) r node z + 1 := by
  let η := δ / 12
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨L₁, h₁⟩ := exists_current A rooms hη
  obtain ⟨L₂, h₂⟩ := exists_previous A rooms order hη
  obtain ⟨L₃, h₃⟩ := exists_own_scale A rooms
  obtain ⟨L₄, h₄⟩ := exists_separation A rooms (by omega)
  obtain ⟨L₅, h₅⟩ := exists_two_bands A order
  obtain ⟨L₆, h₆⟩ := exists_own_ratio A rooms 1 zero_le_one
  obtain ⟨L, hL1, hlevels⟩ := common_level [L₁, L₂, L₃, L₄, L₅, L₆]
  refine ⟨L, fun r hr i sign j z rj before hz far node hc sign' j' l hl hz' => ?_⟩
  have level (q : ℝ) (hq : q ∈ [L₁, L₂, L₃, L₄, L₅, L₆]) : Far (A.test i).path q z.re := far.mono (hlevels q hq)
  have hj0 : 0 < j.val := by have := Fin.lt_def.mp rj; omega
  let G := (A.test i).geometry
  obtain ⟨rfl, near⟩ := h₄ i sign sign' j j' z hj0 hz hz' (level L₄ (by simp))
  have own := h₃ i sign' j' z hz' (level L₃ (by simp)) l hl
  have cost := cutoffCost_nonneg G hz r hc
  have current := h₁ r hr i sign' j z rj before hz (level L₁ (by simp)) node hc
  suffices bounded : ((G.determination sign' j').scale j' z).re ≤ 6 * η * cutoffCost (G.determination sign' j) r node z by
    refine own.trans ?_
    have : 2 * (6 * η * cutoffCost (G.determination sign' j) r node z) = δ * cutoffCost (G.determination sign' j) r node z := by
      dsimp only [η]
      ring
    linarith
  have ηcost := mul_nonneg hη.le cost
  rcases lt_trichotomy j j' with h | rfl | h
  · -- a room behind the band of the source
    have height : 0 ≤ signedHeight sign' z := (signedHeight_positive_of_nonroot G hj0 hz).le
    obtain ⟨cosines, sizes⟩ := h₅ i sign' j j' z hz hz' height (level L₅ (by simp))
    have ratio := h₆ i sign' j z hz (level L₆ (by simp)) (by linarith [G.sideWeight_large]) j' h
    rw [one_mul] at ratio
    have c0 := (cos_pos G hz' (le_refl j')).le
    have step : ((G.determination sign' j').scale j' z).re ≤ 6 * ((G.determination sign' j).scale j' z).re := by
      rw [scale_re, scale_re]
      calc _ ≤ (3 * Real.exp ((G.determination sign' j).logarithm j' z).re) *
            (2 * Real.cos ((G.determination sign' j).logarithm j' z).im) :=
            mul_le_mul (sizes j' h.le).2 (cosines j' h).2 c0 (by positivity)
        _ = _ := by ring
    change ((G.determination sign' j).scale j' z).re ≤ ((G.determination sign' j).scale j z).re at ratio
    change ((G.determination sign' j).scale j z).re ≤ η * cutoffCost (G.determination sign' j) r node z at current
    linarith
  · change ((G.determination sign' j).scale j z).re ≤ η * cutoffCost (G.determination sign' j) r node z at current
    linarith
  · have adjacent : j'.val + 1 = j.val := by have := Fin.lt_def.mp h; omega
    have previous := h₂ r hr i sign' j' j z rj adjacent before hz hz' (level L₂ (by simp)) node hc
    change ((G.determination sign' j').scale j' z).re ≤ η * cutoffCost (G.determination sign' j) r node z at previous
    linarith

#print axioms exists_two_bands
#print axioms exists_own_scale
#print axioms exists_current
#print axioms exists_previous
#print axioms exists_scale_loss

end Hilbert16.CleanRoom.ScaleLoss
