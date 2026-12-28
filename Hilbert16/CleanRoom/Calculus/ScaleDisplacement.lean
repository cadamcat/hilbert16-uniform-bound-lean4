import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.MixedLayers.Weighted.Pending.Sources.AllRoomScales
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Numerics
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ReferenceBounds
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.RoomSegment
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ScaleVariation
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawScaleTaylor
/-! # The real scales of a band above the real axis

On a controlled family the determination of each band reads one free path and Taylor realizations of one real background.
Far out, in the numerical rates and gaps, the real parts of the retained logarithms keep their reference values up to a
small multiple of the angle at their own rate. The free logarithms are followed through the rooms from the real axis, and
the dependent ones through their exact rows. The determinations of different bands are not assumed equal.
Source: `02-flags.tex:288–364,581–697`; `04-calculus.tex:46–77,110–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PrefixLeadModulus
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-! ### One level for the rates and gaps -/

/-- The logarithms, the rates and the logarithmic gaps of a path are at least one level. -/
structure Far (P : FreePath F) (L u : ℝ) : Prop where
  log : ∀ j, L ≤ P.referenceLog j u
  rate : ∀ j, L ≤ P.rate j u
  gap : ∀ i j, i < j → L ≤ P.referenceLog i u - P.referenceLog j u

theorem Far.mono {P : FreePath F} {L L' u : ℝ} (h : Far P L u) (le : L' ≤ L) : Far P L' u :=
  ⟨fun j => le.trans (h.log j), fun j => le.trans (h.rate j), fun i j ij => le.trans (h.gap i j ij)⟩

/-- The threshold of one level. Source: `04-calculus.tex:59–72`. -/
def farThreshold (m : ℕ) (L : ℝ) : RateThreshold m :=
  ⟨((List.finRange m).map fun j => (.logarithm j, L)) ++ ((List.finRange m).map fun j => (.speed j, L)) ++
    (List.finRange m).flatMap fun i => ((List.finRange m).filter (i < ·)).map fun j =>
      (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), L)⟩

theorem farThreshold_common (A : ControlledPacketTests F b R ι) (L : ℝ) : CommonFar A (farThreshold m L) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inl ⟨j, rfl⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      exact Or.inr (Or.inl ⟨j, rfl⟩)
  · obtain ⟨i, _, he⟩ := List.mem_flatMap.mp he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
    exact Or.inr (Or.inr (Or.inl ⟨i, j, by simpa using hj, rfl⟩))

theorem farThreshold_ready {P : FreePath F} {L u : ℝ} (h : (farThreshold m L).Ready P u) : Far P L u where
  log j := h (.logarithm j, L) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  rate j := h (.speed j, L) (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))
  gap i j ij := by
    have := h (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)), L) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, by simpa using ij, rfl⟩⟩))
    change L ≤ P.referenceLog i u + -1 * P.referenceLog j u at this
    linarith

/-- Finitely many statements which hold far out hold together. -/
theorem exists_level {κ : Type*} [Finite κ] {p : κ → ℝ → Prop} (mono : ∀ x L L', L ≤ L' → p x L → p x L')
    (each : ∀ x, ∃ L, p x L) : ∃ L, ∀ x, p x L := by
  choose L hL using each
  obtain ⟨T, hT⟩ := (Set.finite_range L).bddAbove
  exact ⟨T, fun x => mono x _ _ (hT (mem_range_self x)) (hL x)⟩

/-! ### The common numbers of a family -/

variable (A : ControlledPacketTests F b R ι)

/-- One constant above one for the geometry and the backgrounds. -/
def bound : ℝ := max 1 A.commonBound

theorem one_le_bound : 1 ≤ bound A := le_max_left _ _

theorem bound_pos : 0 < bound A := zero_lt_one.trans_le (one_le_bound A)

theorem constant_le (i : ι) : (A.test i).geometry.constant ≤ bound A := (A.geometry_bound i).trans (le_max_right _ _)

variable {A} {i : ι} {sign : Bool} {j : Fin m} {z : ℂ}

theorem after_start (hz : z ∈ ((A.test i).geometry.room sign j).domain) : (A.test i).geometry.commonStart < z.re := by
  have h := hz.1
  rwa [(A.test i).geometry.common_start] at h

theorem rate_pos (hz : z ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) : 0 < (A.test i).path.rate l z.re :=
  (A.test i).geometry.rates_positive sign l z.re (by rw [(A.test i).geometry.common_start]; exact after_start hz)

/-- The angular error is small far out. -/
theorem exists_error (A : ControlledPacketTests F b R ι) {ε : ℝ} (pos : 0 < ε) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      (A.test i).geometry.error.value z.re ≤ ε := by
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, A.geometry_error.value u ≤ ε :=
    Filter.mem_atTop_sets.mp (A.geometry_error.tends_zero (Iic_mem_nhds pos))
  refine ⟨Real.exp U, fun i sign j z hz far => (A.geometry_error_le_of_mem_room hz).trans (hU _ ?_)⟩
  have h := far.log (A.test i).path.smallestNode
  rw [(A.test i).path.smallest_log z.re ((A.test i).geometry.path_start.trans_lt (after_start hz))] at h
  exact Real.exp_le_exp.mp h

theorem angle_le (hz : z ∈ ((A.test i).geometry.room sign j).domain) : |z.im| * (A.test i).path.rate j z.re ≤ bound A :=
  ((le_div_iff₀ (rate_pos hz j)).mp ((A.test i).geometry.angular_width sign j z hz)).trans (constant_le A i)

theorem angle_le_of_le (hz : z ∈ ((A.test i).geometry.room sign j).domain) {l : Fin m} (hl : j ≤ l) :
    |z.im| * (A.test i).path.rate l z.re ≤ bound A := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (angle_le hz)
  rcases eq_or_lt_of_le hl with rfl | h
  · exact le_rfl
  · exact ((A.test i).geometry.real_rate_order sign j j l z.re hz.1 h).le

theorem log_le_rate (hz : z ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) :
    (A.test i).path.referenceLog l z.re ≤ bound A * (A.test i).path.rate l z.re := by
  have h := (div_le_iff₀ (A.test i).geometry.constant_positive).mp ((A.test i).geometry.real_rate_bounds sign j l z.re hz.1).1
  have := mul_le_mul_of_nonneg_left (constant_le A i) (rate_pos hz l).le
  linarith

/-- The angle times the logarithm of a retained node is bounded. -/
theorem angle_log_le (hz : z ∈ ((A.test i).geometry.room sign j).domain) {l : Fin m} (hl : j ≤ l) :
    |z.im| * (A.test i).path.referenceLog l z.re ≤ bound A ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (log_le_rate hz l) (abs_nonneg z.im)
  have h2 := mul_le_mul_of_nonneg_left (angle_le_of_le hz hl) (bound_pos A).le
  nlinarith

theorem abs_im_le_one {L : ℝ} (hL : bound A ≤ L) (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (far : Far (A.test i).path L z.re) : |z.im| ≤ 1 := by
  have h1 := angle_le hz
  have h2 := mul_le_mul_of_nonneg_left (hL.trans (far.rate j)) (abs_nonneg z.im)
  exact le_of_mul_le_mul_right (by linarith : |z.im| * bound A ≤ 1 * bound A) (bound_pos A)

/-- Above the real axis the height is the size of the imaginary part. -/
theorem abs_im_of_height {sign : Bool} {z : ℂ} (h : 0 ≤ signedHeight sign z) : |z.im| = signedHeight sign z := by
  cases sign
  · simp only [signedHeight, lateralSign, Bool.false_eq_true, ite_false, neg_one_mul] at h ⊢
    exact abs_of_nonpos (by linarith)
  · simp only [signedHeight, lateralSign, ite_true, one_mul] at h ⊢
    exact abs_of_nonneg h

/-! ### The free logarithms -/

/-- A free logarithm followed from the real axis through the rooms. Source: `02-flags.tex:352–364`. -/
theorem free_displacement {P : FreePath F} (G : AngularGeometry P) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) (height : 0 ≤ signedHeight sign z) (a : Fin k) (hj : j ≤ F.freeNode a) :
    |((G.determination sign j).logarithm (F.freeNode a) z).re - P.referenceLog (F.freeNode a) z.re| ≤
      signedHeight sign z * G.error.value z.re * P.rate (F.freeNode a) z.re := by
  let l := F.freeNode a
  let f : ℝ → ℝ := fun v => (P.freeLog (atHeight sign z.re v) a).re
  have start : G.commonStart < z.re := by
    have h := hz.1
    rwa [G.common_start] at h
  have free (j' : Fin m) {w : ℂ} (hw : w ∈ (G.room sign j').domain) :
      (G.determination sign j').logarithm l w = P.freeLog w a :=
    (G.determination sign j').free_identity w (G.domain_inside sign j' hw) a
  have speed : ∀ v ∈ Icc (0 : ℝ) (signedHeight sign z),
      DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ G.error.value z.re * P.rate l z.re := by
    intro v hv
    obtain ⟨j', hj', hvj'⟩ := vertical_segment_covered G hz height v hv
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hgd : DifferentiableAt ℝ g (atHeight sign z.re v) :=
      Complex.reCLM.differentiableAt.comp _ (band_logarithm_differentiableAt G hvj' l)
    have hof : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 v := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
    have hatt : HasDerivAt (fun w => atHeight sign z.re w) ((lateralSign sign : ℂ) * Complex.I) v := by
      simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
        (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (z.re : ℂ)
    have hd := hgd.hasFDerivAt.comp_hasDerivAt v hatt
    have heq : f =ᶠ[𝓝 v] (fun w => g (atHeight sign z.re w)) := by
      have hopen := (bandRoom_domain_isOpen (G.room sign j')).mem_nhds hvj'
      filter_upwards [hatt.continuousAt.tendsto.eventually hopen] with w hw
      exact congrArg Complex.re (free j' hw).symm
    have hdf : HasDerivAt f (fderiv ℝ g (atHeight sign z.re v) ((lateralSign sign : ℂ) * Complex.I)) v :=
      hd.congr_of_eventuallyEq heq
    refine ⟨hdf.differentiableAt, ?_⟩
    rw [hdf.deriv, Real.norm_eq_abs]
    have hs := G.vertical_real_speed sign j' l (atHeight sign z.re v) (hj'.trans hj) hvj'
    rw [atHeight_re] at hs
    cases sign <;> simpa [lateralSign, map_neg, g] using hs
  have hvar := Convex.norm_image_sub_le_of_norm_deriv_le (fun v hv => (speed v hv).1) (fun v hv => (speed v hv).2)
    (convex_Icc (0 : ℝ) (signedHeight sign z)) (left_mem_Icc.mpr height) (right_mem_Icc.mpr height)
  have hf0 : f 0 = P.referenceLog l z.re := by
    have hat : atHeight sign z.re 0 = (z.re : ℂ) := by simp [atHeight]
    change (P.freeLog (atHeight sign z.re 0) a).re = _
    rw [hat]
    exact (P.free_agreement a z.re (G.path_start.trans_lt start)).symm
  have hfh : f (signedHeight sign z) = ((G.determination sign j).logarithm l z).re := by
    dsimp only [f]
    rw [atHeight_signedHeight, free j hz]
  rw [hf0, hfh, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg height] at hvar
  exact hvar.trans_eq (by ring)

/-! ### Rows -/

/-- The leading child of a dependent node is slow at the angles of a node with a polynomially larger logarithm.
Source: `04-calculus.tex:455–489`. -/
theorem exists_slow_child (A : ControlledPacketTests F b R ι) (K : ℝ) (hK : 0 < K) {η : ℝ} (pos : 0 < η) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re → ∀ (x : ℝ) (s : Fin m),
      L ≤ x → |z.im| * x ≤ bound A ^ 2 → Real.exp ((A.test i).path.referenceLog s z.re) ≤ K * x ^ 2 →
        |z.im| * (A.test i).path.rate s z.re ≤ η := by
  obtain ⟨X, X1, hX⟩ := slow_child_polylog_threshold A.polylogBound K (bound A ^ 3) η hK (by have := bound_pos A; positivity) pos
  refine ⟨max X 1, fun i sign j z hz far x s hx angle small => ?_⟩
  let y := (A.test i).path.referenceLog s z.re
  have hy1 : 1 ≤ y := (le_max_right _ _).trans (far.log s)
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have M0 := bound_pos A
  have speed : (A.test i).path.rate s z.re ≤ bound A * y * (1 + Real.log y) ^ A.polylogBound := by
    refine ((A.test i).geometry.real_rate_bounds sign j s z.re hz.1).2.trans ?_
    have hb : 1 ≤ 1 + Real.log y := by linarith [Real.log_nonneg hy1]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (constant_le A i) (by linarith)) (pow_le_pow_right₀ hb (A.polylog_bound i))
      (pow_nonneg (by linarith) _) (mul_nonneg M0.le (by linarith))
  have hv : |z.im| ≤ bound A ^ 2 / x := (le_div_iff₀ hx0).mpr angle
  have hprod := mul_le_mul hv speed (rate_pos hz s).le (by positivity)
  refine hprod.trans (le_trans (le_of_eq ?_) (hX x ((le_max_left _ _).trans hx) y hy1 small))
  field_simp

/-- The exact row of a dependent node inherits the displacements of its children.
Source: `02-flags.tex:352–364`; `04-calculus.tex:455–489`. -/
theorem row_displacement {r s : Fin m} (hr : r ∉ Set.range F.freeNode) (hjs : j ≤ s)
    (hzero : ∀ l, l < s → F.coefficient r l = 0) (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hv : |z.im| ≤ 1)
    {e : ℝ} (herr : (A.test i).geometry.error.value z.re ≤ e)
    (child : ∀ l, s ≤ l → |(((A.test i).geometry.determination sign j).logarithm l z).re - (A.test i).path.referenceLog l z.re| ≤
      |z.im| * e * (A.test i).path.rate l z.re)
    (budget : (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) ≤
      6 * (A.test i).path.rate r z.re) :
    |(((A.test i).geometry.determination sign j).logarithm r z).re - (A.test i).path.referenceLog r z.re| ≤
      6 * |z.im| * (A.test i).path.rate r z.re * (Real.exp e * e + (1 + e) ^ 2 * |z.im| * (A.test i).path.rate s z.re / 2) +
        (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
  let G := (A.test i).geometry
  let P := (A.test i).path
  let D := G.determination sign j
  let Q := Real.exp e * e + (1 + e) ^ 2 * |z.im| * P.rate s z.re / 2
  have hu : G.commonStart < z.re := after_start hz
  have hrate : ∀ l, 0 < P.rate l z.re := rate_pos hz
  have he : 0 ≤ e := (G.error.nonnegative _).trans herr
  have hrs := hrate s
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hterm : ∀ l : Fin m, |F.coefficient r l| * |(D.scale l z).re - P.scale l z.re| ≤
      (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by
    intro l
    by_cases hls : l < s
    · simp [hzero l hls]
    · have hsl : s ≤ l := le_of_not_gt hls
      have hrate' : P.rate l z.re ≤ P.rate s z.re := by
        rcases eq_or_lt_of_le hsl with rfl | hlt
        · exact le_rfl
        · exact (G.real_rate_order sign j s l z.re hz.1 hlt).le
      have phase : |(D.logarithm l z).im| ≤ |z.im| * (1 + e) * P.rate l z.re := by
        have h := abs_le.mp (G.angular_imaginary sign j l z (hjs.trans hsl) hz)
        have h1 := mul_le_mul_of_nonneg_right (le_abs_self z.im) (hrate l).le
        have h2 := mul_le_mul_of_nonneg_right (neg_abs_le z.im) (hrate l).le
        have h3 := mul_le_mul_of_nonneg_right herr (mul_nonneg (abs_nonneg z.im) (hrate l).le)
        rw [abs_le]
        constructor <;> nlinarith
      have hdis := scale_real_displacement he (abs_nonneg z.im) (hrate l).le
        ((G.angular_real sign j l z (hjs.trans hsl) hz).trans herr) (child l hsl) phase
      have hfactor : Real.exp e * e + (1 + e) ^ 2 * |z.im| * P.rate l z.re / 2 ≤ Q := by
        dsimp [Q]
        have h := mul_le_mul_of_nonneg_left hrate' (mul_nonneg (sq_nonneg (1 + e)) (abs_nonneg z.im))
        linarith
      have hdis' : |(D.scale l z).re - P.scale l z.re| ≤ |z.im| * P.scale l z.re * P.rate l z.re * Q :=
        hdis.trans (mul_le_mul_of_nonneg_left hfactor (by
          exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hrate l).le))
      have h := mul_le_mul_of_nonneg_left hdis' (abs_nonneg (F.coefficient r l))
      exact h.trans_eq (by ring)
  have hsum : |∑ l, F.coefficient r l * ((D.scale l z).re - P.scale l z.re)| ≤ 6 * |z.im| * P.rate r z.re * Q := by
    calc _ ≤ ∑ l, |F.coefficient r l * ((D.scale l z).re - P.scale l z.re)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l, (|F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by
          simp only [abs_mul]
          exact Finset.sum_le_sum fun l _ => hterm l
      _ = (∑ l, |F.coefficient r l| * P.scale l z.re * P.rate l z.re) * (|z.im| * Q) := by rw [Finset.sum_mul]
      _ ≤ (6 * P.rate r z.re) * (|z.im| * Q) := mul_le_mul_of_nonneg_right budget (mul_nonneg (abs_nonneg _) hQ)
      _ = _ := by ring
  have hb : |(D.background z r).re - P.referenceBackground z.re r| ≤ (R.taylorOrder + 2 : ℝ) * A.commonBound * |z.im| := by
    have h := norm_band_background_linear_remainder_le (A := A) i sign j r hz hv
    have hre := (Complex.abs_re_le_norm _).trans h
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, mul_zero] using hre
  have hidentity : (D.logarithm r z).re - P.referenceLog r z.re =
      (∑ l, F.coefficient r l * ((D.scale l z).re - P.scale l z.re)) +
        ((D.background z r).re - P.referenceBackground z.re r) := by
    rw [D.dependency_identity z (G.domain_inside sign j hz) r hr, P.dependent_agreement r z.re (G.path_start.trans_lt hu) hr]
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      BandDetermination.scale, FreePath.scale, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hidentity]
  exact (abs_add_le _ _).trans (add_le_add hsum hb)

/-- The bounds of a real row, far out. Source: `02-flags.tex:305–322`. -/
theorem exists_row (A : ControlledPacketTests F b R ι) {r s : Fin m} (hr : r ∉ Set.range F.freeNode)
    (ha : 0 < F.coefficient r s) (hzero : ∀ l, l < s → F.coefficient r l = 0) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      F.coefficient r s / 2 * Real.exp ((A.test i).path.referenceLog s z.re) - bound A ≤ (A.test i).path.referenceLog r z.re ∧
      (A.test i).path.referenceLog r z.re ≤
        2 * F.coefficient r s * Real.exp ((A.test i).path.referenceLog s z.re) + bound A ∧
      (∑ l, |F.coefficient r l| * (A.test i).path.scale l z.re * (A.test i).path.rate l z.re) ≤ 6 * (A.test i).path.rate r z.re := by
  let a := F.coefficient r s
  let S := ∑ l, |F.coefficient r l|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let τ := a / (4 * (S + 1))
  have ha' : 0 < a := ha
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτS : τ * S ≤ a / 4 := by
    dsimp only [τ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨max (max (4 * bound A / a) 0) (-Real.log τ), fun i sign j z hz far => ?_⟩
  have hs : 4 * bound A / a ≤ (A.test i).path.rate s z.re := ((le_max_left _ _).trans (le_max_left _ _)).trans (far.rate s)
  have hfloor : A.commonBound ≤ a / 4 * ((A.test i).path.scale s z.re * (A.test i).path.rate s z.re) := by
    have hs' := (div_le_iff₀ ha').mp hs
    have hsc : 1 ≤ (A.test i).path.scale s z.re :=
      Real.one_le_exp (((le_max_right _ _).trans (le_max_left _ _)).trans (far.log s))
    have hp := mul_le_mul_of_nonneg_right hsc (rate_pos hz s).le
    have hp' := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ a / 4)
    have : A.commonBound ≤ bound A := le_max_right _ _
    nlinarith
  obtain ⟨h1, h2, h3⟩ := reference_row_bounds A i r s hr ha hzero (after_start hz) hτ hτS
    (fun l hsl => (le_max_right _ _).trans (far.gap s l hsl)) hfloor
  have : A.commonBound ≤ bound A := le_max_right _ _
  simp only [FreePath.scale] at h1 h2
  exact ⟨by linarith, by linarith, h3⟩

/-- Far out, the real parts of all retained logarithms keep their reference values up to a small multiple of the angle at
their own rate. Source: `02-flags.tex:352–364,659–697`; `04-calculus.tex:110–127`. -/
theorem exists_displacement (A : ControlledPacketTests F b R ι) {η : ℝ} (pos : 0 < η) :
    ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain → 0 ≤ signedHeight sign z → Far (A.test i).path L z.re →
      ∀ l, j ≤ l → |(((A.test i).geometry.determination sign j).logarithm l z).re - (A.test i).path.referenceLog l z.re| ≤
        |z.im| * η * (A.test i).path.rate l z.re := by
  suffices each : ∀ l : Fin m, ∀ η : ℝ, 0 < η → ∃ L, ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      0 ≤ signedHeight sign z → Far (A.test i).path L z.re → j ≤ l →
        |(((A.test i).geometry.determination sign j).logarithm l z).re - (A.test i).path.referenceLog l z.re| ≤
          |z.im| * η * (A.test i).path.rate l z.re by
    obtain ⟨L, hL⟩ := exists_level (p := fun (l : Fin m) L => ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      0 ≤ signedHeight sign z → Far (A.test i).path L z.re → j ≤ l →
        |(((A.test i).geometry.determination sign j).logarithm l z).re - (A.test i).path.referenceLog l z.re| ≤
          |z.im| * η * (A.test i).path.rate l z.re)
      (fun l L L' le h i sign j z hz height far => h i sign j z hz height (far.mono le)) fun l => each l η pos
    exact ⟨L, fun i sign j z hz height far l => hL l i sign j z hz height far⟩
  intro l
  induction l using WellFoundedGT.induction with
  | ind l ih =>
  intro η pos
  by_cases free : l ∈ Set.range F.freeNode
  · obtain ⟨a, rfl⟩ := free
    obtain ⟨L, hL⟩ := exists_error A pos
    refine ⟨L, fun i sign j z hz height far hjl => ?_⟩
    refine (free_displacement (A.test i).geometry hz height a hjl).trans ?_
    rw [← abs_im_of_height height]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hL i sign j z hz far) (abs_nonneg _)) (rate_pos hz _).le
  · obtain ⟨s, hls, ha, hzero⟩ := F.leading l free
    let e := min 1 (η / 100)
    have e0 : 0 < e := lt_min one_pos (by positivity)
    have e1 : e ≤ 1 := min_le_left _ _
    have eη : e ≤ η / 100 := min_le_right _ _
    obtain ⟨L₁, h₁⟩ := exists_error A e0
    obtain ⟨L₂, h₂⟩ := exists_row A free ha hzero
    let K := 2 * (1 + bound A) / F.coefficient l s
    have K0 : 0 < K := by have := bound_pos A; dsimp only [K]; positivity
    obtain ⟨L₃, h₃⟩ := exists_slow_child A K K0 e0
    obtain ⟨L₄, h₄⟩ := exists_level (p := fun (x : Fin m) L => l < x → ∀ i sign j z, z ∈ ((A.test i).geometry.room sign j).domain →
      0 ≤ signedHeight sign z → Far (A.test i).path L z.re → j ≤ x →
        |(((A.test i).geometry.determination sign j).logarithm x z).re - (A.test i).path.referenceLog x z.re| ≤
          |z.im| * e * (A.test i).path.rate x z.re)
      (fun x L L' le h lx i sign j z hz height far => h lx i sign j z hz height (far.mono le)) fun x => by
        by_cases lx : l < x
        · obtain ⟨L, hL⟩ := ih x lx e e0
          exact ⟨L, fun _ => hL⟩
        · exact ⟨0, fun h => (lx h).elim⟩
    let N : ℝ := (R.taylorOrder + 2 : ℝ) * A.commonBound
    have N0 : 0 ≤ N := by have := A.commonBound_positive; dsimp only [N]; positivity
    refine ⟨max (max (max L₁ L₂) (max L₃ L₄)) (max (bound A) (2 * N / η)), fun i sign j z hz height far hjl => ?_⟩
    have f₁ := far.mono (((le_max_left L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₂ := far.mono (((le_max_right L₁ L₂).trans (le_max_left _ _)).trans (le_max_left _ _))
    have f₃ := far.mono (((le_max_left L₃ L₄).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₄ := far.mono (((le_max_right L₃ L₄).trans (le_max_right _ _)).trans (le_max_left _ _))
    have f₅ := far.mono ((le_max_left (bound A) (2 * N / η)).trans (le_max_right _ _))
    have f₆ := far.mono ((le_max_right (bound A) (2 * N / η)).trans (le_max_right _ _))
    obtain ⟨lower, _, budget⟩ := h₂ i sign j z hz f₂
    let x := (A.test i).path.referenceLog l z.re
    have x1 : 1 ≤ x := (one_le_bound A).trans (f₅.log l)
    have hv : |z.im| ≤ 1 := abs_im_le_one le_rfl hz f₅
    have small : Real.exp ((A.test i).path.referenceLog s z.re) ≤ K * x ^ 2 := by
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have hx3 : 1 ≤ x ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left hx3 (bound_pos A).le
      dsimp only [K]
      rw [div_mul_eq_mul_div, le_div_iff₀ ha]
      change F.coefficient l s / 2 * _ - _ ≤ x at lower
      nlinarith
    have slow := h₃ i sign j z hz f₃ x s (f₃.log l) (angle_log_le hz hjl) small
    have row := row_displacement free (hjl.trans hls.le) hzero hz hv (h₁ i sign j z hz f₁)
      (fun y hy => h₄ y (hls.trans_le hy) i sign j z hz height f₄ (hjl.trans (hls.le.trans hy))) budget
    have rl := rate_pos hz l
    have noise : N ≤ η / 2 * (A.test i).path.rate l z.re := by
      have := f₆.rate l
      rw [div_le_iff₀ pos] at this
      linarith
    have exp3 : Real.exp e ≤ 3 := (Real.exp_le_exp.mpr e1).trans (Real.exp_one_lt_d9.le.trans (by norm_num))
    have factor : Real.exp e * e + (1 + e) ^ 2 * |z.im| * (A.test i).path.rate s z.re / 2 ≤ 5 * e := by
      have h1 : Real.exp e * e ≤ 3 * e := mul_le_mul_of_nonneg_right exp3 e0.le
      have h2 : (1 + e) ^ 2 ≤ 4 := by nlinarith
      have h3 : (1 + e) ^ 2 * (|z.im| * (A.test i).path.rate s z.re) ≤ 4 * e :=
        mul_le_mul h2 slow (mul_nonneg (abs_nonneg _) (rate_pos hz s).le) (by norm_num)
      nlinarith
    refine row.trans ?_
    have v0 := abs_nonneg z.im
    have h1 := mul_le_mul_of_nonneg_left factor (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) v0) rl.le)
    have h2 := mul_le_mul_of_nonneg_left noise v0
    have h3 := mul_le_mul_of_nonneg_left eη (mul_nonneg v0 rl.le)
    dsimp only [N] at h2
    nlinarith

#print axioms free_displacement
#print axioms exists_displacement

end Hilbert16.CleanRoom.ScaleLoss
