import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-!
# A uniform lower bound on the good collars

The good-contour equation fixes a positive cosine margin. The quarter-width
collar and the vertical phase derivative preserve half that margin. The
common geometry-error modulus then gives one threshold for every member
and every band.
Source: 03-separation.tex:1074–1099,1335–1355; 02-flags.tex:581–597.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

private theorem exp_log_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {z : ℂ}
    (hz : z ∈ (G.room sign j).domain) :
    Real.exp (P.referenceLog j z.re) * Real.exp (-G.error.value z.re) ≤
      Real.exp (((G.determination sign j).logarithm j z).re) := by
  have hreal := G.angular_real sign j j z le_rfl hz
  have hlow : P.referenceLog j z.re - G.error.value z.re ≤
      ((G.determination sign j).logarithm j z).re := by
    linarith [(abs_le.mp hreal).1]
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hlow])

private theorem quarter_collar_is_thin (rate epsilon width error : ℝ)
    (hrate : 0 < rate) (hε : 0 ≤ epsilon) (herr : 0 ≤ error) (herror : error ≤ 1 / 100)
    (hwidth : width ≤ epsilon / (4 * rate ^ 2)) :
    (1 + error) * rate * width ≤ epsilon / (2 * rate) := by
  have hK : 0 ≤ (1 + error) * rate := by nlinarith
  have h1 : (1 + error) * rate * width ≤
      (1 + error) * rate * (epsilon / (4 * rate ^ 2)) :=
    mul_le_mul_of_nonneg_left hwidth hK
  have h2 : (1 + error) * rate * (epsilon / (4 * rate ^ 2)) =
      (1 + error) * epsilon / (4 * rate) := by
    have hrate0 : rate ≠ 0 := hrate.ne'
    field_simp [hrate0]
  have hcoeff : (1 + error) / 4 ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have h3 : (1 + error) * epsilon / (4 * rate) ≤ epsilon / (2 * rate) := by
    have hquot : 0 ≤ epsilon / rate := div_nonneg hε hrate.le
    calc (1 + error) * epsilon / (4 * rate)
        = ((1 + error) / 4) * (epsilon / rate) := by ring
      _ ≤ (1 / 2) * (epsilon / rate) := mul_le_mul_of_nonneg_right hcoeff hquot
      _ = epsilon / (2 * rate) := by ring
  calc (1 + error) * rate * width
      ≤ (1 + error) * rate * (epsilon / (4 * rate ^ 2)) := h1
    _ = (1 + error) * epsilon / (4 * rate) := h2
    _ ≤ epsilon / (2 * rate) := h3

private theorem signedPhase_abs_diff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u v good : ℝ}
    (hu : (G.room sign j).start < u)
    (hv : v ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u))
    (hgood : good ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
    |signedPhase G sign j j u v - signedPhase G sign j j u good| ≤
      (1 + G.error.value u) * P.rate j u * |v - good| := by
  by_cases hvg : v = good
  · simp [hvg]
  · let φ := signedPhase G sign j j u
    let φ' : ℝ → ℝ := fun t =>
      fderiv ℝ (fun w => ((G.determination sign j).logarithm j w).im)
        (atHeight sign u t) Complex.I
    let a := min v good
    let b := max v good
    have hab : a < b := by
      rcases lt_trichotomy v good with h | h | h
      · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
      · exact absurd h hvg
      · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
    have hlower : (G.room sign j).lower u < a := by
      rw [lt_min_iff]
      exact ⟨hv.1, hgood.1⟩
    have hupper : b < (G.room sign j).upper u := by
      rw [max_lt_iff]
      exact ⟨hv.2, hgood.2⟩
    have hseg (t : ℝ) (ht : t ∈ Icc a b) :
        t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u) :=
      ⟨lt_of_lt_of_le hlower ht.1, lt_of_le_of_lt ht.2 hupper⟩
    have hdom (t : ℝ) (ht : t ∈ Ioo ((G.room sign j).lower u) ((G.room sign j).upper u)) :
        atHeight sign u t ∈ (G.room sign j).domain :=
      (atHeight_mem_band_iff _ _ _).mpr ⟨hu, ht.1, ht.2⟩
    have hcont : ContinuousOn φ (Icc a b) := by
      intro t ht
      simpa [φ] using
        (hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ht))).continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t := by
      intro t ht
      simpa [φ, φ'] using
        hasDerivAt_signedPhase G (l := j) (hdom t (hseg t ⟨ht.1.le, ht.2.le⟩))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hab hcont hderiv
    have hc_dom : atHeight sign u c ∈ (G.room sign j).domain :=
      hdom c (hseg c ⟨hc.1.le, hc.2.le⟩)
    have hspeed := G.angular_speed sign j j (atHeight sign u c) le_rfl hc_dom
    rw [atHeight_re] at hspeed
    have hφ' : |φ' c| ≤ (1 + G.error.value u) * P.rate j u := by
      have habs : |φ' c - P.rate j u| ≤ G.error.value u * P.rate j u := by
        simpa [φ'] using hspeed
      have hrate_nonneg : 0 ≤ P.rate j u := (G.rates_positive sign j u hu).le
      calc |φ' c| = |(φ' c - P.rate j u) + P.rate j u| := by rw [sub_add_cancel]
        _ ≤ |φ' c - P.rate j u| + |P.rate j u| := abs_add_le _ _
        _ ≤ G.error.value u * P.rate j u + P.rate j u :=
            add_le_add habs (le_of_eq (abs_of_nonneg hrate_nonneg))
        _ = (1 + G.error.value u) * P.rate j u := by ring
    have hmul : φ' c * (b - a) = φ b - φ a := by
      rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hslope
      exact hslope
    have hdiff : |φ b - φ a| ≤ (1 + G.error.value u) * P.rate j u * (b - a) := by
      rw [← hmul, abs_mul, abs_of_pos (sub_pos.mpr hab)]
      exact mul_le_mul_of_nonneg_right hφ' (sub_nonneg.mpr hab.le)
    have hspan : |v - good| = b - a := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h,
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h,
          abs_of_nonneg (sub_nonneg.mpr h)]
    have hphase : |φ v - φ good| = |φ b - φ a| := by
      rcases le_total v good with h | h
      · rw [show a = v from min_eq_left h, show b = good from max_eq_right h, abs_sub_comm]
      · rw [show a = good from min_eq_right h, show b = v from max_eq_left h]
    calc |φ v - φ good| = |φ b - φ a| := hphase
      _ ≤ (1 + G.error.value u) * P.rate j u * (b - a) := hdiff
      _ = (1 + G.error.value u) * P.rate j u * |v - good| := by rw [hspan]

private theorem collar_scale_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re)) :
    Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 ≤
      ((G.determination sign j).scale j z).re := by
  let room := G.room sign j
  have hstart : room.start < z.re := hz.1.1
  let u := z.re
  let v := signedHeight sign z
  let good := room.good u
  have hord := room.ordered u hstart
  have hcolw : 0 < room.collarWidth u := room.collar_positive u hstart
  have hsidew : 0 < room.sideWidth u := room.side_positive u hstart
  have hvabs := abs_lt.mp hz.2
  have hv_mem : v ∈ Ioo (room.lower u) (room.upper u) := by
    constructor <;> linarith
  have hgood_mem : good ∈ Ioo (room.lower u) (room.upper u) := by
    constructor <;> linarith
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hstart
  have herr : 0 ≤ G.error.value u := G.error.nonnegative u
  have hosc := signedPhase_abs_diff G sign j hstart hv_mem hgood_mem
  have hK : 0 < (1 + G.error.value u) * P.rate j u := by nlinarith
  have hphase : |signedPhase G sign j j u v - signedPhase G sign j j u good| <
      G.epsilon j / (2 * P.rate j u) := by
    calc |signedPhase G sign j j u v - signedPhase G sign j j u good|
        ≤ (1 + G.error.value u) * P.rate j u * |v - good| := hosc
      _ < (1 + G.error.value u) * P.rate j u * room.collarWidth u :=
          mul_lt_mul_of_pos_left hz.2 hK
      _ ≤ G.epsilon j / (2 * P.rate j u) := hthin
  have hcos_phase (t : ℝ) : Real.cos (signedPhase G sign j j u t) =
      Real.cos (((G.determination sign j).logarithm j (atHeight sign u t)).im) := by
    cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (signedPhase G sign j j u good) =
      G.epsilon j / P.rate j u := by
    rw [hcos_phase good]
    exact G.good_equation sign j u hstart
  have hlip := Real.abs_cos_sub_cos_le
    (signedPhase G sign j j u v) (signedPhase G sign j j u good)
  have hcos_v : G.epsilon j / (2 * P.rate j u) ≤
      Real.cos (signedPhase G sign j j u v) := by
    set Δ : ℝ := signedPhase G sign j j u v - signedPhase G sign j j u good
    have hdrop : Real.cos (signedPhase G sign j j u good) - |Δ| ≤
        Real.cos (signedPhase G sign j j u v) := by
      linarith [(abs_le.mp hlip).1]
    have hΔ : |Δ| ≤ G.epsilon j / (2 * P.rate j u) := hphase.le
    have hhalf : G.epsilon j / (2 * P.rate j u) ≤
        G.epsilon j / P.rate j u - |Δ| := by
      have hsub : G.epsilon j / P.rate j u - G.epsilon j / (2 * P.rate j u) =
          G.epsilon j / (2 * P.rate j u) := by ring
      linarith [hsub]
    rw [hcos_good] at hdrop
    linarith [hdrop, hhalf]
  have hz_at : z = atHeight sign u v := (atHeight_signedHeight sign z).symm
  have hcos_im : G.epsilon j / (2 * P.rate j u) ≤
      Real.cos (((G.determination sign j).logarithm j z).im) := by
    rw [hz_at, ← hcos_phase v]
    exact hcos_v
  have hexp := exp_log_re_lower G sign j hz.1
  rw [BandDetermination.scale, Complex.exp_re]
  calc Real.exp (-G.error.value u) * G.epsilon j * P.joinCost j u / 2
      = Real.exp (P.referenceLog j u) * Real.exp (-G.error.value u) *
          (G.epsilon j / (2 * P.rate j u)) := by
        rw [FreePath.joinCost, FreePath.scale]; ring
    _ ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          (G.epsilon j / (2 * P.rate j u)) := by
        have hden : 0 < 2 * P.rate j u := mul_pos (by norm_num) hrate
        exact mul_le_mul_of_nonneg_right hexp
          (div_nonneg (G.epsilon_positive j).le hden.le)
    _ ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          Real.cos (((G.determination sign j).logarithm j z).im) :=
        mul_le_mul_of_nonneg_left hcos_im (Real.exp_pos _).le

/-- A small geometry error preserves a quarter of the actual collar precision. -/
theorem leaf_collar_scale_lower_of_error {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ (G.room sign p).collar)
    (herror : G.error.value z.re ≤ 1 / 100) :
    G.epsilon p * P.joinCost p z.re / 4 ≤ ((G.determination sign p).scale p z).re := by
  have hrate : 0 < P.rate p z.re := G.rates_positive sign p z.re hz.1.1
  have hthin := quarter_collar_is_thin (P.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hrate
    (G.epsilon_positive p).le (G.error.nonnegative z.re) herror
    (G.collar_width_quarter sign p z.re hz.1.1)
  have hbase := collar_scale_re_lower G sign p z hz hthin
  have hexp : (1 : ℝ) / 2 ≤ Real.exp (-G.error.value z.re) := by
    linarith [Real.add_one_le_exp (-G.error.value z.re)]
  have hJ : 0 < P.joinCost p z.re := div_pos (Real.exp_pos _) hrate
  have hnonneg : 0 ≤ G.epsilon p * P.joinCost p z.re / 2 :=
    div_nonneg (mul_nonneg (G.epsilon_positive p).le hJ.le) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hexp hnonneg
  nlinarith

/-- One numerical threshold gives the same collar lower bound on every
member and every band of the original controlled family. -/
theorem leaf_collar_scale_lower {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p z, z ∈ ((A.test i).geometry.room sign p).collar →
        H.Ready (A.test i).path z.re →
        (A.test i).geometry.epsilon p * (A.test i).path.joinCost p z.re / 4 ≤
          (((A.test i).geometry.determination sign p).scale p z).re := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 ((1 : ℝ) / 100) (by norm_num))
  obtain ⟨H, hH, htime⟩ := leaf_absolute_time_threshold A U
  refine ⟨H, hH, ?_⟩
  intro i sign p z hz hready
  exact leaf_collar_scale_lower_of_error (A.test i).geometry sign p z hz
    ((A.geometry_error_bound i z.re ((A.test i).cut_le_re_of_mem_room hz.1)).trans (hU z.re (htime i sign p z hz.1 hready)).le)
/-- The phase oscillation on a quarter-width collar is at most half
of the good-contour cosine margin. -/
theorem leaf_collar_phase_oscillation_of_error {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (p : Fin m)
    (z : ℂ) (hz : z ∈ (G.room sign p).collar)
    (herror : G.error.value z.re ≤ 1 / 100) :
    |signedPhase G sign p p z.re (signedHeight sign z) -
      signedPhase G sign p p z.re ((G.room sign p).good z.re)| ≤
        G.epsilon p / (2 * P.rate p z.re) := by
  have hord := (G.room sign p).ordered z.re hz.1.1
  have hv := abs_lt.mp hz.2
  have hw := (G.room sign p).collar_positive z.re hz.1.1
  have hs := (G.room sign p).side_positive z.re hz.1.1
  have hvmem : signedHeight sign z ∈
      Ioo ((G.room sign p).lower z.re) ((G.room sign p).upper z.re) := by
    constructor <;> linarith
  have hgmem : (G.room sign p).good z.re ∈
      Ioo ((G.room sign p).lower z.re) ((G.room sign p).upper z.re) := by
    constructor <;> linarith
  have hr := G.rates_positive sign p z.re hz.1.1
  have hosc := signedPhase_abs_diff G sign p hz.1.1 hvmem hgmem
  have hthin := quarter_collar_is_thin (P.rate p z.re) (G.epsilon p)
    ((G.room sign p).collarWidth z.re) (G.error.value z.re) hr
    (G.epsilon_positive p).le (G.error.nonnegative z.re) herror
    (G.collar_width_quarter sign p z.re hz.1.1)
  exact hosc.trans ((mul_le_mul_of_nonneg_left hz.2.le
    (mul_nonneg (by linarith [G.error.nonnegative z.re]) hr.le)).trans hthin)


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
