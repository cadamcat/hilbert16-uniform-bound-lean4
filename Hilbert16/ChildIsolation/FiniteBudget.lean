import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PacketCalculus.AmbientJetBounds
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.Retest.JetProduct
import Hilbert16.Separation.GoodPhase
/-
Finite child isolation: collar geometry and the scalar transition identity.

On a good collar the fringe contains the collar, a fixed comparison constant
admits a positive margin that absorbs finitely many earlier gaps, and that
margin turns the collar scale bound into a multiplier of one quarter of the
child precision. The good-contour equation gives a matching lower bound for
the real part of the own scale, of order `epsilon * joinCost`, and the same
order persists through a collar thin enough that the vertical phase moves by
at most half the good cosine. The isolation formula is the scaled transition
remainder plus the children other than the selected exponent. Every
independent jet of that formula is the ambient jet of the scaled prefix
minus the selected child, read on local atom representatives.
Source: 03-separation.tex:132–147,1065–1116.
-/
noncomputable section

namespace Hilbert16.ChildIsolation

open Classical
open Set
open Hilbert16.Blueprint
open Hilbert16.Separation

/-- The open good collar lies in the owning fringe. The outer edge of the
collar stays strictly inside the side by the room ordering. -/
theorem BandRoom.collar_subset_fringe {sign : Bool} (B : BandRoom sign) :
    B.collar ⊆ B.fringe := by
  intro z hz
  refine ⟨hz.1, ?_, ?_⟩
  · have hleft : -(B.collarWidth z.re) < signedHeight sign z - B.good z.re :=
      (abs_lt.mp hz.2).1
    linarith
  · have hstart : B.start < z.re := hz.1.1
    have hright : signedHeight sign z - B.good z.re < B.collarWidth z.re :=
      (abs_lt.mp hz.2).2
    have hside : B.good z.re + B.collarWidth z.re < B.side z.re := by
      have hord := B.ordered z.re hstart
      have hwidth : 0 < B.sideWidth z.re := B.side_positive z.re hstart
      linarith
    linarith

/-- A fixed positive comparison constant and finitely many positive precisions
admit a margin absorbing every gap. The constant is an input: a later test
does not determine it. -/
theorem exists_absorbing_collar_epsilon (earlier : Set ℝ) (hfin : earlier.Finite)
    (a constant : ℝ) (hconst : 0 < constant) (precision : ℝ → ℝ)
    (hprec : ∀ c ∈ earlier, 0 < precision c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c ∈ earlier, |a - c| * constant * ε ≤ precision c / 4 := by
  classical
  let denom : ℝ → ℝ := fun c => 4 * (|a - c| * constant + 1)
  have hdenom : ∀ c, 0 < denom c := by
    intro c
    have hnonneg : 0 ≤ |a - c| * constant := by positivity
    have hstep : 0 < |a - c| * constant + 1 := by linarith
    exact mul_pos (by norm_num) hstep
  by_cases hne : hfin.toFinset.Nonempty
  · let budget : Finset ℝ := hfin.toFinset.image fun c => precision c / denom c
    have hbudget : budget.Nonempty := by
      obtain ⟨c, hc⟩ := hne
      exact ⟨precision c / denom c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
    let ε : ℝ := budget.min' hbudget
    have hεpos : 0 < ε := by
      have hmin : 0 < budget.min' hbudget := by
        obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp (budget.min'_mem hbudget)
        rw [← heq]
        exact div_pos (hprec c (hfin.mem_toFinset.mp hc)) (hdenom c)
      simpa [ε] using hmin
    refine ⟨ε, hεpos, ?_⟩
    intro c hc
    have hcF : c ∈ hfin.toFinset := hfin.mem_toFinset.mpr hc
    have hle : ε ≤ precision c / denom c :=
      Finset.min'_le budget (precision c / denom c)
        (Finset.mem_image.mpr ⟨c, hcF, rfl⟩)
    have hnum : 0 ≤ |a - c| * constant := by positivity
    have hmul : |a - c| * constant * ε ≤
        |a - c| * constant * (precision c / denom c) :=
      mul_le_mul_of_nonneg_left hle hnum
    have hfrac : |a - c| * constant / denom c ≤ 1 / 4 := by
      have hpos : (0 : ℝ) < 4 * (|a - c| * constant + 1) := by positivity
      rw [show denom c = 4 * (|a - c| * constant + 1) from rfl,
        div_le_div_iff₀ hpos (by norm_num)]
      nlinarith
    calc |a - c| * constant * ε
        ≤ |a - c| * constant * (precision c / denom c) := hmul
      _ = precision c * (|a - c| * constant / denom c) := by ring
      _ ≤ precision c * (1 / 4) :=
          mul_le_mul_of_nonneg_left hfrac (hprec c hc).le
      _ = precision c / 4 := by ring
  · refine ⟨1, by norm_num, ?_⟩
    intro c hc
    exact absurd ⟨c, hfin.mem_toFinset.mpr hc⟩ hne

/-- An epsilon ceiling alone does not bound `constant * epsilon`. -/
theorem constant_epsilon_product_escapes_ceiling (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ constant epsilon : ℝ, 0 < constant ∧ 0 < epsilon ∧ epsilon ≤ δ ∧
      η < constant * epsilon := by
  refine ⟨(η + 1) / δ, δ, ?_, hδ, le_rfl, ?_⟩
  · exact div_pos (by linarith) hδ
  · have hmul : (η + 1) / δ * δ = η + 1 := by field_simp
    linarith

/-- On a collar, a nonnegative gap times the scale's real part spends at most
the allotted fraction of the join cost. -/
theorem collar_scale_absorbs_gap {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) (gap precision : ℝ) (hgap : 0 ≤ gap)
    (habs : gap * G.constant * G.epsilon j ≤ precision / 4) :
    gap * ((G.determination sign j).scale j z).re ≤
      precision / 4 * P.joinCost j z.re := by
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hjoin : 0 ≤ P.joinCost j z.re := (div_pos (Real.exp_pos _) hrate).le
  have hRe := G.good_cost sign j z hz
  calc gap * ((G.determination sign j).scale j z).re
      ≤ gap * (G.constant * G.epsilon j * P.joinCost j z.re) :=
        mul_le_mul_of_nonneg_left hRe hgap
    _ = (gap * G.constant * G.epsilon j) * P.joinCost j z.re := by ring
    _ ≤ (precision / 4) * P.joinCost j z.re :=
        mul_le_mul_of_nonneg_right habs hjoin

/-- The same collar bound controls the modulus of the complex exponential
multiplier. -/
theorem collar_multiplier_norm_le {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) (gap precision : ℝ) (hgap : 0 ≤ gap)
    (habs : gap * G.constant * G.epsilon j ≤ precision / 4) :
    ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z)‖ ≤
      Real.exp (precision / 4 * P.joinCost j z.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  exact Real.exp_le_exp.mpr (collar_scale_absorbs_gap G sign j z hz gap precision hgap habs)

/-- On a collar the own scale has nonnegative real part. The retained buffer
is a ratio of the positive path scale. -/
theorem collar_own_scale_real_nonneg {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) :
    0 ≤ ((G.determination sign j).scale j z).re := by
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hret := G.retained_buffer sign j j z le_rfl hz.1
  have href : 1 < P.referenceLog j z.re := G.reference_positive sign j j z.re hstart
  have hden : 0 < (1 + P.referenceLog j z.re) ^ G.bufferPower := pow_pos (by linarith) _
  exact (div_nonneg (Real.exp_pos _).le hden.le).trans hret

/-- The real logarithm stays within the vanishing error of the path logarithm,
so its exponential is at least the path scale times `exp(-error)`. -/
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

private theorem good_height_mem_domain {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) :
    atHeight sign u (room.good u) ∈ room.domain := by
  refine (atHeight_mem_band_iff room u (room.good u)).mpr ?_
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

/-- On the good contour the phase equation is `cos = epsilon / rate`, and the
real logarithm is at least the path logarithm minus the vanishing error. -/
theorem good_contour_scale_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) {u : ℝ}
    (hu : (G.room sign j).start < u) :
    Real.exp (-G.error.value u) * G.epsilon j * P.joinCost j u ≤
      ((G.determination sign j).scale j
        (atHeight sign u ((G.room sign j).good u))).re := by
  have hz := good_height_mem_domain (G.room sign j) hu
  have hexp := exp_log_re_lower G sign j hz
  have hzre := atHeight_re sign u ((G.room sign j).good u)
  simp only [hzre] at hexp
  have hcos := G.good_equation sign j u hu
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hu
  rw [BandDetermination.scale, Complex.exp_re, hcos]
  calc Real.exp (-G.error.value u) * G.epsilon j * P.joinCost j u
      = Real.exp (P.referenceLog j u) * Real.exp (-G.error.value u) *
          (G.epsilon j / P.rate j u) := by
        rw [FreePath.joinCost, FreePath.scale]; ring
    _ ≤ Real.exp (((G.determination sign j).logarithm j
          (atHeight sign u ((G.room sign j).good u))).re) *
          (G.epsilon j / P.rate j u) :=
        mul_le_mul_of_nonneg_right hexp
          (div_nonneg (G.epsilon_positive j).le hrate.le)

/-- A collar of width at most `epsilon / (4 * rate ^ 2)`, with error at most
one percent, moves the vertical phase by at most half the good cosine. -/
theorem quarter_collar_is_thin (rate epsilon width error : ℝ)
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

/-- Between two heights in one vertical slice, the owning phase changes at
most at speed `(1 + error) * rate`. -/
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

/-- On a collar whose phase can move by at most half the good cosine, the own
scale keeps at least half the good-contour lower bound. -/
theorem collar_scale_re_lower {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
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

/-- A nonpositive gap turns a lower bound on the real part into an upper bound
on the exponential multiplier. -/
theorem negative_gap_multiplier_norm_le (gap margin join : ℝ) (Z : ℂ)
    (hgap : gap ≤ 0) (hRe : margin * join ≤ Z.re) :
    ‖Complex.exp ((gap : ℂ) * Z)‖ ≤ Real.exp (gap * margin * join) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
  exact Real.exp_le_exp.mpr <| by
    simpa [mul_assoc] using mul_le_mul_of_nonpos_left hRe hgap

/-- A transition tail `exp(-budget * Re)` scaled by `exp(exponent * Z)` decays
by the surplus budget times any lower bound on the real part. -/
theorem scaled_remainder_norm_le (budget exponent margin join : ℝ) (Z tail : ℂ)
    (hbudget : exponent ≤ budget) (hRe : margin * join ≤ Z.re)
    (htail : ‖tail‖ ≤ Real.exp (-budget * Z.re)) :
    ‖Complex.exp ((exponent : ℂ) * Z) * tail‖ ≤
      Real.exp (-(budget - exponent) * margin * join) := by
  have hcoef : exponent - budget ≤ 0 := by linarith
  have hRe' : (exponent - budget) * Z.re ≤ (exponent - budget) * (margin * join) :=
    mul_le_mul_of_nonpos_left hRe hcoef
  calc ‖Complex.exp ((exponent : ℂ) * Z) * tail‖
      ≤ ‖Complex.exp ((exponent : ℂ) * Z)‖ * ‖tail‖ := norm_mul_le _ _
    _ ≤ Real.exp (exponent * Z.re) * Real.exp (-budget * Z.re) := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = Real.exp ((exponent - budget) * Z.re) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((exponent - budget) * (margin * join)) := Real.exp_le_exp.mpr hRe'
    _ = Real.exp (-(budget - exponent) * margin * join) := by
        congr 1; ring

/-- The same tail bound with a nonnegative constant prefactor. -/
theorem scaled_remainder_const_norm_le (budget exponent margin join K : ℝ) (Z tail : ℂ)
    (hbudget : exponent ≤ budget) (hRe : margin * join ≤ Z.re) (hK : 0 ≤ K)
    (htail : ‖tail‖ ≤ K * Real.exp (-budget * Z.re)) :
    ‖Complex.exp ((exponent : ℂ) * Z) * tail‖ ≤
      K * Real.exp (-(budget - exponent) * margin * join) := by
  have hcoef : exponent - budget ≤ 0 := by linarith
  have hRe' : (exponent - budget) * Z.re ≤ (exponent - budget) * (margin * join) :=
    mul_le_mul_of_nonpos_left hRe hcoef
  have hprod : Real.exp (exponent * Z.re) * (K * Real.exp (-budget * Z.re)) =
      K * Real.exp ((exponent - budget) * Z.re) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 1
    ring
  calc ‖Complex.exp ((exponent : ℂ) * Z) * tail‖
      ≤ ‖Complex.exp ((exponent : ℂ) * Z)‖ * ‖tail‖ := norm_mul_le _ _
    _ ≤ Real.exp (exponent * Z.re) * (K * Real.exp (-budget * Z.re)) := by
        rw [Complex.norm_exp, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _ = K * Real.exp ((exponent - budget) * Z.re) := hprod
    _ ≤ K * Real.exp ((exponent - budget) * (margin * join)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hRe') hK
    _ = K * Real.exp (-(budget - exponent) * margin * join) := by
        congr 1
        ring

/-- On a thin collar the half-contour lower bound is a legal margin for the
scaled transition tail. -/
theorem thin_collar_scaled_remainder {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re))
    (budget exponent : ℝ) (hbudget : exponent ≤ budget) (tail : ℂ)
    (htail : ‖tail‖ ≤ Real.exp
        (-budget * ((G.determination sign j).scale j z).re)) :
    ‖Complex.exp ((exponent : ℂ) * (G.determination sign j).scale j z) * tail‖ ≤
      Real.exp (-(budget - exponent) *
        (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re) := by
  have hlower := collar_scale_re_lower G sign j z hz hthin
  have hRe : (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re ≤
      ((G.determination sign j).scale j z).re := by
    calc (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re
        = Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 := by ring
      _ ≤ _ := hlower
  exact scaled_remainder_norm_le budget exponent
    (Real.exp (-G.error.value z.re) * G.epsilon j / 2) (P.joinCost j z.re)
    ((G.determination sign j).scale j z) tail hbudget hRe htail

/-- On a thin collar the scaled tail keeps a nonnegative constant prefactor. -/
theorem thin_collar_scaled_remainder_const {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re))
    (budget exponent K : ℝ) (hbudget : exponent ≤ budget) (hK : 0 ≤ K) (tail : ℂ)
    (htail : ‖tail‖ ≤ K * Real.exp
        (-budget * ((G.determination sign j).scale j z).re)) :
    ‖Complex.exp ((exponent : ℂ) * (G.determination sign j).scale j z) * tail‖ ≤
      K * Real.exp (-(budget - exponent) *
        (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re) := by
  have hlower := collar_scale_re_lower G sign j z hz hthin
  have hRe : (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re ≤
      ((G.determination sign j).scale j z).re := by
    calc (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re
        = Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 := by ring
      _ ≤ _ := hlower
  exact scaled_remainder_const_norm_le budget exponent
    (Real.exp (-G.error.value z.re) * G.epsilon j / 2) (P.joinCost j z.re) K
    ((G.determination sign j).scale j z) tail hbudget hRe hK htail

/-- On a thin collar a nonpositive gap decays by half the good-contour margin. -/
theorem thin_collar_negative_gap {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re))
    (gap : ℝ) (hgap : gap ≤ 0) :
    ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z)‖ ≤
      Real.exp (gap * (Real.exp (-G.error.value z.re) * G.epsilon j / 2) *
        P.joinCost j z.re) := by
  have hlower := collar_scale_re_lower G sign j z hz hthin
  have hRe : (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re ≤
      ((G.determination sign j).scale j z).re := by
    calc (Real.exp (-G.error.value z.re) * G.epsilon j / 2) * P.joinCost j z.re
        = Real.exp (-G.error.value z.re) * G.epsilon j * P.joinCost j z.re / 2 := by ring
      _ ≤ _ := hlower
  simpa [mul_assoc] using negative_gap_multiplier_norm_le gap
    (Real.exp (-G.error.value z.re) * G.epsilon j / 2) (P.joinCost j z.re)
    ((G.determination sign j).scale j z) hgap hRe

/-- A nonpositive gap on a thin collar multiplies a raw jet by a decaying factor. -/
theorem thin_collar_negative_gap_mul {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar)
    (hthin : (1 + G.error.value z.re) * P.rate j z.re *
        (G.room sign j).collarWidth z.re ≤
          G.epsilon j / (2 * P.rate j z.re))
    (gap : ℝ) (hgap : gap ≤ 0) (raw : ℂ) :
    ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z) * raw‖ ≤
      Real.exp (gap * (Real.exp (-G.error.value z.re) * G.epsilon j / 2) *
        P.joinCost j z.re) * ‖raw‖ := by
  have hmul := thin_collar_negative_gap G sign j z hz hthin gap hgap
  calc ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z) * raw‖
      ≤ ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z)‖ * ‖raw‖ :=
        norm_mul_le _ _
    _ ≤ Real.exp (gap * (Real.exp (-G.error.value z.re) * G.epsilon j / 2) *
          P.joinCost j z.re) * ‖raw‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)

/-- Spending one quarter of the precision leaves a three-quarter decay. -/
theorem absorbed_quarter_decay (precision join : ℝ) :
    Real.exp (precision / 4 * join) * Real.exp (-precision * join) =
      Real.exp (-(3 / 4) * precision * join) := by
  rw [← Real.exp_add]
  congr 1
  ring

private theorem eval_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map fun f => f.eval v x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons]
    rw [← PacketFormula.sum, ih]

/-- Scalar value of the selected-child isolation formula. -/
theorem childIsolationFormula_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (x : ComplexSpace (n + k)) :
    (childIsolationFormula C sign p ell a).eval v x =
      Complex.exp ((a : ℂ) * Complex.exp (v (.logarithm sign p p) x)) *
        v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x -
      v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)) x := by
  unfold childIsolationFormula PacketFormula.sub PacketFormula.neg
  simp only [PacketFormula.eval]
  ring

/-- The empty derivative word of a formula evaluation is the scalar value
of the formula at the test input. -/
theorem formulaEvaluation_empty_jet {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet [] z = f.eval v (T.input z) := by
  obtain ⟨_W, v, _, _, _, _, hjet⟩ := S.local_formula z hz
  exact ⟨v, by simpa [complexIndependentJet] using hjet []⟩

/-- The scalar formula value uses the undifferentiated jets of its atoms. -/
theorem formulaEvaluation_empty_at_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D) :
    ∃ v : PacketAtom C → ComplexSpace (n + k) → ℂ,
      S.jet [] z = f.eval v (T.input z) ∧
        ∀ a ∈ f.atoms, v a (T.input z) = (a.evaluation E).jet [] z := by
  obtain ⟨W, v, _, hzW, hatoms, _, hjet⟩ := S.local_formula z hz
  refine ⟨v, by simpa [complexIndependentJet] using hjet [], ?_⟩
  intro a ha
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms a ha
  have hin : T.input z ∈ a.function.domain r := hWdom hzW
  have hrep := Hilbert16.PacketCalculus.evaluation_jet_at_representative
    (a.evaluation E) (S.atom_domains a ha hz) ⟨r, hin, htag⟩ []
  have hrep' : (a.evaluation E).jet [] z = a.function.value r (T.input z) := by
    simpa [complexIndependentJet] using hrep
  rw [heq hzW, ← hrep']

/-- A formula evaluation on a larger set restricts to any subset. -/
def formulaEvaluation_subset {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D D' : Set ℂ} (S : FormulaEvaluation E f D) (hsub : D' ⊆ D) :
    FormulaEvaluation E f D' where
  atom_domains := fun a ha => hsub.trans (S.atom_domains a ha)
  jet := S.jet
  local_formula := fun z hz => S.local_formula z (hsub hz)

/-- The undifferentiated isolation jet is the scaled prefix minus the selected child. -/
theorem childIsolation_empty_scalar {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      Complex.exp ((a : ℂ) * Complex.exp ((E.logarithm sign p p).jet [] z)) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv, childIsolationFormula_eval]
  have hlog : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefix : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  rw [hatom _ hlog, hatom _ hprefix, hatom _ hchild]
  simp [PacketAtom.evaluation]

/-- On the level-`p` collar the logarithm jet is the geometric scale. -/
theorem childIsolation_empty_geometric {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a)
      (T.geometry.room sign p).collar) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign p).collar) :
    S.jet [] z =
      Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
        (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
      (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z := by
  rw [childIsolation_empty_scalar sign p ell a S hz,
    E.logarithm_identity sign p p z hz.1, BandDetermination.scale]

/-- Read every undifferentiated atom jet as a constant ambient value. -/
private def atomJetReading {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T) (z : ℂ) :
    PacketAtom C → ComplexSpace (n + k) → ℂ :=
  fun a _ => (a.evaluation E).jet [] z

private theorem childIsolation_jet_eq_reading {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      (childIsolationFormula C sign p ell a).eval (atomJetReading E z) (T.input z) := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv, childIsolationFormula_eval, childIsolationFormula_eval]
  have hlog : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefix : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  rw [hatom _ hlog, hatom _ hprefix, hatom _ hchild]
  simp [atomJetReading, PacketAtom.evaluation]

private theorem scaled_child_factor {Z : ℂ} {a t : ℝ} :
    Complex.exp ((a : ℂ) * Z) * Complex.exp ((-(t : ℂ)) * Z) =
      Complex.exp (((a - t : ℝ) : ℂ) * Z) := by
  rw [← Complex.exp_add]
  congr 1
  have hsub : ((a - t : ℝ) : ℂ) = (a : ℂ) + -(t : ℂ) := by
    simp [sub_eq_add_neg]
  calc (a : ℂ) * Z + (-(t : ℂ)) * Z
      = ((a : ℂ) + -(t : ℂ)) * Z := by ring
    _ = ((a - t : ℝ) : ℂ) * Z := by rw [← hsub]

private theorem transition_eval {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (α : Space p.val) (terms : List ℝ) (x : ComplexSpace (n + k)) :
    (PacketFormula.transition sign p α terms).eval v x =
      v (.raw sign ⟨p.castSucc, α⟩) x -
        (terms.map fun (t : ℝ) =>
          Complex.exp ((-(t : ℂ)) * Complex.exp (v (.logarithm sign p p) x)) *
            v (.raw sign (PacketLabel.child p α t)) x).sum := by
  simp only [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.eval, eval_sum, List.map_map, Function.comp_def]
  ring

private theorem list_mul_sum (c : ℂ) (xs : List ℂ) :
    c * xs.sum = (xs.map (fun z => c * z)).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, mul_add, ih]

private theorem filter_ne_of_not_mem {a : ℝ} {l : List ℝ} (h : a ∉ l) :
    l.filter (· ≠ a) = l := by
  rw [List.filter_eq_self]
  intro c hc
  exact decide_eq_true (fun hca => h (hca ▸ hc))

private theorem filter_cons_ne {a t : ℝ} {ts : List ℝ} (ht : t ≠ a) :
    (t :: ts).filter (· ≠ a) = t :: ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_true ht]
  rfl

private theorem filter_cons_eq {a : ℝ} {ts : List ℝ} :
    (a :: ts).filter (· ≠ a) = ts.filter (· ≠ a) := by
  rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
  rfl

private theorem sum_selected_split (f : ℝ → ℂ) (a : ℝ) (terms : List ℝ)
    (hnd : terms.Nodup) (ha : a ∈ terms) :
    (terms.map f).sum = f a + ((terms.filter (· ≠ a)).map f).sum := by
  induction terms with
  | nil => cases ha
  | cons t ts ih =>
    have hcons := List.nodup_cons.mp hnd
    by_cases ht : t = a
    · have hnot : a ∉ ts := fun ha' => hcons.1 (ht ▸ ha')
      rw [List.map_cons, List.sum_cons, show t = a from ht, filter_cons_eq,
        filter_ne_of_not_mem hnot]
    · have ha' : a ∈ ts := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm ht
        · exact h
      rw [List.map_cons, List.sum_cons, filter_cons_ne ht, List.map_cons,
        List.sum_cons, ih hcons.2 ha']
      ring

/-- The isolation value differs from the scaled transition remainder by the
children other than the selected exponent. -/
theorem childIsolation_sub_scaled_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms)
    (x : ComplexSpace (n + k)) :
    let Z := Complex.exp (v (.logarithm sign p p) x)
    (childIsolationFormula C sign p ell a).eval v x -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
  intro Z
  rw [childIsolationFormula_eval, transition_eval]
  set S := v (.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩) x
  set raw := fun (t : ℝ) =>
    v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x
  set E := Complex.exp ((a : ℂ) * Z)
  set sumNeg := (terms.map fun (t : ℝ) => Complex.exp ((-(t : ℂ)) * Z) * raw t).sum
  set factor := fun (t : ℝ) => Complex.exp (((a - t : ℝ) : ℂ) * Z) * raw t
  have hscaled : E * sumNeg = (terms.map factor).sum := by
    unfold sumNeg factor
    rw [list_mul_sum]
    simp only [List.map_map, Function.comp_def]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    rw [← mul_assoc, scaled_child_factor]
  have hsplit := sum_selected_split factor a terms hnd ha
  have hfactor : factor a = raw a := by
    simp [factor, sub_self, zero_mul, Complex.exp_zero]
  have hdiff : E * S - raw a - E * (S - sumNeg) = E * sumNeg - raw a := by ring
  rw [hdiff, hscaled, hsplit, hfactor]
  ring

/-- The isolation jet differs from the scaled transition, read on atom jets,
by the jets of the other children. -/
theorem childIsolation_jet_sub_scaled_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D) {z : ℂ}
    (hz : z ∈ D) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms) :
    let Z := Complex.exp ((E.logarithm sign p p).jet [] z)
    S.jet [] z -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
            (atomJetReading E z) (T.input z) =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  intro Z
  have hjet := childIsolation_jet_eq_reading sign p ell a S hz
  have hZ : Complex.exp ((atomJetReading E z) (.logarithm sign p p) (T.input z)) = Z := by
    unfold Z
    simp [atomJetReading, PacketAtom.evaluation]
  have hsplit := childIsolation_sub_scaled_transition (atomJetReading E z) sign p ell a
    terms hnd ha (T.input z)
  rw [hjet]
  suffices
      (childIsolationFormula C sign p ell a).eval (atomJetReading E z) (T.input z) -
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval
            (atomJetReading E z) (T.input z) =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (atomJetReading E z)
            (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) (T.input z)).sum by
    rw [this]
    refine congrArg List.sum ?_
    refine List.map_congr_left ?_
    intro t _
    simp [atomJetReading, PacketAtom.evaluation]
  rw [← hZ]
  exact hsplit

/-- A local formula reading stores one representative of each atom, and that
representative carries every independent jet of the atom evaluation. -/
private theorem formulaReading_representative_jet
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {f : PacketFormula C}
    {D : Set ℂ} (S : FormulaEvaluation E f D) {z : ℂ} (hz : z ∈ D)
    {W : Set (ComplexSpace (n + k))}
    {v : PacketAtom C → ComplexSpace (n + k) → ℂ}
    (hin : T.input z ∈ W)
    (hatoms : ∀ a ∈ f.atoms, ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        Set.EqOn (v a) (a.function.value r) W)
    {a : PacketAtom C} (ha : a ∈ f.atoms) :
    ∃ r : a.function.Representative,
      W ⊆ a.function.domain r ∧
        Set.EqOn (v a) (a.function.value r) W ∧
        ∀ w : List (ComplexDerivativeSlot (n + k)),
          complexIndependentJet w (a.function.value r) (T.input z) =
            (a.evaluation E).jet w z := by
  obtain ⟨r, htag, hWdom, heq⟩ := hatoms a ha
  refine ⟨r, hWdom, heq, ?_⟩
  intro w
  exact (Hilbert16.PacketCalculus.evaluation_jet_at_representative
    (a.evaluation E) (S.atom_domains a ha hz) ⟨r, hWdom hin, htag⟩ w).symm

/-- Every independent jet of the isolation formula is the ambient jet of the
scaled prefix minus the selected child. The three factors are local
representatives of the logarithm, the prefix, and the selected child, so
each of their jets is the corresponding atom evaluation jet.
Source: 03-separation.tex:132–147; 04-calculus.tex:101–109. -/
theorem childIsolation_jet_word {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    ∃ (logF prefixF childF : ComplexSpace (n + k) → ℂ),
      S.jet word z =
        complexIndependentJet word
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)) * prefixF x -
            childF x) (T.input z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w logF (T.input z) =
          (E.logarithm sign p p).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w prefixF (T.input z) =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w childF (T.input z) =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet w z) ∧
      ∃ s : Set (ComplexSpace (n + k)), IsOpen s ∧ T.input z ∈ s ∧
        ContDiffOn ℝ (⊤ : ℕ∞) logF s ∧ ContDiffOn ℝ (⊤ : ℕ∞) prefixF s ∧
          ContDiffOn ℝ (⊤ : ℕ∞) childF s := by
  obtain ⟨W, v, hW, hin, hatoms, _, hjet⟩ := S.local_formula z hz
  have hlog : PacketAtom.logarithm sign p p ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hprefix : PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩ ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  have hchild : PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a) ∈
      (childIsolationFormula C sign p ell a).atoms := by
    simp [childIsolationFormula, PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  obtain ⟨rL, hWL, heqL, hjetL⟩ :=
    formulaReading_representative_jet S hz hin hatoms hlog
  obtain ⟨rP, hWP, heqP, hjetP⟩ :=
    formulaReading_representative_jet S hz hin hatoms hprefix
  obtain ⟨rC, hWC, heqC, hjetC⟩ :=
    formulaReading_representative_jet S hz hin hatoms hchild
  let logF := (PacketAtom.logarithm (C := C) sign p p).function.value rL
  let prefixF :=
    (PacketAtom.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).function.value rP
  let childF :=
    (PacketAtom.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).function.value rC
  refine ⟨logF, prefixF, childF, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hjet word]
    refine (complexIndependentJet_eventuallyEq ?_ word).self_of_nhds
    refine Filter.eventuallyEq_of_mem (hW.mem_nhds hin) ?_
    intro x hx
    rw [childIsolationFormula_eval, heqL hx, heqP hx, heqC hx]
  · exact hjetL
  · exact hjetP
  · exact hjetC
  · refine ⟨W, hW, hin, ?_, ?_, ?_⟩
    · exact ((PacketAtom.logarithm (C := C) sign p p).function.smooth rL).mono hWL
    · exact ((PacketAtom.raw sign
        ⟨p.castSucc, prefixCoefficients ell p⟩).function.smooth rP).mono hWP
    · exact ((PacketAtom.raw sign
        (PacketLabel.child p (prefixCoefficients ell p) a)).function.smooth rC).mono hWC

/-- The jet of the scaled prefix factor splits by the ambient Leibniz rule.
The smoothness is exactly what the isolation factorization provides. -/
theorem isolationProduct_jet_leibniz {n : ℕ}
    (a : ℝ) (logF prefixF : ComplexSpace n → ℂ)
    (s : Set (ComplexSpace n)) (hs : IsOpen s)
    (x : ComplexSpace n) (hxs : x ∈ s)
    (hlog : ContDiffOn ℝ (⊤ : ℕ∞) logF s) (hpre : ContDiffOn ℝ (⊤ : ℕ∞) prefixF s)
    (word : List (ComplexDerivativeSlot n)) :
    complexIndependentJet word
      (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)) * prefixF x) x =
      ((Hilbert16.Retest.derivativePartitions word).map
        (fun q => complexIndependentJet q.1
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x))) x *
          complexIndependentJet q.2 prefixF x)).sum := by
  apply Hilbert16.PacketCalculus.independentJet_mul hs ?_ hpre word hxs
  fun_prop

#print axioms isolationProduct_jet_leibniz

/-- The jet of the isolation difference splits into the product Leibniz sum
minus the child jet. Pure jet calculus; the caller supplies the
factorization from `childIsolation_jet_word`. -/
theorem isolationJet_word_split {n : ℕ} (a : ℝ)
    (logF prefixF childF : ComplexSpace n → ℂ)
    (s : Set (ComplexSpace n)) (hs : IsOpen s)
    (x : ComplexSpace n) (hxs : x ∈ s)
    (hlog : ContDiffOn ℝ (⊤ : ℕ∞) logF s) (hpre : ContDiffOn ℝ (⊤ : ℕ∞) prefixF s)
    (hchild : ContDiffOn ℝ (⊤ : ℕ∞) childF s)
    (word : List (ComplexDerivativeSlot n)) :
    complexIndependentJet word
      (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)) * prefixF x
        - childF x) x =
      ((Hilbert16.Retest.derivativePartitions word).map
        (fun q => complexIndependentJet q.1
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x))) x *
          complexIndependentJet q.2 prefixF x)).sum -
        complexIndependentJet word childF x := by
  have hprod : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)) * prefixF x) s := by
    have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x))) s := by
      fun_prop
    exact hexp.mul hpre
  rw [Hilbert16.PacketCalculus.independentJet_sub hs hprod hchild word hxs]
  congr 1
  exact isolationProduct_jet_leibniz a logF prefixF s hs x hxs hlog hpre word

#print axioms isolationJet_word_split

/-- The isolation formula jet at any word is the Leibniz sum minus the
child jet, with all factor jets identified. This is the word-level
analogue of `childIsolation_jet_sub_scaled_transition`. -/
theorem childIsolation_jet_word_leibnizSplit {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    ∃ (logF prefixF childF : ComplexSpace (n + k) → ℂ),
      S.jet word z =
        ((Hilbert16.Retest.derivativePartitions word).map
          (fun q => complexIndependentJet q.1
            (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)))
            (T.input z) *
            complexIndependentJet q.2 prefixF (T.input z))).sum -
          complexIndependentJet word childF (T.input z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w logF (T.input z) =
          (E.logarithm sign p p).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w prefixF (T.input z) =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w childF (T.input z) =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet w z) ∧
      ∃ s : Set (ComplexSpace (n + k)), IsOpen s ∧ T.input z ∈ s ∧
        ContDiffOn ℝ (⊤ : ℕ∞) logF s ∧ ContDiffOn ℝ (⊤ : ℕ∞) prefixF s ∧
          ContDiffOn ℝ (⊤ : ℕ∞) childF s := by
  obtain ⟨logF, prefixF, childF, hjet, hlogid, hpreid, hchildid, s, hs, hin,
    hsmL, hsmP, hsmC⟩ :=
    childIsolation_jet_word sign p ell a S word hz
  refine ⟨logF, prefixF, childF, ?_, hlogid, hpreid, hchildid, s, hs, hin,
    hsmL, hsmP, hsmC⟩
  rw [hjet]
  exact isolationJet_word_split a logF prefixF childF s hs _ hin hsmL hsmP
    hsmC word

#print axioms childIsolation_jet_word_leibnizSplit

/-- One explicit child in a transition truncation. -/
private def transitionTerm {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) : PacketFormula C :=
  .mul
    (.exp (.mul (.constant (-(t : ℂ)))
      (.exp (.atom (.logarithm sign j j)))))
    (.atom (.raw sign (PacketLabel.child j α t)))

private theorem transition_eq_term_sum {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketFormula.transition sign j α terms =
      (PacketFormula.sub (PacketFormula.atom (PacketAtom.raw sign ⟨j.castSucc, α⟩))
        (PacketFormula.sum (terms.map (transitionTerm (C := C) sign j α))) : PacketFormula C) := by
  unfold PacketFormula.transition transitionTerm
  rfl

private theorem sum_atoms_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {fs : List (PacketFormula C)}
    {f : PacketFormula C} {a : PacketAtom C} (hf : f ∈ fs) (ha : a ∈ f.atoms) :
    a ∈ (PacketFormula.sum fs).atoms := by
  induction fs with
  | nil => cases hf
  | cons g gs ih =>
    rcases List.mem_cons.mp hf with hfg | hgs
    · subst hfg
      simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_left _ ha
    · simp only [PacketFormula.sum, List.foldr_cons, PacketFormula.atoms]
      exact List.mem_append_right _ (ih hgs)

private theorem transitionTerm_log_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) :
    PacketAtom.logarithm (C := C) sign j j ∈
      (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms]

private theorem transitionTerm_child_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : ℝ) :
    PacketAtom.raw (C := C) sign (PacketLabel.child j α t) ∈
      (transitionTerm (C := C) sign j α t).atoms := by
  simp [transitionTerm, PacketFormula.atoms]

private theorem transition_of_term_mem {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) {t : ℝ} {a : PacketAtom C}
    (ht : t ∈ terms) (ha : a ∈ (transitionTerm (C := C) sign j α t).atoms) :
    a ∈ (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  have hmap : transitionTerm (C := C) sign j α t ∈
      terms.map (transitionTerm (C := C) sign j α) :=
    List.mem_map_of_mem ht
  have hsum := sum_atoms_mem hmap ha
  simp only [PacketFormula.sub, PacketFormula.neg, PacketFormula.atoms]
  exact List.mem_append_right _ hsum

private theorem transition_prefix_mem_atoms {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    PacketAtom.raw (C := C) sign ⟨j.castSucc, α⟩ ∈
      (PacketFormula.transition (C := C) sign j α terms).atoms := by
  rw [transition_eq_term_sum]
  simp only [PacketFormula.sub, PacketFormula.neg]
  exact List.mem_append_left _ (by simp [PacketFormula.atoms])

/-- The empty jet of a transition evaluation is the transition formula at the
undifferentiated atom jets. -/
theorem transition_empty_jet_at_reading {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (α : Space p.val) (terms : List ℝ)
    (S : FormulaEvaluation E (PacketFormula.transition sign p α terms) D) {z : ℂ}
    (hz : z ∈ D) :
    S.jet [] z =
      (PacketFormula.transition sign p α terms).eval (atomJetReading E z) (T.input z) := by
  obtain ⟨v, hv, hatom⟩ := formulaEvaluation_empty_at_atoms S hz
  rw [hv]
  rw [transition_eval, transition_eval]
  have hprefix :
      v (.raw sign ⟨p.castSucc, α⟩) (T.input z) =
        (atomJetReading E z) (.raw sign ⟨p.castSucc, α⟩) (T.input z) := by
    rw [hatom _ (transition_prefix_mem_atoms sign p α terms)]
    simp [atomJetReading, PacketAtom.evaluation]
  rw [hprefix]
  refine congrArg (fun s =>
      (atomJetReading E z) (.raw sign ⟨p.castSucc, α⟩) (T.input z) - s) ?_
  refine congrArg List.sum (List.map_congr_left ?_)
  intro t ht
  have hlog := hatom _
    (transition_of_term_mem sign p α terms ht (transitionTerm_log_mem sign p α t))
  have hchild := hatom _
    (transition_of_term_mem sign p α terms ht (transitionTerm_child_mem sign p α t))
  rw [hlog, hchild]
  simp [atomJetReading, PacketAtom.evaluation]

/-- The isolation jet differs from a transition evaluation by the other children. -/
theorem childIsolation_jet_sub_transition_jet {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hz : z ∈ D) (hnd : terms.Nodup) (ha : a ∈ terms) :
    let Z := Complex.exp ((E.logarithm sign p p).jet [] z)
    S.jet [] z - Complex.exp ((a : ℂ) * Z) * U.jet [] z =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  intro Z
  rw [transition_empty_jet_at_reading sign p (prefixCoefficients ell p) terms U hz]
  exact childIsolation_jet_sub_scaled_transition sign p ell a S hz terms hnd ha

/-- On the level-`p` collar the transition subtraction uses the geometric scale. -/
theorem childIsolation_jet_sub_transition_scale {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ) (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hzD : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar) (hnd : terms.Nodup)
    (ha : a ∈ terms) :
    S.jet [] z -
        Complex.exp ((a : ℂ) * (T.geometry.determination sign p).scale p z) *
          U.jet [] z =
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * (T.geometry.determination sign p).scale p z) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
  have hZ : Complex.exp ((E.logarithm sign p p).jet [] z) =
      (T.geometry.determination sign p).scale p z := by
    rw [E.logarithm_identity sign p p z hz.1, BandDetermination.scale]
  rw [← hZ]
  exact childIsolation_jet_sub_transition_jet sign p ell a terms S U hzD hnd ha

private theorem norm_list_sum_le (xs : List ℂ) :
    ‖xs.sum‖ ≤ (xs.map fun z => ‖z‖).sum := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    simp only [List.sum_cons, List.map_cons, List.sum_cons]
    exact (norm_add_le z zs.sum).trans (add_le_add le_rfl ih)

/-- The norm of the isolation formula jet is at most the Leibniz piece
norms plus the child jet norm. This is the word-level triangle that the
per-factor bounds will feed. -/
theorem childIsolation_jet_word_norm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {D : Set ℂ}
    (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ} (hz : z ∈ D) :
    ∃ (logF prefixF childF : ComplexSpace (n + k) → ℂ),
      ‖S.jet word z‖ ≤
        ((Hilbert16.Retest.derivativePartitions word).map
          (fun q => ‖complexIndependentJet q.1
            (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)))
            (T.input z)‖ *
            ‖complexIndependentJet q.2 prefixF (T.input z)‖)).sum +
          ‖complexIndependentJet word childF (T.input z)‖ ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w logF (T.input z) =
          (E.logarithm sign p p).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w prefixF (T.input z) =
          (E.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet w z) ∧
      (∀ w : List (ComplexDerivativeSlot (n + k)),
        complexIndependentJet w childF (T.input z) =
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet w z) ∧
      ∃ s : Set (ComplexSpace (n + k)), IsOpen s ∧ T.input z ∈ s ∧
        ContDiffOn ℝ (⊤ : ℕ∞) logF s ∧ ContDiffOn ℝ (⊤ : ℕ∞) prefixF s ∧
          ContDiffOn ℝ (⊤ : ℕ∞) childF s := by
  obtain ⟨logF, prefixF, childF, heq, hlogid, hpreid, hchildid, s, hs, hin,
    hsmL, hsmP, hsmC⟩ :=
    childIsolation_jet_word_leibnizSplit sign p ell a S word hz
  refine ⟨logF, prefixF, childF, ?_, hlogid, hpreid, hchildid, s, hs, hin,
    hsmL, hsmP, hsmC⟩
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add ?_ le_rfl
  calc ‖((Hilbert16.Retest.derivativePartitions word).map
        (fun q => complexIndependentJet q.1
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)))
          (T.input z) *
          complexIndependentJet q.2 prefixF (T.input z))).sum‖
      ≤ ((((Hilbert16.Retest.derivativePartitions word).map
        (fun q => complexIndependentJet q.1
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)))
          (T.input z) *
          complexIndependentJet q.2 prefixF (T.input z)))).map
        fun t => ‖t‖).sum := norm_list_sum_le _
    _ = ((Hilbert16.Retest.derivativePartitions word).map
        (fun q => ‖complexIndependentJet q.1
          (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)))
          (T.input z)‖ *
          ‖complexIndependentJet q.2 prefixF (T.input z)‖)).sum := by
        simp only [List.map_map, Function.comp_def, norm_mul]

#print axioms childIsolation_jet_word_norm

/-- The scaled-prefix product jet in decay/growth currency.

The exponential factor (decaying or growing at order `M`) times the
prefix factor (growing at order `C`) is bounded through the remainder
bound once both factors supply sublist bounds. The caller provides those
from exp-jet analysis and packet bounds closed under sublists. -/
theorem isolationProduct_jet_expBound {n : ℕ} (a : ℝ)
    (logF prefixF : ComplexSpace n → ℂ)
    (s : Set (ComplexSpace n)) (hs : IsOpen s)
    (x : ComplexSpace n) (hxs : x ∈ s)
    (hlog : ContDiffOn ℝ (⊤ : ℕ∞) logF s) (hpre : ContDiffOn ℝ (⊤ : ℕ∞) prefixF s)
    (word : List (ComplexDerivativeSlot n))
    {Kf Kg M C sc : ℝ} (hKf : 0 ≤ Kf) (hKg : 0 ≤ Kg)
    (hexp : ∀ w, w.Sublist word →
      ‖complexIndependentJet w
        (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x))) x‖ ≤
        Kf * Real.exp (-M * sc))
    (hpreB : ∀ w, w.Sublist word →
      ‖complexIndependentJet w prefixF x‖ ≤ Kg * Real.exp (C * sc)) :
    ‖complexIndependentJet word
      (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x)) * prefixF x)
      x‖ ≤
      (2 : ℝ) ^ word.length * Kf * Kg * Real.exp (-(M - C) * sc) := by
  have hexpS : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => Complex.exp ((a : ℂ) * Complex.exp (logF x))) s := by
    fun_prop
  exact Hilbert16.PacketCalculus.independentJet_remainder_times_raw_bound
    hs hexpS hpre word hxs hKf hKg hexp hpreB

#print axioms isolationProduct_jet_expBound

/-- On a thin collar the empty isolation jet is at most the scaled transition
jet plus the other children. -/
theorem childIsolation_empty_collar_norm {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation C T}
    {D : Set ℂ} (sign : Bool) (p : Fin m) (ell : Space m) (a : ℝ) (terms : List ℝ)
    (S : FormulaEvaluation E (childIsolationFormula C sign p ell a) D)
    (U : FormulaEvaluation E
      (PacketFormula.transition sign p (prefixCoefficients ell p) terms) D)
    {z : ℂ} (hzD : z ∈ D) (hz : z ∈ (T.geometry.room sign p).collar)
    (hthin : (1 + T.geometry.error.value z.re) * T.path.rate p z.re *
        (T.geometry.room sign p).collarWidth z.re ≤
          T.geometry.epsilon p / (2 * T.path.rate p z.re))
    (hnd : terms.Nodup) (ha : a ∈ terms) (budget K : ℝ) (hbudget : a ≤ budget)
    (hK : 0 ≤ K)
    (htail : ‖U.jet [] z‖ ≤ K * Real.exp
        (-budget * ((T.geometry.determination sign p).scale p z).re)) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-T.geometry.error.value z.re) * T.geometry.epsilon p / 2) *
          T.path.joinCost p z.re) +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              (T.geometry.determination sign p).scale p z) *
            (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  have hsplit := childIsolation_jet_sub_transition_scale sign p ell a terms S U hzD hz hnd ha
  set scale := (T.geometry.determination sign p).scale p z
  have hsum : S.jet [] z =
      Complex.exp ((a : ℂ) * scale) * U.jet [] z +
        ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
          Complex.exp (((a - t : ℝ) : ℂ) * scale) *
            (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z).sum := by
    have hre : S.jet [] z =
        (S.jet [] z - Complex.exp ((a : ℂ) * scale) * U.jet [] z) +
          Complex.exp ((a : ℂ) * scale) * U.jet [] z := by ring
    rw [hre, hsplit]
    ring
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ?_ ?_
  · exact thin_collar_scaled_remainder_const T.geometry sign p z hz hthin budget a K
      hbudget hK (U.jet [] z) htail
  · have hnorm := norm_list_sum_le
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * scale) *
          (E.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z)
    simpa only [List.map_map, Function.comp_def] using hnorm

/-- The retained transition is bounded on its collar in the forward window.
Source: 03-separation.tex:132–147; 04-calculus.tex:46–77,101–109. -/
theorem uniformTransition_collar_jet {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) (i : ι) (hderiv : [] ∈ R.derivatives) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).collar)
    (hwin : (A.test i).InWindow H z.re) :
    ‖(U.evaluation i).jet [] z‖ ≤
      K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  U.estimate i [] hderiv z
    ⟨BandRoom.collar_subset_fringe ((A.test i).geometry.room t.sign t.band) hz, hwin⟩

/-- The windowed fringe estimate at every requested word.
Source: 03-separation.tex:132–147 and 04-calculus.tex:101–109. -/
theorem uniformTransition_collar_jet_word {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H : RateThreshold m} {K : ℝ}
    (U : UniformTransition A E t H K) (i : ι)
    {word : List (ComplexDerivativeSlot (n + k))} (hderiv : word ∈ R.derivatives) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room t.sign t.band).collar)
    (hwin : (A.test i).InWindow H z.re) :
    ‖(U.evaluation i).jet word z‖ ≤
      K * Real.exp (-t.budget *
        (((A.test i).geometry.determination t.sign t.band).scale t.band z).re) :=
  U.estimate i word hderiv z
    ⟨BandRoom.collar_subset_fringe ((A.test i).geometry.room t.sign t.band) hz, hwin⟩

/-- The isolation and transition are compared on their common part of the collar.
Source: 03-separation.tex:1065–1116. -/
theorem childIsolation_of_uniform_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (sign : Bool) (p : Fin m) (ell : Space m)
    (a budget K : ℝ) {H : RateThreshold m}
    (Tr : UniformTransition A E
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (i : ι)
    {D : Set ℂ} (S : FormulaEvaluation (E i) (childIsolationFormula C sign p ell a) D)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign p).collar) (hzD : z ∈ D)
    (hthin : (1 + (A.test i).geometry.error.value z.re) * (A.test i).path.rate p z.re *
        ((A.test i).geometry.room sign p).collarWidth z.re ≤
          (A.test i).geometry.epsilon p / (2 * (A.test i).path.rate p z.re))
    (ha : a ∈ Tr.truncation.terms) (hderiv : [] ∈ R.derivatives)
    (hwin : (A.test i).InWindow H z.re) (hbudget : a ≤ budget) (hK : 0 ≤ K) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-(A.test i).geometry.error.value z.re) *
            (A.test i).geometry.epsilon p / 2) *
          (A.test i).path.joinCost p z.re) +
        ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  let Scollar := formulaEvaluation_subset S
    (fun w (hw : w ∈ D ∩ (A.test i).admittedRegion H sign p .collar) => hw.1)
  let Ucollar := formulaEvaluation_subset (Tr.evaluation i)
    (fun w (hw : w ∈ D ∩ (A.test i).admittedRegion H sign p .collar) =>
      (⟨BandRoom.collar_subset_fringe ((A.test i).geometry.room sign p) hw.2.1, hw.2.2⟩ :
        w ∈ (A.test i).admittedRegion H sign p .fringe))
  have htail := uniformTransition_collar_jet Tr i hderiv hz hwin
  exact childIsolation_empty_collar_norm sign p ell a Tr.truncation.terms.toList Scollar Ucollar
    (⟨hzD, hz, hwin⟩ : z ∈ D ∩ (A.test i).admittedRegion H sign p .collar) hz hthin
    (Finset.nodup_toList _) (Finset.mem_toList.mpr ha) budget K hbudget hK htail

/-- The modulus of the isolation value is at most the scaled transition plus
the other children. -/
theorem childIsolation_norm_triangle {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (p : Fin m)
    (ell : Space m) (a : ℝ) (terms : List ℝ) (hnd : terms.Nodup) (ha : a ∈ terms)
    (x : ComplexSpace (n + k)) :
    let Z := Complex.exp (v (.logarithm sign p p) x)
    ‖(childIsolationFormula C sign p ell a).eval v x‖ ≤
      ‖Complex.exp ((a : ℂ) * Z)‖ *
        ‖(PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x‖ +
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        ‖Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x‖).sum := by
  intro Z
  have hsplit := childIsolation_sub_scaled_transition v sign p ell a terms hnd ha x
  have hsum : (childIsolationFormula C sign p ell a).eval v x =
      Complex.exp ((a : ℂ) * Z) *
        (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x +
      ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
        Complex.exp (((a - t : ℝ) : ℂ) * Z) *
          v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x).sum := by
    have hre : (childIsolationFormula C sign p ell a).eval v x =
        ((childIsolationFormula C sign p ell a).eval v x -
          Complex.exp ((a : ℂ) * Z) *
            (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x) +
        Complex.exp ((a : ℂ) * Z) *
          (PacketFormula.transition sign p (prefixCoefficients ell p) terms).eval v x := by
      ring
    rw [hre, hsplit]
    ring
  rw [hsum]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add (norm_mul_le _ _) ?_
  have hnorm := norm_list_sum_le
    ((terms.filter (· ≠ a)).map fun (t : ℝ) =>
      Complex.exp (((a - t : ℝ) : ℂ) * Z) *
        v (.raw sign (PacketLabel.child p (prefixCoefficients ell p) t)) x)
  simpa only [List.map_map, Function.comp_def] using hnorm

/-- A nonnegative gap absorbed by one quarter of the precision leaves a
three-quarter decay on the product with a raw child. -/
theorem absorbed_child_product {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) (gap precision childConst : ℝ)
    (hgap : 0 ≤ gap) (habs : gap * G.constant * G.epsilon j ≤ precision / 4)
    (raw : ℂ) (hraw : ‖raw‖ ≤ childConst * Real.exp (-precision * P.joinCost j z.re)) :
    ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z) * raw‖ ≤
      childConst * Real.exp (-(3 / 4) * precision * P.joinCost j z.re) := by
  have hmul := collar_multiplier_norm_le G sign j z hz gap precision hgap habs
  calc ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z) * raw‖
      ≤ ‖Complex.exp ((gap : ℂ) * (G.determination sign j).scale j z)‖ * ‖raw‖ :=
        norm_mul_le _ _
    _ ≤ Real.exp (precision / 4 * P.joinCost j z.re) * ‖raw‖ :=
        mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ ≤ Real.exp (precision / 4 * P.joinCost j z.re) *
          (childConst * Real.exp (-precision * P.joinCost j z.re)) :=
        mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = childConst * (Real.exp (precision / 4 * P.joinCost j z.re) *
          Real.exp (-precision * P.joinCost j z.re)) := by ring
    _ = childConst * Real.exp (-(3 / 4) * precision * P.joinCost j z.re) := by
        rw [absorbed_quarter_decay]

#print axioms BandRoom.collar_subset_fringe
#print axioms exists_absorbing_collar_epsilon
#print axioms constant_epsilon_product_escapes_ceiling
#print axioms collar_scale_absorbs_gap
#print axioms collar_multiplier_norm_le
#print axioms collar_own_scale_real_nonneg
#print axioms good_contour_scale_re_lower
#print axioms quarter_collar_is_thin
#print axioms collar_scale_re_lower
#print axioms negative_gap_multiplier_norm_le
#print axioms scaled_remainder_norm_le
#print axioms scaled_remainder_const_norm_le
#print axioms thin_collar_scaled_remainder
#print axioms thin_collar_scaled_remainder_const
#print axioms thin_collar_negative_gap
#print axioms thin_collar_negative_gap_mul
#print axioms absorbed_quarter_decay
#print axioms childIsolationFormula_eval
#print axioms formulaEvaluation_empty_jet
#print axioms formulaEvaluation_empty_at_atoms
#print axioms formulaEvaluation_subset
#print axioms childIsolation_empty_scalar
#print axioms childIsolation_empty_geometric
#print axioms childIsolation_jet_sub_scaled_transition
#print axioms childIsolation_jet_word
#print axioms transition_empty_jet_at_reading
#print axioms childIsolation_jet_sub_transition_jet
#print axioms childIsolation_jet_sub_transition_scale
#print axioms childIsolation_empty_collar_norm
#print axioms uniformTransition_collar_jet
#print axioms uniformTransition_collar_jet_word
#print axioms childIsolation_of_uniform_transition
#print axioms childIsolation_sub_scaled_transition
#print axioms childIsolation_norm_triangle
#print axioms absorbed_child_product

end Hilbert16.ChildIsolation
