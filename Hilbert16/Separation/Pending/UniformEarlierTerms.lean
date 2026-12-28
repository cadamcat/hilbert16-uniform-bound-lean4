import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.UniformEarlierCollarPlacement
import Hilbert16.Separation.SuccessorFamilies
import Hilbert16.Separation.UniformFamilies
/-!
# Earlier children are suppressed on the new collars of a successor family, uniformly

On the band-`p` collars of a successor family at a request refining the common child request,
every earlier child `b' < a`, weighted by `exp ((a − b') Z_p)`, is `O(exp (−c V_p))` with one constant
and one precision, at every point ready for one gated threshold: the new collars lie in the
regions of the common earlier upgrades, whose bounds and precisions are common.
Source: 03-separation.tex:1065–1102,1378–1380.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/- For each earlier child, its uniform upgrade supplies a common raw bound and precision. The
successor collar lies in the upgrade's fringe once the successor family is ready for a threshold
gated by the original family's expressions. The collar scale estimate spends at most three eighths
of the precision; finite maxima and minima give one constant and one positive residual precision
for all earlier children. -/
section EarlierTermHelpers

variable {D : PacketData C} {V : PacketPathSupply C D}

private theorem exp_le_one_div_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  by_cases hx : x = 0
  · simp [hx]
  · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
    let φ : ℝ → ℝ := fun t => Real.exp t * (1 - t)
    have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt φ (-(t * Real.exp t)) t := by
      intro t _
      have hexp : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub 1
      have hmul := hexp.mul hlin
      exact hmul.congr_deriv (by ring)
    have hcont : ContinuousOn φ (Icc 0 x) :=
      (Real.continuous_exp.mul (continuous_const.sub continuous_id)).continuousOn
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope φ (fun t => -(t * Real.exp t)) hxpos hcont hderiv
    have hslope' : -(c * Real.exp c) * (x - 0) = φ x - φ 0 := by
      have hxne : x - 0 ≠ 0 := sub_ne_zero.mpr hxpos.ne'
      rw [eq_div_iff hxne] at hslope
      exact hslope
    have hnonpos : -(c * Real.exp c) * (x - 0) ≤ 0 := by
      have hc0 : 0 ≤ c := hc.1.le
      have hce : 0 ≤ c * Real.exp c := mul_nonneg hc0 (Real.exp_pos _).le
      have hx0' : 0 ≤ x - 0 := by simpa using hx0
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hce) hx0'
    have hφ : φ x ≤ φ 0 := by linarith [hslope', hnonpos]
    have h0 : φ 0 = 1 := by simp [φ]
    have hprod : Real.exp x * (1 - x) ≤ 1 := by simpa [φ, h0] using hφ
    have hden : 0 < 1 - x := by linarith
    exact (le_div_iff₀ hden).mpr hprod

private theorem exp_one_eighth_le : Real.exp (1 / 8) ≤ 8 / 7 := by
  have h := exp_le_one_div_one_sub (x := (1 : ℝ) / 8) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Once the vanishing error is at most `1/8`, the collar factor `exp(error) * (5/4 + error/4)`
is strictly below `3/2`. -/
private theorem collar_factor_le_three_halves {err : ℝ} (herr0 : 0 ≤ err) (herr : err ≤ 1 / 8) :
    Real.exp err * (5 / 4 + err / 4) ≤ 3 / 2 := by
  have hexp : Real.exp err ≤ 8 / 7 := (Real.exp_le_exp.mpr herr).trans exp_one_eighth_le
  have hlin : 5 / 4 + err / 4 ≤ 41 / 32 := by linarith
  have hnn : 0 ≤ 5 / 4 + err / 4 := by linarith
  have hmul : Real.exp err * (5 / 4 + err / 4) ≤ (8 / 7) * (41 / 32) :=
    mul_le_mul hexp hlin hnn (by positivity)
  have hnum : (8 / 7) * (41 / 32) ≤ (3 : ℝ) / 2 := by norm_num
  exact hmul.trans hnum

/-- Between two heights in one vertical slice, the phase changes at most at speed
`(1 + error) * rate`. -/
private theorem earlier_signedPhase_abs_diff {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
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

/-- On a collar, `Re Z_j ≤ exp(error) * (5/4 + error/4) * ε_j * joinCost`.
The phase moves by less than `(1 + error) * ε_j / (4 * rate)` across the quarter-width
collar, and cosine is 1-Lipschitz, so it stays below `(5/4 + error/4)` times the good cosine. -/
private theorem collar_scale_re_upper {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) :
    ((G.determination sign j).scale j z).re ≤
      Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
        G.epsilon j * P.joinCost j z.re := by
  let room := G.room sign j
  have hstart : room.start < z.re := hz.1.1
  let u := z.re
  let v := signedHeight sign z
  let good := room.good u
  have hord := room.ordered u hstart
  have hcolw : 0 < room.collarWidth u := room.collar_positive u hstart
  have hsidew : 0 < room.sideWidth u := room.side_positive u hstart
  have hvabs := abs_lt.mp hz.2
  have hgoodWidth : good - room.collarWidth u < v ∧ v < good + room.collarWidth u := by
    constructor <;> linarith [hvabs.1, hvabs.2]
  have hv_mem : v ∈ Ioo (room.lower u) (room.upper u) := by
    refine ⟨?_, ?_⟩
    · linarith [hord.1, hgoodWidth.1]
    · linarith [hord.2.1, hord.2.2, hsidew, hgoodWidth.2]
  have hgood_mem : good ∈ Ioo (room.lower u) (room.upper u) := by
    refine ⟨?_, ?_⟩
    · linarith [hord.1, hcolw]
    · linarith [hord.2.1, hord.2.2, hsidew, hcolw]
  have hrate : 0 < P.rate j u := G.rates_positive sign j u hstart
  have herr : 0 ≤ G.error.value u := G.error.nonnegative u
  have hosc := earlier_signedPhase_abs_diff G sign j hstart hv_mem hgood_mem
  have hK : 0 < (1 + G.error.value u) * P.rate j u := by nlinarith
  have hwidth : room.collarWidth u ≤ G.epsilon j / (4 * (P.rate j u) ^ 2) :=
    G.collar_width_quarter sign j u hstart
  have hphase : |signedPhase G sign j j u v - signedPhase G sign j j u good| <
      (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
    have hstep : (1 + G.error.value u) * P.rate j u * |v - good| <
        (1 + G.error.value u) * P.rate j u * room.collarWidth u :=
      mul_lt_mul_of_pos_left hz.2 hK
    have hquart : (1 + G.error.value u) * P.rate j u * room.collarWidth u ≤
        (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
      have hnn : 0 ≤ (1 + G.error.value u) * P.rate j u := hK.le
      have hmul := mul_le_mul_of_nonneg_left hwidth hnn
      have hrate0 : P.rate j u ≠ 0 := hrate.ne'
      calc (1 + G.error.value u) * P.rate j u * room.collarWidth u
          ≤ (1 + G.error.value u) * P.rate j u * (G.epsilon j / (4 * (P.rate j u) ^ 2)) := hmul
        _ = (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) := by
            field_simp [hrate0]
    exact hosc.trans_lt (hstep.trans_le hquart)
  have hcos_phase (t : ℝ) : Real.cos (signedPhase G sign j j u t) =
      Real.cos (((G.determination sign j).logarithm j (atHeight sign u t)).im) := by
    cases sign <;> simp [signedPhase, lateralSign, Real.cos_neg]
  have hcos_good : Real.cos (signedPhase G sign j j u good) = G.epsilon j / P.rate j u := by
    rw [hcos_phase good]
    exact G.good_equation sign j u hstart
  have hlip := Real.abs_cos_sub_cos_le
    (signedPhase G sign j j u v) (signedPhase G sign j j u good)
  have hcos_v : Real.cos (signedPhase G sign j j u v) <
      (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    have hdrop : Real.cos (signedPhase G sign j j u v) ≤
        Real.cos (signedPhase G sign j j u good) +
          |signedPhase G sign j j u v - signedPhase G sign j j u good| := by
      linarith [(abs_le.mp hlip).2]
    have hsum : G.epsilon j / P.rate j u +
        (1 + G.error.value u) * G.epsilon j / (4 * P.rate j u) =
        (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
      field_simp [hrate.ne']
      ring
    have hstrict : Real.cos (signedPhase G sign j j u good) +
        |signedPhase G sign j j u v - signedPhase G sign j j u good| <
        (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
      rw [hcos_good, ← hsum]
      linarith [hphase]
    exact hdrop.trans_lt hstrict
  have hz_at : z = atHeight sign u v := (atHeight_signedHeight sign z).symm
  have hcos_im : Real.cos (((G.determination sign j).logarithm j z).im) <
      (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    rw [hz_at, ← hcos_phase v]
    exact hcos_v
  have hreal := G.angular_real sign j j z le_rfl hz.1
  have hlog : ((G.determination sign j).logarithm j z).re ≤
      P.referenceLog j u + G.error.value u := by
    linarith [(abs_le.mp hreal).2]
  have hexp : Real.exp (((G.determination sign j).logarithm j z).re) ≤
      Real.exp (P.referenceLog j u) * Real.exp (G.error.value u) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hlog])
  have hB : 0 ≤ (5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u) := by
    apply mul_nonneg
    · linarith [herr]
    · exact div_nonneg (G.epsilon_positive j).le hrate.le
  rw [BandDetermination.scale, Complex.exp_re]
  have hprod : Real.exp (((G.determination sign j).logarithm j z).re) *
      Real.cos (((G.determination sign j).logarithm j z).im) ≤
      Real.exp (((G.determination sign j).logarithm j z).re) *
        ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) :=
    mul_le_mul_of_nonneg_left hcos_im.le (Real.exp_pos _).le
  calc Real.exp (((G.determination sign j).logarithm j z).re) *
        Real.cos (((G.determination sign j).logarithm j z).im)
      ≤ Real.exp (((G.determination sign j).logarithm j z).re) *
          ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) := hprod
    _ ≤ (Real.exp (P.referenceLog j u) * Real.exp (G.error.value u)) *
          ((5 / 4 + G.error.value u / 4) * (G.epsilon j / P.rate j u)) :=
        mul_le_mul_of_nonneg_right hexp hB
    _ = Real.exp (G.error.value u) * (5 / 4 + G.error.value u / 4) *
          G.epsilon j * P.joinCost j u := by
        rw [FreePath.joinCost, FreePath.scale]
        field_simp [hrate.ne']

/-- With error at most `1/8`, the collar real part is at most `(3/2) ε joinCost`. -/
private theorem collar_scale_re_three_halves {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ (G.room sign j).collar) (herr : G.error.value z.re ≤ 1 / 8) :
    ((G.determination sign j).scale j z).re ≤
      (3 / 2) * G.epsilon j * P.joinCost j z.re := by
  have hupper := collar_scale_re_upper G sign j z hz
  have hstart : (G.room sign j).start < z.re := hz.1.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hstart
  have hjoin : 0 ≤ P.joinCost j z.re := div_nonneg (Real.exp_pos _).le hrate.le
  have hε : 0 ≤ G.epsilon j := (G.epsilon_positive j).le
  have hfac := collar_factor_le_three_halves (G.error.nonnegative z.re) herr
  have hmul : Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
      (G.epsilon j * P.joinCost j z.re) ≤
      (3 / 2) * (G.epsilon j * P.joinCost j z.re) :=
    mul_le_mul_of_nonneg_right hfac (mul_nonneg hε hjoin)
  calc ((G.determination sign j).scale j z).re
      ≤ Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
          G.epsilon j * P.joinCost j z.re := hupper
    _ = Real.exp (G.error.value z.re) * (5 / 4 + G.error.value z.re / 4) *
          (G.epsilon j * P.joinCost j z.re) := by ring
    _ ≤ (3 / 2) * (G.epsilon j * P.joinCost j z.re) := hmul
    _ = (3 / 2) * G.epsilon j * P.joinCost j z.re := by ring

/-- Two tests on one path read the same independent input. -/
private theorem same_path_input_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

/-- Equal reference logarithms give equal join costs. -/
private theorem same_path_joinCost_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) (i : Fin m) (u : ℝ) :
    T.path.joinCost i u = U.path.joinCost i u := by
  have hlog : T.path.referenceLog = U.path.referenceLog := h.2.1
  simp [FreePath.joinCost, FreePath.scale, FreePath.rate, hlog]

/-- A child label at level `p` is the band-`p + 1` raw tag. -/
private theorem child_label_eq_castSucc {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (t : ℝ) :
    PacketLabel.child p (prefixCoefficients ell p) t =
      ⟨(⟨p.val + 1, hp⟩ : Fin m).castSucc, Fin.snoc (prefixCoefficients ell p) t⟩ := by
  apply Sigma.ext
  · apply Fin.ext
    simp [PacketLabel.child]
  · simp [PacketLabel.child, heq_eq_eq]

/-- Empty jets of one lifted function agree when the inputs and retained tags agree. -/
private theorem lifted_empty_jet_eq
    {g : LiftedFunction Tag (n + k)} {D₁ D₂ : Set ℂ}
    {input₁ input₂ : ℂ → ComplexSpace (n + k)}
    (E₁ : LiftedEvaluation g D₁ input₁) (E₂ : LiftedEvaluation g D₂ input₂)
    (hlift : E₁.lift = E₂.lift) (hinput : input₁ = input₂)
    {z : ℂ} (hz₁ : z ∈ D₁) (hz₂ : z ∈ D₂) :
    E₁.jet [] z = E₂.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hrep₁⟩ := E₁.locally_represented z hz₁
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hrep₂⟩ := E₂.locally_represented z hz₂
  have hlocal₁ := hrep₁ z ⟨hzW₁, hz₁⟩
  have hlocal₂ := hrep₂ z ⟨hzW₂, hz₂⟩
  have hdom₂ : input₁ z ∈ g.domain r₂ := by simpa [hinput] using hlocal₂.1
  have hvalue : g.value r₁ (input₁ z) = g.value r₂ (input₁ z) :=
    g.overlap r₁ r₂ (htag₁.trans (hlift.trans htag₂.symm)) ⟨hlocal₁.1, hdom₂⟩
  have hjet₂ : E₂.jet [] z = g.value r₂ (input₁ z) := by
    have h := hlocal₂.2 []
    simpa only [complexIndependentJet, hinput] using h
  calc E₁.jet [] z = g.value r₁ (input₁ z) := by
        simpa only [complexIndependentJet] using hlocal₁.2 []
    _ = g.value r₂ (input₁ z) := hvalue
    _ = E₂.jet [] z := hjet₂.symm

private theorem readyFilter_of_atTop {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {Q : ℝ → Prop} (hQ : ∀ᶠ u in atTop, Q u) :
    ∀ᶠ x in readyFilter A, (A.test x.1).path.start < x.2 → Q x.2 := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hm : 0 < m := by
      have h := (A.test i₀).path.smallest_last
      omega
    let last : Fin m := ⟨m - 1, by omega⟩
    have hlast : ∀ P : FreePath F, P.smallestNode = last := by
      intro P
      apply Fin.ext
      show P.smallestNode.val = m - 1
      have h := P.smallest_last
      omega
    obtain ⟨e, he_mem, he_eq⟩ := A.logarithm_comparisons last
    obtain ⟨T, hT⟩ := eventually_atTop.1 hQ
    have hgate : familyGate A (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) := by
      intro e' he'
      rw [List.mem_singleton] at he'
      exact ⟨e, he_mem, by rw [he', he_eq]⟩
    refine readyFilter_mem_of _ (⟨[(.logarithm last, Real.exp T)]⟩ : RateThreshold m) hgate (clockFree_singleton trivial) ?_
    intro i u _ _ hx
    simp only [Set.mem_setOf_eq]
    intro hstart
    simp only [RateThreshold.Ready, List.mem_singleton, forall_eq] at hx
    have hc : Real.exp T ≤ (A.test i).path.referenceLog last u := hx
    have hlog : (A.test i).path.referenceLog last u = Real.exp u := by
      rw [← hlast (A.test i).path]
      exact (A.test i).path.smallest_log u hstart
    rw [hlog] at hc
    exact hT u (Real.exp_le_exp.mp hc)
  · refine Eventually.of_forall (fun x => ?_)
    exact absurd ⟨x.1⟩ hι

private theorem samePacketPath_of_heq_left {R₀ R₁ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    (e : R₀ = R₁) (h : HEq T₀ T₁) : SamePacketPath T₀ T₁ := by
  cases e
  rw [eq_of_heq h]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem samePacketPath_symm {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : SamePacketPath U T :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm,
    h.2.2.2.2.1.symm, h.2.2.2.2.2.symm⟩

private theorem samePacketPath_trans {R R' R'' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} {W : PacketTest F n b R''}
    (h : SamePacketPath T U) (h' : SamePacketPath U W) : SamePacketPath T W :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1,
    h.2.2.2.1.trans h'.2.2.2.1, h.2.2.2.2.1.trans h'.2.2.2.2.1,
    h.2.2.2.2.2.trans h'.2.2.2.2.2⟩

private theorem rateExpression_eval_eq_of_referenceLog {P Q : FreePath F}
    (hlog : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor) :
    ∀ (e : RateExpression m) (u : ℝ), e.eval P u = e.eval Q u := by
  intro e
  induction e with
  | constant c => intro u; rfl
  | logarithm j => intro u; simp only [RateExpression.eval]; exact congrFun (congrFun hlog j) u
  | scale j =>
      intro u
      simp only [RateExpression.eval, FreePath.scale]
      rw [congrFun hlog j]
  | speed j =>
      intro u
      simp only [RateExpression.eval, FreePath.rate]
      rw [congrFun hlog j]
  | sinceAnchor =>
      intro u
      simp only [RateExpression.eval]
      rw [hanchor]
  | add a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | mul a c ha hc => intro u; simp only [RateExpression.eval, ha u, hc u]
  | inv a ha => intro u; simp only [RateExpression.eval, ha u]
  | exp a ha => intro u; simp only [RateExpression.eval, ha u]
  | log a ha => intro u; simp only [RateExpression.eval, ha u]

private theorem ready_of_same_path {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'} (h : SamePacketPath T U)
    (H : RateThreshold m) (u : ℝ) (hready : H.Ready T.path u) : H.Ready U.path u := by
  change ∀ e ∈ H.comparisons, e.2 ≤ e.1.eval U.path u
  intro e he
  have heval := rateExpression_eval_eq_of_referenceLog h.2.1 h.2.2.2.2.1 e.1 u
  rw [← heval]
  exact hready e he

private theorem earlier_one_child_on_collar_uniform {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (G : SelectedCoupledPrefix V p ell) (a child : ℝ)
    (hlt : child < a) (E : EarlierChildUpgrade G child)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (Eh : PacketEvaluation C T)
    (hpath : SamePacketPath G.test T)
    (hlifts : Eh.lift = (G.evaluation ()).lift)
    (habsorb : 4 * (a - child) * T.geometry.epsilon p ≤ E.precision)
    (sign : Bool) (z : ℂ)
    (hz : z ∈ (T.geometry.room sign p).collar)
    (herr : T.geometry.error.value z.re ≤ 1 / 8)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
      (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hdom : z ∈ Eh.domain sign
      (PacketLabel.child p (prefixCoefficients ell p) child)) :
    ‖Complex.exp (((a - child : ℝ) : ℂ) *
        ((T.geometry.determination sign p).scale p z)) *
      (Eh.raw sign (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖ ≤
      E.constant * Real.exp (-(5 / 8) * E.precision * T.path.joinCost p z.re) := by
  let Eg := G.evaluation ()
  let label := PacketLabel.child p (prefixCoefficients ell p) child
  let jn : Fin m := ⟨p.val + 1, hp⟩
  let scale := (T.geometry.determination sign p).scale p z
  let J := T.path.joinCost p z.re
  have hlabel := child_label_eq_castSucc (ell := ell) hp child
  have hliftEh : (Eh.raw sign label).lift = Eh.lift sign jn := by
    unfold label
    rw [hlabel]
    exact Eh.raw_lift sign jn (Fin.snoc (prefixCoefficients ell p) child)
  have hliftEg : (Eg.raw sign label).lift = Eg.lift sign jn := by
    unfold label
    rw [hlabel]
    exact Eg.raw_lift sign jn (Fin.snoc (prefixCoefficients ell p) child)
  have hliftEq : (Eh.raw sign label).lift = (E.raw sign).lift := by
    calc (Eh.raw sign label).lift
        = Eh.lift sign jn := hliftEh
      _ = Eg.lift sign jn := by rw [hlifts]
      _ = (Eg.raw sign label).lift := hliftEg.symm
      _ = (E.raw sign).lift := (E.lift sign).symm
  have hinput : T.input = G.test.input := (same_path_input_eq hpath).symm
  have hjet := lifted_empty_jet_eq (Eh.raw sign label) (E.raw sign) hliftEq hinput hdom
    (E.covers_fringe sign z hfringe hheight hready)
  have hJeq : G.test.path.joinCost p z.re = J := by
    simpa [J] using same_path_joinCost_eq hpath p z.re
  have hraw : ‖(E.raw sign).jet [] z‖ ≤ E.constant * Real.exp (-E.precision * J) := by
    simpa [hJeq, J] using E.bound sign z hfringe hheight hready
  have hstart : (T.geometry.room sign p).start < z.re := hz.1.1
  have hrate : 0 < T.path.rate p z.re := T.geometry.rates_positive sign p z.re hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hgap : 0 ≤ a - child := (sub_pos.mpr hlt).le
  have hRe := collar_scale_re_three_halves T.geometry sign p z hz herr
  have hReGap : (a - child) * scale.re ≤ (3 / 8) * E.precision * J := by
    have hscaleLe : (a - child) * scale.re ≤
        (a - child) * ((3 / 2) * T.geometry.epsilon p * J) :=
      mul_le_mul_of_nonneg_left hRe hgap
    have hident : (a - child) * ((3 / 2) * T.geometry.epsilon p * J) =
        (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J := by ring
    have hcoef : 0 ≤ (3 : ℝ) / 8 * J :=
      mul_nonneg (by norm_num) hJnonneg
    have hmul : (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J ≤
        (3 / 8) * E.precision * J := by
      calc (3 / 8) * (4 * (a - child) * T.geometry.epsilon p) * J
          = (4 * (a - child) * T.geometry.epsilon p) * ((3 / 8) * J) := by ring
        _ ≤ E.precision * ((3 / 8) * J) :=
            mul_le_mul_of_nonneg_right habsorb hcoef
        _ = (3 / 8) * E.precision * J := by ring
    exact hscaleLe.trans (le_of_eq hident |>.trans hmul)
  have hprod : Real.exp ((3 / 8) * E.precision * J) * Real.exp (-E.precision * J) =
      Real.exp (-(5 / 8) * E.precision * J) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hnormExp : ‖Complex.exp (((a - child : ℝ) : ℂ) * scale)‖ =
      Real.exp ((a - child) * scale.re) := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul]
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) * scale) * (Eh.raw sign label).jet [] z‖
      = ‖Complex.exp (((a - child : ℝ) : ℂ) * scale) * (E.raw sign).jet [] z‖ := by
        rw [hjet]
    _ ≤ ‖Complex.exp (((a - child : ℝ) : ℂ) * scale)‖ * ‖(E.raw sign).jet [] z‖ :=
        norm_mul_le _ _
    _ = Real.exp ((a - child) * scale.re) * ‖(E.raw sign).jet [] z‖ := by rw [hnormExp]
    _ ≤ Real.exp ((3 / 8) * E.precision * J) * ‖(E.raw sign).jet [] z‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hReGap) (norm_nonneg _)
    _ ≤ Real.exp ((3 / 8) * E.precision * J) *
          (E.constant * Real.exp (-E.precision * J)) :=
        mul_le_mul_of_nonneg_left hraw (Real.exp_pos _).le
    _ = E.constant * Real.exp (-(5 / 8) * E.precision * J) := by
        rw [← hprod]
        ring

end EarlierTermHelpers

/-- Earlier children are suppressed on the new collars with one constant and one precision, along
`readyFilter`. Source: 03-separation.tex:1065–1102,1378–1380. -/
theorem uniform_earlier_child_terms_decay {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (a : ℝ) (hp : p.val + 1 < m)
    (U : UniformEarlierUpgrades P a) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision)
    {R'' : PacketRequest m n k b} (S' : ControlledHistoryFamily D R'')
    (hrefines : (childRequestAt C P.request p ell a ε hε).Refines R'')
    {shift : ℝ} (hshift : 0 ≤ shift)
    (hrel : P.source.Successor shift S') (hexpr : ExpressionsKept P.source.family S'.family) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ c' : ℝ, ∀ᶠ x in readyFilter S'.family,
      (S'.family.test x.1).path.anchor + c' ≤ x.2 → ∀ sign (b' : ℝ),
      b' ∈ earlierChildSet C p ell a →
      ∀ z ∈ ((S'.family.test x.1).geometry.room sign p).collar, z.re = x.2 →
      z ∈ (S'.evaluation x.1).domain sign (PacketLabel.child p (prefixCoefficients ell p) b') →
        ‖Complex.exp (((a - b' : ℝ) : ℂ) *
            (((S'.family.test x.1).geometry.determination sign p).scale p z)) *
          ((S'.evaluation x.1).raw sign (PacketLabel.child p (prefixCoefficients ell p) b')).jet
            [] z‖ ≤
        K * Real.exp (-c * (S'.family.test x.1).path.joinCost p x.2) := by
  classical
  let S := earlierChildSet C p ell a
  have hS : S.Finite := earlierChildSet_finite C p ell a
  let konst : ℝ → ℝ := fun child =>
    if hc : child ∈ S then (U child hc).constant else 1
  let prec : ℝ → ℝ := fun child =>
    if hc : child ∈ S then (U child hc).precision else 1
  let ts := hS.toFinset
  rcases hrefines with ⟨_, _, _, _, _, hmaxJoin, _, _, _, hTaylor, _, _, _⟩
  have hchildMax :
      (childRequestAt C P.request p ell a ε hε).maximumJoinEpsilon p =
        min (P.request.maximumJoinEpsilon p) ε := by
    simp [childRequestAt]
  have hmemberEpsilon (q : ℕ) : (S'.family.test q).geometry.epsilon p ≤ ε := by
    calc (S'.family.test q).geometry.epsilon p
        ≤ R''.maximumJoinEpsilon p := (S'.family.test q).join_epsilon_guard p
      _ ≤ (childRequestAt C P.request p ell a ε hε).maximumJoinEpsilon p := hmaxJoin p
      _ = min (P.request.maximumJoinEpsilon p) ε := hchildMax
      _ ≤ ε := min_le_right _ _
  have hcommonEpsilon : S'.geometry.epsilon p ≤ ε := by
    change S'.controls.epsilon p ≤ ε
    rw [← S'.controls.epsilon_fixed 0 p]
    exact hmemberEpsilon 0
  have horder : 2 ≤ R''.taylorOrder := by
    have hchildOrder : 2 ≤ (childRequestAt C P.request p ell a ε hε).taylorOrder := by
      simp [childRequestAt]
    exact hchildOrder.trans hTaylor
  have hm : 1 < m := by have hp' := p.isLt; omega
  obtain ⟨K, hK, hKge⟩ : ∃ K : ℝ, 0 < K ∧ ∀ child (hc : child ∈ S),
      (U child hc).constant ≤ K := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨child, hc⟩ := hne
        exact ⟨child, hS.mem_toFinset.mpr hc⟩
      let img := ts.image konst
      have himg : img.Nonempty := by
        obtain ⟨child, hc⟩ := hts
        exact ⟨konst child, Finset.mem_image.mpr ⟨child, hc, rfl⟩⟩
      let Kmax := img.max' himg
      have hKmax : 0 < Kmax := by
        unfold Kmax
        obtain ⟨child, hc, hcEq⟩ := Finset.mem_image.mp (img.max'_mem himg)
        have hcS : child ∈ S := hS.mem_toFinset.mp hc
        have hconst : konst child = (U child hcS).constant := by
          simp [konst, dite_eq_left hcS]
        rw [← hcEq, hconst]
        have hpositive : 0 < ((U child hcS).upgrade 0).constant :=
          ((U child hcS).upgrade 0).constant_positive
        exact lt_of_lt_of_le hpositive ((U child hcS).constant_bound 0)
      refine ⟨Kmax, hKmax, ?_⟩
      intro child hc
      have hcF : child ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : konst child ∈ img := Finset.mem_image.mpr ⟨child, hcF, rfl⟩
      have hle : konst child ≤ Kmax := by
        unfold Kmax
        exact Finset.le_max' img (konst child) hmem
      simpa [konst, dite_eq_left hc] using hle
    · exact ⟨1, by norm_num, fun child hc => (hne ⟨child, hc⟩).elim⟩
  obtain ⟨c, hc, hcge⟩ : ∃ c : ℝ, 0 < c ∧ ∀ child (hc : child ∈ S),
      c ≤ (5 / 8) * (U child hc).precision := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨child, hc⟩ := hne
        exact ⟨child, hS.mem_toFinset.mpr hc⟩
      let img := ts.image prec
      have himg : img.Nonempty := by
        obtain ⟨child, hc⟩ := hts
        exact ⟨prec child, Finset.mem_image.mpr ⟨child, hc, rfl⟩⟩
      let pmin := img.min' himg
      have hpmin : 0 < pmin := by
        unfold pmin
        obtain ⟨child, hc, hcEq⟩ := Finset.mem_image.mp (img.min'_mem himg)
        have hcS : child ∈ S := hS.mem_toFinset.mp hc
        have hprec : prec child = (U child hcS).precision := by
          simp [prec, dite_eq_left hcS]
        rw [← hcEq, hprec]
        exact (U child hcS).precision_positive
      refine ⟨pmin / 2, div_pos hpmin (by norm_num), ?_⟩
      intro child hcS
      have hcF : child ∈ ts := hS.mem_toFinset.mpr hcS
      have hmem : prec child ∈ img := Finset.mem_image.mpr ⟨child, hcF, rfl⟩
      have hle : pmin ≤ prec child := by
        unfold pmin
        exact Finset.min'_le img (prec child) hmem
      have hprec : prec child = (U child hcS).precision := by
        simp [prec, dite_eq_left hcS]
      rw [hprec] at hle
      have hhalf : pmin / 2 ≤ (U child hcS).precision / 2 :=
        div_le_div_of_nonneg_right hle (by norm_num)
      have hfive : (U child hcS).precision / 2 ≤
          (5 / 8) * (U child hcS).precision := by
        calc (U child hcS).precision / 2
            = (1 / 2) * (U child hcS).precision := by ring
          _ ≤ (5 / 8) * (U child hcS).precision :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (U child hcS).precision_positive.le
      exact hhalf.trans hfive
    · exact ⟨1, by norm_num, fun child hcS => (hne ⟨child, hcS⟩).elim⟩
  have herrAtTop : ∀ᶠ u in atTop, S'.family.geometry_error.value u ≤ 1 / 8 := by
    have hlt : ∀ᶠ u in atTop, S'.family.geometry_error.value u < 1 / 8 :=
      (tendsto_order.mp S'.family.geometry_error.tends_zero).2
        ((1 : ℝ) / 8) (by norm_num)
    exact hlt.mono fun _ hu => hu.le
  have herr := readyFilter_of_atTop S'.family herrAtTop
  -- the placement and the far readiness of each earlier child past one position after the anchor
  have hplacedEach : ∀ child (hc : child ∈ S), ∃ c' : ℝ, ∀ᶠ x in readyFilter S'.family,
      (S'.family.test x.1).path.anchor + c' ≤ x.2 → ∀ sign (z : ℂ), z.re = x.2 →
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
        z ∈ (((U child hc).upgrade x.1).selected.geometry.room sign p).fringe ∧
          (((U child hc).upgrade x.1).selected.geometry.room sign p).good z.re +
            (((U child hc).upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
              signedHeight sign z := by
    intro child hchild
    have heps : 2 * S'.geometry.epsilon p ≤ (U child hchild).epsilon := by
      calc 2 * S'.geometry.epsilon p ≤ 2 * ε :=
            mul_le_mul_of_nonneg_left hcommonEpsilon (by norm_num)
        _ ≤ (U child hchild).epsilon := (hsmall child hchild).1
    exact uniform_earlier_collar_placement P (U child hchild) S' hshift hrel hexpr horder heps hm
  choose cpl hcpl using hplacedEach
  let cpos : ℝ → ℝ := fun child =>
    if hc : child ∈ S then max (cpl child hc) (clockValue (U child hc).far) else 0
  let cmax : ℝ := ∑ child ∈ ts, |cpos child|
  have hcmax : ∀ child (hc : child ∈ S),
      max (cpl child hc) (clockValue (U child hc).far) ≤ cmax := by
    intro child hc
    have hcF : child ∈ ts := hS.mem_toFinset.mpr hc
    have h₁ : cpos child ≤ |cpos child| := le_abs_self _
    have h₂ : |cpos child| ≤ cmax :=
      Finset.single_le_sum (f := fun c => |cpos c|) (fun _ _ => abs_nonneg _) hcF
    have h₃ : cpos child = max (cpl child hc) (clockValue (U child hc).far) := by
      simp only [cpos, dif_pos hc]
    linarith
  have hplacement : ∀ᶠ x in readyFilter S'.family,
      ∀ child ∈ S, ∀ hc : child ∈ S, (S'.family.test x.1).path.anchor + cmax ≤ x.2 →
        ∀ sign (z : ℂ), z.re = x.2 →
        z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
        z ∈ (((U child hc).upgrade x.1).selected.geometry.room sign p).fringe ∧
          (((U child hc).upgrade x.1).selected.geometry.room sign p).good z.re +
            (((U child hc).upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
              signedHeight sign z := by
    rw [Filter.eventually_all_finite hS]
    intro child hchild
    filter_upwards [hcpl child hchild] with x hx
    intro hc hxc sign z hre hz
    have hproof : hc = hchild := Subsingleton.elim _ _
    subst hc
    exact hx (le_trans ((add_le_add_iff_left _).2 ((le_max_left _ _).trans (hcmax child hchild))) hxc) sign z hre hz
  have hfar : ∀ᶠ x in readyFilter S'.family,
      ∀ child ∈ S, ∀ hc : child ∈ S, (S'.family.test x.1).path.anchor + cmax ≤ x.2 →
        (U child hc).far.Ready (S'.family.test x.1).path x.2 := by
    rw [Filter.eventually_all_finite hS]
    intro child hchild
    filter_upwards [uniform_child_far_ready P (U child hchild) S' hexpr] with x hx
    intro hc hxc
    have hproof : hc = hchild := Subsingleton.elim _ _
    subst hc
    exact hx (le_trans ((add_le_add_iff_left _).2 ((le_max_right _ _).trans (hcmax child hchild))) hxc)
  refine ⟨K, c, hK, hc, cmax, ?_⟩
  filter_upwards [herr, hplacement, hfar] with x hxErr hxPlacement₀ hxFar₀
  intro hxc sign child hcS z hz hre hdom
  have hxPlacement : ∀ child ∈ S, ∀ hc : child ∈ S, ∀ sign (z : ℂ), z.re = x.2 →
      z ∈ ((S'.family.test x.1).geometry.room sign p).collar →
      z ∈ (((U child hc).upgrade x.1).selected.geometry.room sign p).fringe ∧
        (((U child hc).upgrade x.1).selected.geometry.room sign p).good z.re +
          (((U child hc).upgrade x.1).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z :=
    fun child h hc => hxPlacement₀ child h hc hxc
  have hxFar : ∀ child ∈ S, ∀ hc : child ∈ S,
      (U child hc).far.Ready (S'.family.test x.1).path x.2 :=
    fun child h hc => hxFar₀ child h hc hxc
  have hlt : child < a := Set.mem_Iio.mp hcS.2
  let G := P.member x.1
  let Uc := U child hcS
  let E := Uc.upgrade x.1
  let T := S'.family.test x.1
  have hmemberPath : SamePacketPath G.test (P.source.family.test x.1) :=
    samePacketPath_of_heq_left (P.coupling.selection.request x.1)
      (P.coupling.selection.tests x.1)
  have hpath : SamePacketPath G.test T := samePacketPath_trans hmemberPath (hrel x.1).1
  have hlifts : (S'.evaluation x.1).lift = (G.evaluation ()).lift := by
    calc (S'.evaluation x.1).lift = (P.source.evaluation x.1).lift :=
          (hrel x.1).2.2.1
      _ = (G.evaluation ()).lift := (P.coupling.selection.lifts x.1).symm
  have herrz : T.geometry.error.value z.re ≤ 1 / 8 := by
    have hzstart : T.path.start < x.2 := by
      have hzroom : (T.geometry.room sign p).start < x.2 := by
        simpa [T, hre] using hz.1.1
      rw [T.geometry.common_start sign p] at hzroom
      exact lt_of_le_of_lt T.geometry.path_start hzroom
    have herrBase : T.geometry.error.value x.2 ≤ 1 / 8 := by
      have h := hxErr hzstart
      exact (S'.family.geometry_error_bound x.1 x.2 (by
        rw [← hre]
        exact T.cut_le_re_of_mem_room hz.1)).trans h
    simpa [hre] using herrBase
  have hplace := hxPlacement child hcS hcS sign z hre hz
  have hfarMember : Uc.far.Ready (P.source.family.test x.1).path z.re := by
    have hfarAtX := ready_of_same_path (samePacketPath_symm (hrel x.1).1) Uc.far x.2
      (hxFar child hcS hcS)
    simpa [hre] using hfarAtX
  have hready : E.far.threshold.Ready G.test.path z.re :=
    Uc.far_ready x.1 z.re hfarMember
  have hmemberEps : T.geometry.epsilon p ≤ ε := hmemberEpsilon x.1
  have habsorb : 4 * (a - child) * T.geometry.epsilon p ≤ E.precision := by
    have hcoef : 0 ≤ 4 * (a - child) := by nlinarith
    calc 4 * (a - child) * T.geometry.epsilon p ≤ 4 * (a - child) * ε :=
          mul_le_mul_of_nonneg_left hmemberEps hcoef
      _ ≤ Uc.precision := (hsmall child hcS).2
      _ ≤ E.precision := Uc.precision_bound x.1
  have hone := earlier_one_child_on_collar_uniform hp G a child hlt E T
    (S'.evaluation x.1) hpath hlifts habsorb sign z hz herrz hplace.1 hplace.2 hready hdom
  let J := T.path.joinCost p x.2
  have hJeq : T.path.joinCost p z.re = J := by simp [J, hre]
  have hstart : (T.geometry.room sign p).start < x.2 := by
    simpa [T, hre] using hz.1.1
  have hrate : 0 < T.path.rate p x.2 := T.geometry.rates_positive sign p x.2 hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hprec : c ≤ (5 / 8) * E.precision := by
    calc c ≤ (5 / 8) * Uc.precision := hcge child hcS
      _ ≤ (5 / 8) * E.precision :=
        mul_le_mul_of_nonneg_left (Uc.precision_bound x.1) (by norm_num)
  have hdecay : -(5 / 8) * E.precision * J ≤ -c * J := by
    have hmul : c * J ≤ (5 / 8) * E.precision * J :=
      mul_le_mul_of_nonneg_right hprec hJnonneg
    linarith
  have hconst : E.constant ≤ K := (Uc.constant_bound x.1).trans (hKge child hcS)
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) *
        (T.geometry.determination sign p).scale p z) *
        ((S'.evaluation x.1).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖
      ≤ E.constant * Real.exp (-(5 / 8) * E.precision * J) := by
        simpa [T, J, hJeq] using hone
    _ ≤ E.constant * Real.exp (-c * J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay) E.constant_positive.le
    _ ≤ K * Real.exp (-c * J) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

end Hilbert16.Separation
