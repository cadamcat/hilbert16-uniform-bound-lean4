import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ChildIsolation.FiniteBudget
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.ChildCollarChoice
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.EarlierCollarPlacement
/-!
# Earlier children on the new collar

On the level-`p` collar of the later state of a finite child transition, each
earlier child `b < a` contributes `exp ((a − b) Z_p) raw_b`. Eventually the collar
lies in the selected region of the child's upgrade, where the raw function is the
upgrade's and is `O(exp (−c_b V_p))`; the small collar parameter makes the finite
multiplier cost at most half of that precision.
Source: 03-separation.tex:1080–1094.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


/-- `exp x ≤ 1 / (1 - x)` on the half-open unit interval, by the mean-value theorem. -/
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

/-- A coupled far threshold is eventually ready on the coupled path. -/
private theorem upgrade_far_eventually {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (far : CoupledFarThreshold G.coupled) :
    ∀ᶠ u in atTop, far.threshold.Ready G.test.path u := by
  change ∀ᶠ u in atTop, ∀ e ∈ far.threshold.comparisons,
    e.2 ≤ e.1.eval G.test.path u
  have hlist : ∀ L : List (RateExpression m × ℝ),
      (∀ e ∈ L, ∃ t ∈ G.family.threshold.comparisons, e.1 = t.1) →
      ∀ᶠ u in atTop, ∀ e ∈ L, e.2 ≤ e.1.eval G.test.path u := by
    intro L
    induction L with
    | nil =>
      intro _
      exact Eventually.of_forall fun _ _ he => by cases he
    | cons e es ih =>
      intro hexpr
      obtain ⟨t, htmem, htEq⟩ := hexpr e (List.mem_cons_self (a := e) (l := es))
      have hhead : ∀ᶠ u in atTop, e.2 ≤ e.1.eval G.test.path u := by
        have htend :=
          (G.family.comparisons_diverge () t htmem).eventually (eventually_ge_atTop e.2)
        rw [← htEq] at htend
        exact htend
      have htail := ih fun e' he' => hexpr e' (List.mem_cons_of_mem e he')
      exact (hhead.and htail).mono fun _ ⟨hu_head, hu_tail⟩ e' he' => by
        rcases List.mem_cons.mp he' with rfl | hmem
        · exact hu_head
        · exact hu_tail e' hmem
  exact hlist far.threshold.comparisons far.expressions

/-- On the new collar, one earlier upgrade absorbs `exp((a - child) Z_p)` and leaves
five eighths of its precision. `Re Z_p ≤ (3/2) ε V` spends at most three eighths once
`4 (a - child) ε ≤ precision`. -/
private theorem earlier_one_child_on_collar {p : Fin m} {ell : Space m}
    (hp : p.val + 1 < m) (G : SelectedCoupledPrefix V p ell) (a child : ℝ)
    (hlt : child < a) (E : EarlierChildUpgrade G child) (h : V.History)
    (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (habsorb : 4 * (a - child) *
      ((V.state h).family.test ()).geometry.epsilon p ≤ E.precision)
    (sign : Bool) (z : ℂ)
    (hz : z ∈ (((V.state h).family.test ()).geometry.room sign p).collar)
    (herr : ((V.state h).family.test ()).geometry.error.value z.re ≤ 1 / 8)
    (hfringe : z ∈ (E.selected.geometry.room sign p).fringe)
    (hheight : (E.selected.geometry.room sign p).good z.re +
      (E.selected.geometry.room sign p).collarWidth z.re < signedHeight sign z)
    (hready : E.far.threshold.Ready G.test.path z.re)
    (hdom : z ∈ ((V.state h).evaluation ()).domain sign
      (PacketLabel.child p (prefixCoefficients ell p) child)) :
    ‖Complex.exp (((a - child : ℝ) : ℂ) *
        ((((V.state h).family.test ()).geometry.determination sign p).scale p z)) *
      (((V.state h).evaluation ()).raw sign
        (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖ ≤
      E.constant * Real.exp (-(5 / 8) * E.precision *
        ((V.state h).family.test ()).path.joinCost p z.re) := by
  let T := (V.state h).family.test ()
  let Eh := (V.state h).evaluation ()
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

/-- Earlier children are suppressed on the new collar. -/
theorem earlier_child_terms_decay {p : Fin m} {ell : Space m} (hp : p.val + 1 < m)
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (earlier : EarlierChildrenUpgraded G a)
    (h : V.History) (hpath : SamePacketPath G.test ((V.state h).family.test ()))
    (hlifts : ((V.state h).evaluation ()).lift = (G.evaluation ()).lift)
    (hchoice : ChildCollarChoice G a earlier h) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ᶠ u in atTop, ∀ sign (b : ℝ), b ∈ earlierChildSet C p ell a →
      ∀ z ∈ (((V.state h).family.test ()).geometry.room sign p).collar, z.re = u →
      z ∈ ((V.state h).evaluation ()).domain sign
        (PacketLabel.child p (prefixCoefficients ell p) b) →
        ‖Complex.exp (((a - b : ℝ) : ℂ) *
            ((((V.state h).family.test ()).geometry.determination sign p).scale p z)) *
          (((V.state h).evaluation ()).raw sign
            (PacketLabel.child p (prefixCoefficients ell p) b)).jet [] z‖ ≤
        K * Real.exp (-c * ((V.state h).family.test ()).path.joinCost p u) := by
  classical
  let S := earlierChildSet C p ell a
  have hS : S.Finite := earlierChildSet_finite C p ell a
  let prec : ℝ → ℝ := fun c => if hc : c ∈ S then (earlier c hc).precision else 1
  let konst : ℝ → ℝ := fun c => if hc : c ∈ S then (earlier c hc).constant else 1
  let ts := hS.toFinset
  obtain ⟨K, hK, hKge⟩ : ∃ K : ℝ, 0 < K ∧ ∀ c (hc : c ∈ S), (earlier c hc).constant ≤ K := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, hS.mem_toFinset.mpr hc⟩
      let img := ts.image konst
      have himg : img.Nonempty := by
        obtain ⟨c, hc⟩ := hts
        exact ⟨konst c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      let m := img.max' himg
      have hmpos : 0 < m := by
        unfold m
        obtain ⟨c, hc, hcEq⟩ := Finset.mem_image.mp (img.max'_mem himg)
        have hcS : c ∈ S := hS.mem_toFinset.mp hc
        have hconst : konst c = (earlier c hcS).constant := by simp [konst, dite_eq_left hcS]
        rw [← hcEq, hconst]
        exact (earlier c hcS).constant_positive
      refine ⟨m, hmpos, ?_⟩
      intro c hc
      have hcF : c ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : konst c ∈ img := Finset.mem_image.mpr ⟨c, hcF, rfl⟩
      have hle : konst c ≤ m := by
        unfold m
        exact Finset.le_max' img (konst c) hmem
      simpa [konst, dite_eq_left hc] using hle
    · exact ⟨1, by norm_num, fun c hc => (hne ⟨c, hc⟩).elim⟩
  obtain ⟨c0, hc0, hc0le⟩ : ∃ c0 : ℝ, 0 < c0 ∧ ∀ c (hc : c ∈ S),
      c0 ≤ (5 / 8) * (earlier c hc).precision := by
    by_cases hne : S.Nonempty
    · have hts : ts.Nonempty := by
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, hS.mem_toFinset.mpr hc⟩
      let img := ts.image prec
      have himg : img.Nonempty := by
        obtain ⟨c, hc⟩ := hts
        exact ⟨prec c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
      let m := img.min' himg
      have hmpos : 0 < m := by
        unfold m
        obtain ⟨c, hc, hcEq⟩ := Finset.mem_image.mp (img.min'_mem himg)
        have hcS : c ∈ S := hS.mem_toFinset.mp hc
        have hprec : prec c = (earlier c hcS).precision := by simp [prec, dite_eq_left hcS]
        rw [← hcEq, hprec]
        exact (earlier c hcS).precision_positive
      refine ⟨m / 2, div_pos hmpos (by norm_num), ?_⟩
      intro c hc
      have hcF : c ∈ ts := hS.mem_toFinset.mpr hc
      have hmem : prec c ∈ img := Finset.mem_image.mpr ⟨c, hcF, rfl⟩
      have hle : m ≤ prec c := by
        unfold m
        exact Finset.min'_le img (prec c) hmem
      have hprec : prec c = (earlier c hc).precision := by simp [prec, dite_eq_left hc]
      rw [hprec] at hle
      have hhalf : m / 2 ≤ (earlier c hc).precision / 2 :=
        div_le_div_of_nonneg_right hle (by norm_num)
      have hfive : (earlier c hc).precision / 2 ≤
          (5 / 8) * (earlier c hc).precision := by
        calc (earlier c hc).precision / 2
            = (1 / 2) * (earlier c hc).precision := by ring
          _ ≤ (5 / 8) * (earlier c hc).precision :=
            mul_le_mul_of_nonneg_right (by norm_num)
              (earlier c hc).precision_positive.le
      exact hhalf.trans hfive
    · exact ⟨1, by norm_num, fun c hc => (hne ⟨c, hc⟩).elim⟩
  let T := (V.state h).family.test ()
  have herr : ∀ᶠ u in atTop, T.geometry.error.value u ≤ (1 : ℝ) / 8 := by
    have hlt : ∀ᶠ u in atTop, T.geometry.error.value u < (1 : ℝ) / 8 :=
      (tendsto_order.mp T.geometry.error.tends_zero).2 ((1 : ℝ) / 8) (by norm_num)
    exact hlt.mono fun _ hu => hu.le
  have hreadyAll : ∀ᶠ u in atTop, ∀ c ∈ S, ∀ hc : c ∈ S,
      (earlier c hc).far.threshold.Ready G.test.path u := by
    rw [Filter.eventually_all_finite hS]
    intro c hc
    refine (upgrade_far_eventually G (earlier c hc).far).mono ?_
    intro u hu _hc
    exact hu
  have hcollarAll : ∀ᶠ u in atTop, ∀ c ∈ S, ∀ hc : c ∈ S, ∀ sign (z : ℂ), z.re = u →
      z ∈ (T.geometry.room sign p).collar →
      z ∈ ((earlier c hc).selected.geometry.room sign p).fringe ∧
        ((earlier c hc).selected.geometry.room sign p).good z.re +
          ((earlier c hc).selected.geometry.room sign p).collarWidth z.re <
            signedHeight sign z := by
    rw [Filter.eventually_all_finite hS]
    intro c hc
    refine (earlier_collar_eventually G (earlier c hc) h hpath hchoice.taylor
      (hchoice.epsilon_earlier c hc)).mono ?_
    intro u hu _hc sign z hre hz
    exact hu sign z hre hz
  refine ⟨K, c0, hK, hc0, ?_⟩
  refine (herr.and (hreadyAll.and hcollarAll)).mono ?_
  intro u ⟨huErr, huReady, huCol⟩ sign child hchild z hz hre hdom
  have hplace := huCol child hchild hchild sign z hre hz
  have herrz : T.geometry.error.value z.re ≤ 1 / 8 := by simpa [hre] using huErr
  have hreadyZ : (earlier child hchild).far.threshold.Ready G.test.path z.re := by
    rw [hre]
    exact huReady child hchild hchild
  have hone := earlier_one_child_on_collar hp G a child hchild.2 (earlier child hchild) h hpath
    hlifts
    (hchoice.epsilon_absorb child hchild) sign z hz herrz hplace.1 hplace.2
    hreadyZ hdom
  set J := T.path.joinCost p u
  have hJeq : T.path.joinCost p z.re = J := by simp [J, hre]
  have hstart : (T.geometry.room sign p).start < u := by simpa [hre] using hz.1.1
  have hrate : 0 < T.path.rate p u := T.geometry.rates_positive sign p u hstart
  have hJnonneg : 0 ≤ J := by
    unfold J
    rw [FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hdecay : -(5 / 8) * (earlier child hchild).precision * J ≤ -c0 * J := by
    have hmul : c0 * J ≤ (5 / 8) * (earlier child hchild).precision * J :=
      mul_le_mul_of_nonneg_right (hc0le child hchild) hJnonneg
    linarith
  have hconst : (earlier child hchild).constant ≤ K := hKge child hchild
  calc ‖Complex.exp (((a - child : ℝ) : ℂ) *
          ((T.geometry.determination sign p).scale p z)) *
        (((V.state h).evaluation ()).raw sign
          (PacketLabel.child p (prefixCoefficients ell p) child)).jet [] z‖
      ≤ (earlier child hchild).constant *
          Real.exp (-(5 / 8) * (earlier child hchild).precision * J) := by
        simpa [T, hJeq] using hone
    _ ≤ (earlier child hchild).constant * Real.exp (-c0 * J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdecay)
          (earlier child hchild).constant_positive.le
    _ ≤ K * Real.exp (-c0 * J) :=
        mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

end Hilbert16.Separation
