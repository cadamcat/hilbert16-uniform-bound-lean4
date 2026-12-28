import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.InverseActionDeriv
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.PassageActionRoom
/-! # Regularity of the endpoint path of the residual passage -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Filter
open scoped Topology
open Hilbert16.AdditiveA (inverseAction inverseAction_spec inverseActionRoom)

/-- The clocks and corrections of the endpoint path: `(q, δ, Q)` with the clocks in the wide
clock room of either side and a small correction. -/
def passagePathRoom (θ s ε : ℝ) : Set (ℂ × ℂ × ℂ) :=
  {p | (p.1, p.2.2) ∈ additiveWideClockRoom θ s ε true ∪ additiveWideClockRoom θ s ε false ∧
    ‖p.2.1‖ < 1 / 1024}

private lemma analyticAt_complexLog {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ Complex.log z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem hz] with w hw
  exact Complex.differentiableAt_log hw

private lemma hasDerivAt_smoothStep (x : ℝ) :
    HasDerivAt smoothStep (smoothStepDeriv x) x := by
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have h₂ := hid.pow 2
  have h₃ := hid.pow 3
  have hpoly : HasDerivAt (fun y : ℝ => 3 * y ^ 2 - 2 * y ^ 3)
      (6 * x * (1 - x)) x := by
    convert (h₂.const_mul 3).sub (h₃.const_mul 2) using 1 <;> ring
  change HasDerivAt (fun y : ℝ => 3 * y ^ 2 - 2 * y ^ 3) (6 * x * (1 - x)) x
  exact hpoly

private lemma hasDerivAt_smoothStep_affine (k x : ℝ) :
    HasDerivAt (fun t : ℝ => smoothStep (3 * t - k))
      (3 * smoothStepDeriv (3 * x - k)) x := by
  have ha : HasDerivAt (fun t : ℝ => 3 * t - k) 3 x := by
    have hmul : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 3
    exact hmul.sub_const k
  simpa only [Function.comp_def, mul_comm] using
    (hasDerivAt_smoothStep (3 * x - k)).comp x ha

private lemma inverseAction_smoothStep_hasDerivAt {q δ A₀ A₁ : ℂ} {k τ : ℝ}
    (hroom : (q, δ, A₀ + (smoothStep (3 * τ - k) : ℂ) * (A₁ - A₀)) ∈ inverseActionRoom) :
    HasDerivAt
      (fun σ : ℝ => inverseAction (q, δ,
        A₀ + (smoothStep (3 * σ - k) : ℂ) * (A₁ - A₀)))
      ((3 * smoothStepDeriv (3 * τ - k) : ℂ) * (A₁ - A₀) /
        (1 + δ * q / inverseAction (q, δ,
          A₀ + (smoothStep (3 * τ - k) : ℂ) * (A₁ - A₀)))) τ := by
  have hnear : ∀ p ∈ inverseActionRoom,
      ‖inverseAction p - p.2.2‖ ≤ ‖p.2.2‖ / 4 := by
    intro p hp
    have hδ : ‖p.2.1‖ ≤ 1 / 64 := hp.1.le
    calc
      ‖inverseAction p - p.2.2‖ ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ :=
        (inverseAction_spec.2 p hp).2.1
      _ ≤ 16 * (1 / 64) * ‖p.2.2‖ := by gcongr
      _ = ‖p.2.2‖ / 4 := by ring
  have hline := Hilbert16.AdditiveA.hasDerivAt_inverseAction inverseAction_spec.1
    (fun p hp => (inverseAction_spec.2 p hp).1) hnear
    (τ := smoothStep (3 * τ - k)) (by
      convert hroom using 1 <;> simp)
  have hstep := hasDerivAt_smoothStep_affine k τ
  have hcomp := hline.2.scomp τ hstep
  convert hcomp using 1 <;> simp [Function.comp_def] <;> ring

private lemma additiveBPassagePath_actionRoom {θ s ε M : ℝ} {p : ℂ × ℂ × ℂ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ) ∈ inverseActionRoom := by
  rcases hp.1 with hclock | hclock
  · exact (additiveBActionPath_room hθ hM hs hε0 hε hclock hp.2 hτ).1
  · exact (additiveBActionPath_room hθ hM hs hε0 hε hclock hp.2 hτ).1

private lemma additiveBPassagePath_denominator_bound {θ s ε M : ℝ} {p : ℂ × ℂ × ℂ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    additiveBPassagePath M p.1 p.2.1 p.2.2 τ ≠ 0 ∧
      ‖p.2.1 * p.1 / additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ ≤ 1 / 2 := by
  let A := additiveBActionPath M p.1 p.2.2 τ
  let w := additiveBPassagePath M p.1 p.2.1 p.2.2 τ
  have hroom := additiveBPassagePath_actionRoom hθ hM hs hε0 hε hp hτ
  have hδ : ‖p.2.1‖ < 1 / 1024 := by linarith [hp.2]
  have hqpos : 0 < ‖p.1‖ := by
    have hqre : 3 < p.1.re := by
      rcases hp.1 with h | h <;>
        change θ < p.1.re ∧ _ at h <;> linarith
    have hqre0 : 0 < p.1.re := by linarith
    exact lt_of_lt_of_le hqre0 (Complex.re_le_norm p.1)
  have hnear := (inverseAction_spec.2 _ hroom).2.1
  have hclose : ‖w - A‖ ≤ (1 / 64 : ℝ) * ‖A‖ := by
    calc
      ‖w - A‖ ≤ 16 * ‖p.2.1‖ * ‖A‖ := by
        simpa [w, A, additiveBPassagePath] using hnear
      _ ≤ 16 * (1 / 1024) * ‖A‖ := by gcongr
      _ = (1 / 64 : ℝ) * ‖A‖ := by ring
  have hApos : 0 < ‖A‖ := by
    change ‖p.2.1‖ < 1 / 64 ∧ ‖p.1‖ / 2 < ‖A‖ ∧ _ at hroom
    exact lt_trans (by positivity) hroom.2.1
  have hAlower : ‖p.1‖ / 2 ≤ ‖A‖ := by
    change ‖p.2.1‖ < 1 / 64 ∧ ‖p.1‖ / 2 < ‖A‖ ∧ _ at hroom
    exact hroom.2.1.le
  have hAupper : ‖p.1‖ ≤ 2 * ‖A‖ := by linarith
  have hwlower : (63 / 64 : ℝ) * ‖A‖ ≤ ‖w‖ := by
    have htri : ‖A‖ ≤ ‖w - A‖ + ‖w‖ := by
      calc
        ‖A‖ = ‖(A - w) + w‖ := by congr 1 <;> ring
        _ ≤ ‖A - w‖ + ‖w‖ := norm_add_le _ _
        _ = ‖w - A‖ + ‖w‖ := by rw [show A - w = -(w - A) by ring, norm_neg]
    nlinarith [hclose]
  have hwpos : 0 < ‖w‖ := by
    have hqA : 0 < ‖p.1‖ / 2 := by positivity
    have hAl : ‖p.1‖ / 2 < ‖A‖ := by
      change ‖p.2.1‖ < 1 / 64 ∧ ‖p.1‖ / 2 < ‖A‖ ∧ _ at hroom
      exact hroom.2.1
    have hApos' : 0 < ‖A‖ := lt_trans hqA hAl
    nlinarith [hwlower]
  have hmul : ‖p.2.1‖ * ‖p.1‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    calc
      ‖p.2.1‖ * ‖p.1‖ ≤ (1 / 1024 : ℝ) * (2 * ‖A‖) :=
        mul_le_mul (le_of_lt hδ) hAupper (norm_nonneg _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ‖w‖ := by nlinarith [hwlower]
  refine ⟨norm_pos_iff.mp hwpos, ?_⟩
  rw [Complex.norm_div, Complex.norm_mul]
  exact (div_le_iff₀ hwpos).2 (by simpa [mul_assoc] using hmul)

private lemma passagePath_outerClock_pos {θ s M ε : ℝ} {p : ℂ × ℂ × ℂ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hp : p ∈ passagePathRoom θ s ε) :
    0 < p.2.2.re := by
  rcases hp.1 with hclock | hclock
  all_goals
    change θ < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2.2‖ ∧
      s * Real.log ‖p.2.2‖ < (p.2.2 - p.1).re ∧ _ ∧ _ at hclock
    have hqre : 3 < p.1.re := lt_of_le_of_lt hθ hclock.1
    have hqnorm : 3 < ‖p.1‖ := hqre.trans_le (Complex.re_le_norm p.1)
    have hQnorm : 1 < ‖p.2.2‖ := by nlinarith [hclock.2.1]
    have hspos : 0 < s := by nlinarith
    have hlog : 0 < Real.log ‖p.2.2‖ := Real.log_pos hQnorm
    have hprod : 0 < s * Real.log ‖p.2.2‖ := mul_pos hspos hlog
    have hdiff := hclock.2.2.1
    have hqpos : 0 < p.1.re := by linarith
    have : p.1.re < p.2.2.re := by
      change s * Real.log ‖p.2.2‖ < p.2.2.re - p.1.re at hdiff
      linarith
    linarith

private lemma isOpen_additiveWideClockRoom (threshold slope angle : ℝ) (upper : Bool) :
    IsOpen (Hilbert16.AdditiveA.additiveWideClockRoom threshold slope angle upper) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change threshold < p.1.re ∧ 3 * ‖p.1‖ < ‖p.2‖ ∧
    slope * Real.log ‖p.2‖ < (p.2 - p.1).re ∧ _ ∧ _ at hp
  have h1 : ∀ᶠ q in nhds p, threshold < q.1.re :=
    ContinuousAt.eventually_lt continuousAt_const
      (Complex.continuous_re.comp continuous_fst).continuousAt hp.1
  have h2 : ∀ᶠ q in nhds p, 3 * ‖q.1‖ < ‖q.2‖ :=
    ContinuousAt.eventually_lt
      (continuous_const.mul (continuous_norm.comp continuous_fst)).continuousAt
      (continuous_norm.comp continuous_snd).continuousAt hp.2.1
  have hp2_pos : 0 < ‖p.2‖ :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (norm_nonneg _)) hp.2.1
  have hlog : ContinuousAt Real.log ‖p.2‖ := Real.continuousAt_log (ne_of_gt hp2_pos)
  have hnorm : ContinuousAt (fun q : ℂ × ℂ => ‖q.2‖) p :=
    (continuous_norm.comp continuous_snd).continuousAt
  have hcomp : ContinuousAt (fun q : ℂ × ℂ => Real.log ‖q.2‖) p :=
    ContinuousAt.comp' hlog hnorm
  have hmul : ContinuousAt (fun q : ℂ × ℂ => slope * Real.log ‖q.2‖) p :=
    continuousAt_const.mul hcomp
  have hdiff : ContinuousAt (fun q : ℂ × ℂ => (q.2 - q.1).re) p := by fun_prop
  have h3 : ∀ᶠ q in nhds p, slope * Real.log ‖q.2‖ < (q.2 - q.1).re :=
    ContinuousAt.eventually_lt hmul hdiff hp.2.2.1
  have hleft : ContinuousAt (fun q : ℂ × ℂ => -(angle * q.1.re)) p := by fun_prop
  have hright : ContinuousAt (fun q : ℂ × ℂ =>
      (if upper then q.1.im else -q.1.im)) p := by
      cases upper <;> simp <;> fun_prop
  have h4 : ∀ᶠ q in nhds p, -(angle * q.1.re) <
      (if upper then q.1.im else -q.1.im) :=
    ContinuousAt.eventually_lt hleft hright hp.2.2.2.1
  have hleft' : ContinuousAt (fun q : ℂ × ℂ => -(angle * q.2.re)) p := by fun_prop
  have hright' : ContinuousAt (fun q : ℂ × ℂ =>
      (if upper then q.2.im else -q.2.im)) p := by
    cases upper <;> simp <;> fun_prop
  have h5 : ∀ᶠ q in nhds p, -(angle * q.2.re) <
      (if upper then q.2.im else -q.2.im) :=
    ContinuousAt.eventually_lt hleft' hright' hp.2.2.2.2
  exact h1.and (h2.and (h3.and (h4.and h5)))

private lemma passagePathRoom_isOpen (θ s ε : ℝ) : IsOpen (passagePathRoom θ s ε) := by
  unfold passagePathRoom
  have htrue : IsOpen {p : ℂ × ℂ × ℂ |
      (p.1, p.2.2) ∈ Hilbert16.AdditiveA.additiveWideClockRoom θ s ε true} :=
    (isOpen_additiveWideClockRoom θ s ε true).preimage (by fun_prop)
  have hfalse : IsOpen {p : ℂ × ℂ × ℂ |
      (p.1, p.2.2) ∈ Hilbert16.AdditiveA.additiveWideClockRoom θ s ε false} :=
    (isOpen_additiveWideClockRoom θ s ε false).preimage (by fun_prop)
  have hdelta : IsOpen {p : ℂ × ℂ × ℂ | ‖p.2.1‖ < 1 / 1024} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  convert (htrue.union hfalse).inter hdelta using 1 <;> ext p <;> simp

private lemma analyticAt_additiveBActionPath {M τ : ℝ} {p : ℂ × ℂ × ℂ}
    (hQ : 0 < p.2.2.re) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => additiveBActionPath M p.1 p.2.2 τ) p := by
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have hQpair : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2) p := analyticAt_snd
  have hQcoord : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) p.2 := analyticAt_snd
  have hQfull : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hlogTail : AnalyticAt ℂ (fun z : ℂ × ℂ => Complex.log z.2) p.2 :=
    (analyticAt_complexLog (Complex.mem_slitPlane_iff.mpr (Or.inl hQ))).comp hQcoord
  have hlog : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.log p.2.2) p :=
    hlogTail.comp hQpair
  have hML : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (M : ℂ) * Complex.log p.2.2) p :=
    analyticAt_const.mul hlog
  have hfirst : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => p.1 + (smoothStep (3 * τ) : ℂ) *
        ((M : ℂ) * Complex.log p.2.2)) p :=
    hq.add (analyticAt_const.mul hML)
  have hmiddle : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ =>
        (p.1 + (M : ℂ) * Complex.log p.2.2) +
          (smoothStep (3 * τ - 1) : ℂ) *
            (p.2.2 - p.1 - 2 * ((M : ℂ) * Complex.log p.2.2))) p := by
    refine (hq.add hML).add ((analyticAt_const).mul ?_)
    exact hQfull.sub hq |>.sub (analyticAt_const.mul hML)
  have hlast : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ =>
        (p.2.2 - (M : ℂ) * Complex.log p.2.2) +
          (smoothStep (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log p.2.2)) p := by
    exact (hQfull.sub hML).add (analyticAt_const.mul hML)
  simp only [additiveBActionPath]
  by_cases hfirstCase : τ ≤ 1 / 3
  · simp only [if_pos hfirstCase]
    exact hfirst
  · by_cases hmiddleCase : τ ≤ 2 / 3
    · simp only [if_neg hfirstCase, if_pos hmiddleCase]
      exact hmiddle
    · simp only [if_neg hfirstCase, if_neg hmiddleCase]
      exact hlast

private lemma analyticAt_additiveBActionPathDeriv {M τ : ℝ} {p : ℂ × ℂ × ℂ}
    (hQ : 0 < p.2.2.re) :
    AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => additiveBActionPathDeriv M p.1 p.2.2 τ) p := by
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have hQpair : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2) p := analyticAt_snd
  have hQcoord : AnalyticAt ℂ (fun z : ℂ × ℂ => z.2) p.2 := analyticAt_snd
  have hQfull : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have hlogTail : AnalyticAt ℂ (fun z : ℂ × ℂ => Complex.log z.2) p.2 :=
    (analyticAt_complexLog (Complex.mem_slitPlane_iff.mpr (Or.inl hQ))).comp hQcoord
  have hlog : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => Complex.log p.2.2) p :=
    hlogTail.comp hQpair
  have hML : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => (M : ℂ) * Complex.log p.2.2) p :=
    analyticAt_const.mul hlog
  have hfirst : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => (3 * smoothStepDeriv (3 * τ) : ℂ) *
        ((M : ℂ) * Complex.log p.2.2)) p := analyticAt_const.mul hML
  have hmiddle : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => (3 * smoothStepDeriv (3 * τ - 1) : ℂ) *
        (p.2.2 - p.1 - 2 * ((M : ℂ) * Complex.log p.2.2))) p := by
    exact analyticAt_const.mul (hQfull.sub hq |>.sub (analyticAt_const.mul hML))
  have hlast : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => (3 * smoothStepDeriv (3 * τ - 2) : ℂ) *
        ((M : ℂ) * Complex.log p.2.2)) p := analyticAt_const.mul hML
  simp only [additiveBActionPathDeriv]
  by_cases hfirstCase : τ ≤ 1 / 3
  · simp only [if_pos hfirstCase]
    exact hfirst
  · by_cases hmiddleCase : τ ≤ 2 / 3
    · simp only [if_neg hfirstCase, if_pos hmiddleCase]
      exact hmiddle
    · simp only [if_neg hfirstCase, if_neg hmiddleCase]
      exact hlast

private lemma analyticAt_additiveBPassagePath {θ s ε M : ℝ} {p : ℂ × ℂ × ℂ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => additiveBPassagePath M p.1 p.2.1 p.2.2 τ) p := by
  have hroom := additiveBPassagePath_actionRoom hθ hM hs hε0 hε hp hτ
  have hA := analyticAt_additiveBActionPath (M := M) (τ := τ)
    (passagePath_outerClock_pos hθ hM hs hp)
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have hδ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hinput : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => (p.1, p.2.1, additiveBActionPath M p.1 p.2.2 τ)) p :=
    hq.prod (hδ.prod hA)
  simpa [additiveBPassagePath] using
    (inverseAction_spec.1 _ hroom).comp₂ hq (hδ.prod hA)

private lemma analyticAt_additiveBPassagePathDeriv {θ s ε M : ℝ} {p : ℂ × ℂ × ℂ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ) p := by
  have hpath := analyticAt_additiveBPassagePath hθ hM hs hε0 hε hp hτ
  have hpathNe := (additiveBPassagePath_denominator_bound hθ hM hs hε0 hε hp hτ).1
  have hq : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p := analyticAt_fst
  have hδ : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have hnum := analyticAt_additiveBActionPathDeriv (M := M) (τ := τ)
    (passagePath_outerClock_pos hθ hM hs hp)
  have hquot : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => p.2.1 * p.1 /
        additiveBPassagePath M p.1 p.2.1 p.2.2 τ) p :=
    (hδ.mul hq).div hpath hpathNe
  have hden : AnalyticAt ℂ
      (fun p : ℂ × ℂ × ℂ => 1 + p.2.1 * p.1 /
        additiveBPassagePath M p.1 p.2.1 p.2.2 τ) p :=
    analyticAt_const.add hquot
  have hdenNe : 1 + p.2.1 * p.1 /
      additiveBPassagePath M p.1 p.2.1 p.2.2 τ ≠ 0 := by
    intro hz
    have hratio : p.2.1 * p.1 /
        additiveBPassagePath M p.1 p.2.1 p.2.2 τ = -1 := by
      linear_combination hz
    have hnorm : ‖p.2.1 * p.1 /
        additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ = 1 := by
      rw [hratio]
      norm_num
    have hbound := (additiveBPassagePath_denominator_bound hθ hM hs hε0 hε hp hτ).2
    linarith
  have hresult := hnum.div hden hdenNe
  change AnalyticAt ℂ
    ((fun p : ℂ × ℂ × ℂ => additiveBActionPathDeriv M p.1 p.2.2 τ) /
      (fun p => 1 + p.2.1 * p.1 /
        additiveBPassagePath M p.1 p.2.1 p.2.2 τ)) p
  exact hresult

private lemma frontier_le_eq_of_continuous {X : Type*} [TopologicalSpace X]
    {f : X → ℝ} {c : ℝ} (hf : Continuous f) {x : X}
    (hx : x ∈ frontier {y | f y ≤ c}) : f x = c := by
  have hx' : x ∈ closure {y | f y ≤ c} ∩ closure {y | f y ≤ c}ᶜ := by
    rw [← frontier_eq_closure_inter_closure]
    exact hx
  rcases hx' with ⟨hleft, hright⟩
  have hclosedLeft : IsClosed {y | f y ≤ c} := isClosed_le hf continuous_const
  have hle : f x ≤ c := by
    have hx' : x ∈ {y | f y ≤ c} := by
      simpa [hclosedLeft.closure_eq] using hleft
    exact hx'
  have hclosedRight : IsClosed {y | c ≤ f y} := isClosed_le continuous_const hf
  have hsub : {y | f y ≤ c}ᶜ ⊆ {y | c ≤ f y} := by
    intro y hy
    change ¬ f y ≤ c at hy
    exact le_of_lt (lt_of_not_ge hy)
  have hge : c ≤ f x := (closure_minimal hsub hclosedRight) hright
  exact le_antisymm hle hge

private lemma continuousOn_additiveBActionPath {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) :
    ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBActionPath M x.1.1 x.1.2.2 x.2)
      (passagePathRoom θ s ε ×ˢ Icc 0 1) := by
  classical
  let D := passagePathRoom θ s ε ×ˢ Icc (0 : ℝ) 1
  let A₁ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    x.1.1 + (smoothStep (3 * x.2) : ℂ) *
      ((M : ℂ) * Complex.log x.1.2.2)
  let A₂ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    (x.1.1 + (M : ℂ) * Complex.log x.1.2.2) +
      (smoothStep (3 * x.2 - 1) : ℂ) *
        (x.1.2.2 - x.1.1 - 2 * ((M : ℂ) * Complex.log x.1.2.2))
  let A₃ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    (x.1.2.2 - (M : ℂ) * Complex.log x.1.2.2) +
      (smoothStep (3 * x.2 - 2) : ℂ) * ((M : ℂ) * Complex.log x.1.2.2)
  let A₂₃ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    if x.2 ≤ 2 / 3 then A₂ x else A₃ x
  have hlog : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => Complex.log x.1.2.2) D := by
    intro x hx
    have hpos := passagePath_outerClock_pos hθ hM hs hx.1
    have hslit : x.1.2.2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
    have hcoord : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.2) x := by fun_prop
    exact hcoord.clog hslit |>.continuousWithinAt
  have hstep₁ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (smoothStep (3 * x.2) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStep (3 * x.2)) := by
      unfold smoothStep
      fun_prop
    exact Continuous.comp Complex.continuous_ofReal hr
  have hstep₂ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (smoothStep (3 * x.2 - 1) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStep (3 * x.2 - 1)) := by
      unfold smoothStep
      fun_prop
    exact Continuous.comp Complex.continuous_ofReal hr
  have hstep₃ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (smoothStep (3 * x.2 - 2) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStep (3 * x.2 - 2)) := by
      unfold smoothStep
      fun_prop
    exact Continuous.comp Complex.continuous_ofReal hr
  have hq : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.1) D := by fun_prop
  have hQ : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.2) D := by fun_prop
  have hML : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (M : ℂ) * Complex.log x.1.2.2) D := continuousOn_const.mul hlog
  have hA₁ : ContinuousOn A₁ D := by
    dsimp [A₁]
    exact hq.add (hstep₁.continuousOn.mul hML)
  have hmidBase : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      x.1.2.2 - x.1.1 - 2 * ((M : ℂ) * Complex.log x.1.2.2)) D := by
    exact (hQ.sub hq).sub (continuousOn_const.mul hML)
  have hA₂ : ContinuousOn A₂ D := by
    dsimp [A₂]
    exact (hq.add hML).add (hstep₂.continuousOn.mul hmidBase)
  have hA₃ : ContinuousOn A₃ D := by
    dsimp [A₃]
    exact (hQ.sub hML).add (hstep₃.continuousOn.mul hML)
  have hjoin₂₃ : ∀ x ∈ D ∩ frontier {x : (ℂ × ℂ × ℂ) × ℝ | x.2 ≤ 2 / 3},
      A₂ x = A₃ x := by
    intro x hx
    have ht := frontier_le_eq_of_continuous continuous_snd hx.2
    dsimp [A₂, A₃]
    rw [ht]
    norm_num [smoothStep]
    ring
  have hA₂₃ : ContinuousOn A₂₃ D := by
    dsimp [A₂₃]
    exact ContinuousOn.if hjoin₂₃ (hA₂.mono inter_subset_left)
      (hA₃.mono inter_subset_left)
  have hjoin₁₂ : ∀ x ∈ D ∩ frontier {x : (ℂ × ℂ × ℂ) × ℝ | x.2 ≤ (3 : ℝ)⁻¹},
      A₁ x = A₂₃ x := by
    intro x hx
    have ht := frontier_le_eq_of_continuous continuous_snd hx.2
    dsimp [A₁, A₂₃, A₂]
    rw [ht]
    norm_num [smoothStep] <;> ring_nf
  have hfinal : ContinuousOn (fun x => if x.2 ≤ (3 : ℝ)⁻¹ then A₁ x else A₂₃ x) D :=
    ContinuousOn.if hjoin₁₂ (hA₁.mono inter_subset_left) (hA₂₃.mono inter_subset_left)
  simpa [D, A₁, A₂, A₃, A₂₃, additiveBActionPath] using hfinal

private lemma continuousOn_additiveBActionPathDeriv {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) :
    ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBActionPathDeriv M x.1.1 x.1.2.2 x.2)
      (passagePathRoom θ s ε ×ˢ Icc 0 1) := by
  classical
  let D := passagePathRoom θ s ε ×ˢ Icc (0 : ℝ) 1
  let E₁ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    (3 * smoothStepDeriv (3 * x.2) : ℂ) *
      ((M : ℂ) * Complex.log x.1.2.2)
  let E₂ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    (3 * smoothStepDeriv (3 * x.2 - 1) : ℂ) *
      (x.1.2.2 - x.1.1 - 2 * ((M : ℂ) * Complex.log x.1.2.2))
  let E₃ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    (3 * smoothStepDeriv (3 * x.2 - 2) : ℂ) *
      ((M : ℂ) * Complex.log x.1.2.2)
  let E₂₃ : ((ℂ × ℂ × ℂ) × ℝ) → ℂ := fun x =>
    if x.2 ≤ 2 / 3 then E₂ x else E₃ x
  have hlog : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => Complex.log x.1.2.2) D := by
    intro x hx
    have hpos := passagePath_outerClock_pos hθ hM hs hx.1
    have hslit : x.1.2.2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
    have hcoord : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.2) x := by fun_prop
    exact hcoord.clog hslit |>.continuousWithinAt
  have hstep₁ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (3 * smoothStepDeriv (3 * x.2) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStepDeriv (3 * x.2)) := by
      unfold smoothStepDeriv
      fun_prop
    have hc : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        (smoothStepDeriv (3 * x.2) : ℂ)) := Complex.continuous_ofReal.comp hr
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_const.mul (hc.continuousAt)
  have hstep₂ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (3 * smoothStepDeriv (3 * x.2 - 1) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStepDeriv (3 * x.2 - 1)) := by
      unfold smoothStepDeriv
      fun_prop
    have hc : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        (smoothStepDeriv (3 * x.2 - 1) : ℂ)) := Complex.continuous_ofReal.comp hr
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_const.mul (hc.continuousAt)
  have hstep₃ : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (3 * smoothStepDeriv (3 * x.2 - 2) : ℂ)) := by
    have hr : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ => smoothStepDeriv (3 * x.2 - 2)) := by
      unfold smoothStepDeriv
      fun_prop
    have hc : Continuous (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        (smoothStepDeriv (3 * x.2 - 2) : ℂ)) := Complex.continuous_ofReal.comp hr
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_const.mul (hc.continuousAt)
  have hML : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      (M : ℂ) * Complex.log x.1.2.2) D := continuousOn_const.mul hlog
  have hQ : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.2) D := by fun_prop
  have hq : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.1) D := by fun_prop
  have hmidBase : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ =>
      x.1.2.2 - x.1.1 - 2 * ((M : ℂ) * Complex.log x.1.2.2)) D :=
    (hQ.sub hq).sub (continuousOn_const.mul hML)
  have hE₁ : ContinuousOn E₁ D := by
    dsimp [E₁]
    exact hstep₁.continuousOn.mul hML
  have hE₂ : ContinuousOn E₂ D := by
    dsimp [E₂]
    exact hstep₂.continuousOn.mul hmidBase
  have hE₃ : ContinuousOn E₃ D := by
    dsimp [E₃]
    exact hstep₃.continuousOn.mul hML
  have hjoin₂₃ : ∀ x ∈ D ∩ frontier {x : (ℂ × ℂ × ℂ) × ℝ | x.2 ≤ 2 / 3},
      E₂ x = E₃ x := by
    intro x hx
    have ht := frontier_le_eq_of_continuous continuous_snd hx.2
    dsimp [E₂, E₃]
    rw [ht]
    norm_num [smoothStepDeriv]
  have hE₂₃ : ContinuousOn E₂₃ D := by
    dsimp [E₂₃]
    exact ContinuousOn.if hjoin₂₃ (hE₂.mono inter_subset_left)
      (hE₃.mono inter_subset_left)
  have hjoin₁₂ : ∀ x ∈ D ∩ frontier {x : (ℂ × ℂ × ℂ) × ℝ | x.2 ≤ (3 : ℝ)⁻¹},
      E₁ x = E₂₃ x := by
    intro x hx
    have ht := frontier_le_eq_of_continuous continuous_snd hx.2
    dsimp [E₁, E₂₃, E₂]
    rw [ht]
    norm_num [smoothStepDeriv]
  have hfinal : ContinuousOn (fun x => if x.2 ≤ (3 : ℝ)⁻¹ then E₁ x else E₂₃ x) D :=
    ContinuousOn.if hjoin₁₂ (hE₁.mono inter_subset_left) (hE₂₃.mono inter_subset_left)
  simpa [D, E₁, E₂, E₃, E₂₃, additiveBActionPathDeriv] using hfinal

private lemma continuousOn_additiveBPassagePath {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) :
    ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2)
      (passagePathRoom θ s ε ×ˢ Icc 0 1) := by
  let D := passagePathRoom θ s ε ×ˢ Icc (0 : ℝ) 1
  have haction := continuousOn_additiveBActionPath hθ hM hs hε0 hε
  have hq : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.1) D := by fun_prop
  have hδ : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.1) D := by fun_prop
  have hA : ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBActionPath M x.1.1 x.1.2.2 x.2) D := by
    simpa [D] using haction
  have hinput : ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        (x.1.1, x.1.2.1, additiveBActionPath M x.1.1 x.1.2.2 x.2)) D := by
    exact hq.prodMk (hδ.prodMk hA)
  have hmaps : ∀ x ∈ D,
      (x.1.1, x.1.2.1, additiveBActionPath M x.1.1 x.1.2.2 x.2) ∈ inverseActionRoom := by
    intro x hx
    exact additiveBPassagePath_actionRoom hθ hM hs hε0 hε hx.1 hx.2
  have hinv : ContinuousOn inverseAction inverseActionRoom := by
    intro z hz
    exact (inverseAction_spec.1 z hz).continuousAt.continuousWithinAt
  have hresult := hinv.comp' hinput hmaps
  simpa [D, additiveBPassagePath] using hresult

private lemma continuousOn_additiveBPassagePathDeriv {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) :
    ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBPassagePathDeriv M x.1.1 x.1.2.1 x.1.2.2 x.2)
      (passagePathRoom θ s ε ×ˢ Icc 0 1) := by
  let D := passagePathRoom θ s ε ×ˢ Icc (0 : ℝ) 1
  have hnum := continuousOn_additiveBActionPathDeriv hθ hM hs hε0 hε
  have hpath := continuousOn_additiveBPassagePath hθ hM hs hε0 hε
  have hpathNe : ∀ x ∈ D,
      additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2 ≠ 0 := by
    intro x hx
    exact (additiveBPassagePath_denominator_bound hθ hM hs hε0 hε hx.1 hx.2).1
  have hδq : ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.1 * x.1.1) D := by
    fun_prop
  have hquot : ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ => x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2) D :=
    hδq.div hpath hpathNe
  have hden : ContinuousOn
      (fun x : (ℂ × ℂ × ℂ) × ℝ => 1 + x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2) D :=
    continuousOn_const.add hquot
  have hdenNe : ∀ x ∈ D,
      1 + x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2 ≠ 0 := by
    intro x hx hz
    have hratio : x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2 = -1 := by
      linear_combination hz
    have hnorm : ‖x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2‖ = 1 := by
      rw [hratio]
      norm_num
    have hbound := (additiveBPassagePath_denominator_bound hθ hM hs hε0 hε hx.1 hx.2).2
    linarith
  have hresult := hnum.div hden hdenNe
  change ContinuousOn
    ((fun x : (ℂ × ℂ × ℂ) × ℝ =>
        additiveBActionPathDeriv M x.1.1 x.1.2.2 x.2) /
      (fun x => 1 + x.1.2.1 * x.1.1 /
        additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2)) D
  exact hresult

private lemma additiveBActionPath_eq_first {M : ℝ} {q Q : ℂ} {τ : ℝ}
    (hτ : τ ≤ 1 / 3) :
    additiveBActionPath M q Q τ =
      q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q) := by
  simp only [additiveBActionPath]
  simp only [if_pos hτ]

private lemma additiveBActionPath_eq_middle {M : ℝ} {q Q : ℂ} {τ : ℝ}
    (hτlow : 1 / 3 ≤ τ) (hτhigh : τ ≤ 2 / 3) :
    additiveBActionPath M q Q τ =
      (q + (M : ℂ) * Complex.log Q) +
        (smoothStep (3 * τ - 1) : ℂ) *
          (Q - q - 2 * ((M : ℂ) * Complex.log Q)) := by
  by_cases hEq : τ = 1 / 3
  · subst τ
    norm_num [additiveBActionPath, smoothStep, one_div] <;> ring_nf
  · have hfirst : ¬ τ ≤ 1 / 3 := by
      intro h
      exact hEq (le_antisymm h hτlow)
    simp only [additiveBActionPath, if_neg hfirst, if_pos hτhigh]

private lemma additiveBActionPath_eq_last {M : ℝ} {q Q : ℂ} {τ : ℝ}
    (hτ : 2 / 3 ≤ τ) :
    additiveBActionPath M q Q τ =
      (Q - (M : ℂ) * Complex.log Q) +
        (smoothStep (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q) := by
  by_cases hEq : τ = 2 / 3
  · subst τ
    norm_num [additiveBActionPath, smoothStep, one_div] <;> ring_nf
  · have hmid : ¬ τ ≤ 2 / 3 := by
      intro h
      exact hEq (le_antisymm h hτ)
    have hfirst : ¬ τ ≤ 1 / 3 := by
      intro h
      linarith
    simp only [additiveBActionPath, if_neg hfirst, if_neg hmid]

private lemma additiveBPassagePath_hasDerivWithinAt {θ s ε M : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) {p : ℂ × ℂ × ℂ}
    (hp : p ∈ passagePathRoom θ s ε) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt
      (fun σ => additiveBPassagePath M p.1 p.2.1 p.2.2 σ)
      (additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ) (Icc 0 1) τ := by
  classical
  let q := p.1
  let δ := p.2.1
  let Q := p.2.2
  let L : ℂ := (M : ℂ) * Complex.log Q
  let B₀ : ℂ := q
  let B₁ : ℂ := q + L
  let C₀ : ℂ := q + L
  let C₁ : ℂ := Q - L
  let D₀ : ℂ := Q - L
  let D₁ : ℂ := Q
  let F₁ : ℝ → ℂ := fun σ => inverseAction
    (q, δ, B₀ + (smoothStep (3 * σ - 0) : ℂ) * (B₁ - B₀))
  let F₂ : ℝ → ℂ := fun σ => inverseAction
    (q, δ, C₀ + (smoothStep (3 * σ - 1) : ℂ) * (C₁ - C₀))
  let F₃ : ℝ → ℂ := fun σ => inverseAction
    (q, δ, D₀ + (smoothStep (3 * σ - 2) : ℂ) * (D₁ - D₀))
  let d₁ : ℂ := ((3 * smoothStepDeriv (3 * τ - 0) : ℂ) * (B₁ - B₀)) /
    (1 + δ * q / F₁ τ)
  let d₂ : ℂ := ((3 * smoothStepDeriv (3 * τ - 1) : ℂ) * (C₁ - C₀)) /
    (1 + δ * q / F₂ τ)
  let d₃ : ℂ := ((3 * smoothStepDeriv (3 * τ - 2) : ℂ) * (D₁ - D₀)) /
    (1 + δ * q / F₃ τ)
  have hBdiff : B₁ - B₀ = L := by dsimp [B₁, B₀]; ring
  have hCdiff : C₁ - C₀ = Q - q - 2 * L := by dsimp [C₁, C₀]; dsimp [L]; ring
  have hDdiff : D₁ - D₀ = L := by dsimp [D₁, D₀]; ring
  have hactRoom := additiveBPassagePath_actionRoom hθ hM hs hε0 hε hp hτ
  have hact₁ (σ : ℝ) (hσ : σ ≤ 1 / 3) :
      additiveBActionPath M q Q σ =
        B₀ + (smoothStep (3 * σ - 0) : ℂ) * (B₁ - B₀) := by
    rw [additiveBActionPath_eq_first hσ]
    dsimp [B₀, B₁, L]
    simp only [sub_zero]
    ring
  have hact₂ (σ : ℝ) (hσ₁ : 1 / 3 ≤ σ) (hσ₂ : σ ≤ 2 / 3) :
      additiveBActionPath M q Q σ =
        C₀ + (smoothStep (3 * σ - 1) : ℂ) * (C₁ - C₀) := by
    rw [additiveBActionPath_eq_middle hσ₁ hσ₂]
    dsimp [C₀, C₁, L]
    ring
  have hact₃ (σ : ℝ) (hσ : 2 / 3 ≤ σ) :
      additiveBActionPath M q Q σ =
        D₀ + (smoothStep (3 * σ - 2) : ℂ) * (D₁ - D₀) := by
    rw [additiveBActionPath_eq_last hσ]
    dsimp [D₀, D₁, L]
    ring
  have hroom₁ (hσ : τ ≤ 1 / 3) :
      (q, δ, B₀ + (smoothStep (3 * τ - 0) : ℂ) * (B₁ - B₀)) ∈ inverseActionRoom := by
    rw [← hact₁ τ hσ]
    exact hactRoom
  have hroom₂ (hσ₁ : 1 / 3 ≤ τ) (hσ₂ : τ ≤ 2 / 3) :
      (q, δ, C₀ + (smoothStep (3 * τ - 1) : ℂ) * (C₁ - C₀)) ∈ inverseActionRoom := by
    rw [← hact₂ τ hσ₁ hσ₂]
    exact hactRoom
  have hroom₃ (hσ : 2 / 3 ≤ τ) :
      (q, δ, D₀ + (smoothStep (3 * τ - 2) : ℂ) * (D₁ - D₀)) ∈ inverseActionRoom := by
    rw [← hact₃ τ hσ]
    exact hactRoom
  have hpiece₁ (hσ : τ ≤ 1 / 3) : HasDerivAt F₁ d₁ τ := by
    simpa [F₁, d₁] using
      (inverseAction_smoothStep_hasDerivAt (q := q) (δ := δ) (A₀ := B₀) (A₁ := B₁)
        (k := 0) (τ := τ) (hroom₁ hσ))
  have hpiece₂ (hσ₁ : 1 / 3 ≤ τ) (hσ₂ : τ ≤ 2 / 3) : HasDerivAt F₂ d₂ τ := by
    simpa [F₂, d₂] using
      (inverseAction_smoothStep_hasDerivAt (q := q) (δ := δ) (A₀ := C₀) (A₁ := C₁)
        (k := 1) (τ := τ) (hroom₂ hσ₁ hσ₂))
  have hpiece₃ (hσ : 2 / 3 ≤ τ) : HasDerivAt F₃ d₃ τ := by
    simpa [F₃, d₃] using
      (inverseAction_smoothStep_hasDerivAt (q := q) (δ := δ) (A₀ := D₀) (A₁ := D₁)
        (k := 2) (τ := τ) (hroom₃ hσ))
  have hpathEq₁ (hσ : τ ≤ 1 / 3) :
      F₁ τ = additiveBPassagePath M q δ Q τ := by
    change inverseAction (q, δ, B₀ + (smoothStep (3 * τ - 0) : ℂ) * (B₁ - B₀)) =
      inverseAction (q, δ, additiveBActionPath M q Q τ)
    rw [← hact₁ τ hσ]
  have hpathEq₂ (hσ₁ : 1 / 3 ≤ τ) (hσ₂ : τ ≤ 2 / 3) :
      F₂ τ = additiveBPassagePath M q δ Q τ := by
    change inverseAction (q, δ, C₀ + (smoothStep (3 * τ - 1) : ℂ) * (C₁ - C₀)) =
      inverseAction (q, δ, additiveBActionPath M q Q τ)
    rw [← hact₂ τ hσ₁ hσ₂]
  have hpathEq₃ (hσ : 2 / 3 ≤ τ) :
      F₃ τ = additiveBPassagePath M q δ Q τ := by
    change inverseAction (q, δ, D₀ + (smoothStep (3 * τ - 2) : ℂ) * (D₁ - D₀)) =
      inverseAction (q, δ, additiveBActionPath M q Q τ)
    rw [← hact₃ τ hσ]
  have hd₁ (hσ : τ ≤ 1 / 3) :
      d₁ = additiveBPassagePathDeriv M q δ Q τ := by
    dsimp [d₁]
    rw [hBdiff, hpathEq₁ hσ]
    have hσ' : τ ≤ (3 : ℝ)⁻¹ := by simpa [one_div] using hσ
    simp [additiveBPassagePathDeriv, additiveBActionPathDeriv, hσ', L]
  have hd₂ (hσ₁ : 1 / 3 ≤ τ) (hσ₂ : τ ≤ 2 / 3) :
      d₂ = additiveBPassagePathDeriv M q δ Q τ := by
    dsimp [d₂]
    rw [hCdiff, hpathEq₂ hσ₁ hσ₂]
    by_cases heq : τ = 1 / 3
    · subst τ
      norm_num [additiveBPassagePathDeriv, additiveBActionPathDeriv, smoothStepDeriv, L]
    · have hfirst : ¬ τ ≤ 1 / 3 := by
        intro h
        exact heq (le_antisymm h hσ₁)
      have hfirst' : ¬ τ ≤ (3 : ℝ)⁻¹ := by
        intro h
        have h' : τ ≤ 1 / 3 := by simpa [one_div] using h
        exact hfirst h'
      simp [additiveBPassagePathDeriv, additiveBActionPathDeriv, hfirst', hσ₂, L]
  have hd₃ (hσ : 2 / 3 ≤ τ) :
      d₃ = additiveBPassagePathDeriv M q δ Q τ := by
    dsimp [d₃]
    rw [hDdiff, hpathEq₃ hσ]
    by_cases heq : τ = 2 / 3
    · subst τ
      norm_num [additiveBPassagePathDeriv, additiveBActionPathDeriv, smoothStepDeriv, L]
    · have hmid : ¬ τ ≤ 2 / 3 := by
        intro h
        exact heq (le_antisymm h hσ)
      have hfirst : ¬ τ ≤ (3 : ℝ)⁻¹ := by
        intro h
        have h' : τ ≤ 1 / 3 := by simpa [one_div] using h
        linarith
      simp [additiveBPassagePathDeriv, additiveBActionPathDeriv, hfirst, hmid, L]
  by_cases hcorner₁ : τ = 1 / 3
  · subst τ
    have hd₁zero : d₁ = 0 := by norm_num [d₁, smoothStepDeriv]
    have hd₂zero : d₂ = 0 := by norm_num [d₂, smoothStepDeriv]
    have hpiece₁zero : HasDerivAt F₁ 0 (1 / 3 : ℝ) := by
      rw [← hd₁zero]
      exact hpiece₁ (by norm_num)
    have hpiece₂zero : HasDerivAt F₂ 0 (1 / 3 : ℝ) := by
      rw [← hd₂zero]
      exact hpiece₂ (by norm_num) (by norm_num)
    have htargetzero : additiveBPassagePathDeriv M q δ Q (1 / 3 : ℝ) = 0 := by
      norm_num [additiveBPassagePathDeriv, additiveBActionPathDeriv, smoothStepDeriv]
    have hleftEq : ∀ σ ∈ Icc (0 : ℝ) (1 / 3),
        additiveBPassagePath M q δ Q σ = F₁ σ := by
      intro σ hσ
      change inverseAction (q, δ, additiveBActionPath M q Q σ) =
        inverseAction (q, δ, B₀ + (smoothStep (3 * σ - 0) : ℂ) * (B₁ - B₀))
      rw [hact₁ σ hσ.2]
    have hrightEq : ∀ σ ∈ Icc (1 / 3 : ℝ) (2 / 3),
        additiveBPassagePath M q δ Q σ = F₂ σ := by
      intro σ hσ
      change inverseAction (q, δ, additiveBActionPath M q Q σ) =
        inverseAction (q, δ, C₀ + (smoothStep (3 * σ - 1) : ℂ) * (C₁ - C₀))
      rw [hact₂ σ hσ.1 hσ.2]
    have hτleft : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) (1 / 3) := by norm_num
    have hτright : (1 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by norm_num
    have hleft : HasDerivWithinAt
        (fun σ => additiveBPassagePath M q δ Q σ) 0 (Icc 0 (1 / 3)) (1 / 3) :=
      (hpiece₁zero.hasDerivWithinAt).congr hleftEq (hleftEq (1 / 3) hτleft)
    have hright : HasDerivWithinAt
        (fun σ => additiveBPassagePath M q δ Q σ) 0 (Icc (1 / 3) (2 / 3)) (1 / 3) :=
      (hpiece₂zero.hasDerivWithinAt).congr hrightEq (hrightEq (1 / 3) hτright)
    have hjoined := hleft.union hright
    have hset : Icc (0 : ℝ) (1 / 3) ∪ Icc (1 / 3) (2 / 3) = Icc 0 (2 / 3) := by
      ext x
      simp only [mem_union, mem_Icc]
      constructor
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩)
        · exact ⟨h0, le_trans h1 (by norm_num)⟩
        · exact ⟨le_trans (by norm_num) h1, h2⟩
      · rintro ⟨h0, h2⟩
        by_cases hx : x ≤ 1 / 3
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨by linarith, h2⟩
    rw [hset] at hjoined
    have hnhds : Icc (0 : ℝ) (2 / 3) ∈ 𝓝 (1 / 3 : ℝ) := by
      apply Icc_mem_nhds <;> norm_num
    have hAt := hjoined.hasDerivAt hnhds
    rw [htargetzero]
    exact hAt.hasDerivWithinAt
  · by_cases hcorner₂ : τ = 2 / 3
    · subst τ
      have hd₂zero : d₂ = 0 := by norm_num [d₂, smoothStepDeriv]
      have hd₃zero : d₃ = 0 := by norm_num [d₃, smoothStepDeriv]
      have hpiece₂zero : HasDerivAt F₂ 0 (2 / 3 : ℝ) := by
        rw [← hd₂zero]
        exact hpiece₂ (by norm_num) (by norm_num)
      have hpiece₃zero : HasDerivAt F₃ 0 (2 / 3 : ℝ) := by
        rw [← hd₃zero]
        exact hpiece₃ (by norm_num)
      have htargetzero : additiveBPassagePathDeriv M q δ Q (2 / 3 : ℝ) = 0 := by
        norm_num [additiveBPassagePathDeriv, additiveBActionPathDeriv, smoothStepDeriv]
      have hleftEq : ∀ σ ∈ Icc (1 / 3 : ℝ) (2 / 3),
          additiveBPassagePath M q δ Q σ = F₂ σ := by
        intro σ hσ
        change inverseAction (q, δ, additiveBActionPath M q Q σ) =
          inverseAction (q, δ, C₀ + (smoothStep (3 * σ - 1) : ℂ) * (C₁ - C₀))
        rw [hact₂ σ hσ.1 hσ.2]
      have hrightEq : ∀ σ ∈ Icc (2 / 3 : ℝ) 1,
          additiveBPassagePath M q δ Q σ = F₃ σ := by
        intro σ hσ
        change inverseAction (q, δ, additiveBActionPath M q Q σ) =
          inverseAction (q, δ, D₀ + (smoothStep (3 * σ - 2) : ℂ) * (D₁ - D₀))
        rw [hact₃ σ hσ.1]
      have hτleft : (2 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) (2 / 3) := by norm_num
      have hτright : (2 / 3 : ℝ) ∈ Icc (2 / 3 : ℝ) 1 := by norm_num
      have hleft : HasDerivWithinAt
          (fun σ => additiveBPassagePath M q δ Q σ) 0 (Icc (1 / 3) (2 / 3)) (2 / 3) :=
        (hpiece₂zero.hasDerivWithinAt).congr hleftEq (hleftEq (2 / 3) hτleft)
      have hright : HasDerivWithinAt
          (fun σ => additiveBPassagePath M q δ Q σ) 0 (Icc (2 / 3) 1) (2 / 3) :=
        (hpiece₃zero.hasDerivWithinAt).congr hrightEq (hrightEq (2 / 3) hτright)
      have hjoined := hleft.union hright
      have hset : Icc (1 / 3 : ℝ) (2 / 3) ∪ Icc (2 / 3) 1 = Icc (1 / 3) 1 := by
        ext x
        simp only [mem_union, mem_Icc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h2, h3⟩)
          · exact ⟨h1, le_trans h2 (by norm_num)⟩
          · exact ⟨le_trans (by norm_num) h2, h3⟩
        · rintro ⟨h1, h3⟩
          by_cases hx : x ≤ 2 / 3
          · exact Or.inl ⟨h1, hx⟩
          · exact Or.inr ⟨by linarith, h3⟩
      rw [hset] at hjoined
      have hnhds : Icc (1 / 3 : ℝ) 1 ∈ 𝓝 (2 / 3 : ℝ) := by
        apply Icc_mem_nhds <;> norm_num
      have hAt := hjoined.hasDerivAt hnhds
      rw [htargetzero]
      exact hAt.hasDerivWithinAt
    · have hτlow : 0 ≤ τ := hτ.1
      have hτhigh : τ ≤ 1 := hτ.2
      by_cases hfirst : τ < 1 / 3
      · have hfirstLe : τ ≤ 1 / 3 := hfirst.le
        have heqNear :
            (fun σ => additiveBPassagePath M q δ Q σ) =ᶠ[𝓝 τ] F₁ := by
          filter_upwards [Iio_mem_nhds hfirst] with σ hσ
          have hσ' : σ ≤ 1 / 3 := le_of_lt hσ
          change inverseAction (q, δ, additiveBActionPath M q Q σ) =
            inverseAction (q, δ, B₀ + (smoothStep (3 * σ - 0) : ℂ) * (B₁ - B₀))
          rw [hact₁ σ hσ']
        have hAt := (hpiece₁ hfirstLe).congr_of_eventuallyEq heqNear
        rw [hd₁ hfirstLe] at hAt
        exact hAt.hasDerivWithinAt
      · have hfirstLower : 1 / 3 ≤ τ := le_of_not_gt hfirst
        by_cases hmiddle : τ < 2 / 3
        · have hmiddleLe : τ ≤ 2 / 3 := hmiddle.le
          have hmiddleStrict : 1 / 3 < τ :=
            lt_of_le_of_ne hfirstLower (Ne.symm hcorner₁)
          have heqNear :
              (fun σ => additiveBPassagePath M q δ Q σ) =ᶠ[𝓝 τ] F₂ := by
            filter_upwards [Ioi_mem_nhds hmiddleStrict,
              Iio_mem_nhds hmiddle] with σ hσ₁ hσ₂
            have hσ₁' : 1 / 3 ≤ σ := le_of_lt hσ₁
            have hσ₂' : σ ≤ 2 / 3 := le_of_lt hσ₂
            change inverseAction (q, δ, additiveBActionPath M q Q σ) =
              inverseAction (q, δ, C₀ + (smoothStep (3 * σ - 1) : ℂ) * (C₁ - C₀))
            rw [hact₂ σ hσ₁' hσ₂']
          have hAt := (hpiece₂ hfirstLower hmiddleLe).congr_of_eventuallyEq heqNear
          rw [hd₂ hfirstLower hmiddleLe] at hAt
          exact hAt.hasDerivWithinAt
        · have hlastLower : 2 / 3 ≤ τ := le_of_not_gt hmiddle
          have hlastStrict : 2 / 3 < τ := lt_of_le_of_ne hlastLower (Ne.symm hcorner₂)
          have heqNear :
              (fun σ => additiveBPassagePath M q δ Q σ) =ᶠ[𝓝 τ] F₃ := by
            filter_upwards [Ioi_mem_nhds hlastStrict] with σ hσ
            have hσ' : 2 / 3 ≤ σ := le_of_lt hσ
            change inverseAction (q, δ, additiveBActionPath M q Q σ) =
              inverseAction (q, δ, D₀ + (smoothStep (3 * σ - 2) : ℂ) * (D₁ - D₀))
            rw [hact₃ σ hσ']
          have hAt := (hpiece₃ hlastLower).congr_of_eventuallyEq heqNear
          rw [hd₃ hlastLower] at hAt
          exact hAt.hasDerivWithinAt

/- Proof sketch. Membership `(q, δ, A τ) ∈ inverseActionRoom` for all `τ ∈ [0,1]` is
`additiveBActionPath_room` (first conjunct). (a) For fixed `τ`, `A τ` is a polynomial in
`q`, `Q`, `log Q` (the branch is fixed by `τ`), and `log` is analytic on the right half-plane
(`Q.re > 0` from the wide clock room: `θ < q.re < Q.re`; `analyticAt_clog` / `slitPlane`);
`inverseAction` is analytic on the open set `inverseActionRoom` (`inverseAction_spec.1`).
The derivative is the quotient of analytic functions with nonvanishing denominator
`1 + δ q / w` (`‖δ q / w‖ ≤ 2‖δ‖·(64/63) < 1/2` from `‖w‖ ≥ ‖A‖ (1 - 16‖δ‖)` and
`‖A‖ ≥ ‖q‖/2`). `passagePathRoom` is open (strict inequalities of continuous functions;
`log ‖Q‖` is continuous at `Q ≠ 0`). (b) On each third, `τ ↦ A τ` is
`A₀ + smoothStep (3τ - k) · (A₁ - A₀)`; compose `hasDerivAt_inverseAction`
(Pending/InverseActionDeriv.lean, with `hnear` from `inverseAction_spec` and `16‖δ‖ ≤ 1/4`)
at the real parameter `smoothStep (3τ - k)` with `smoothStep` (`HasDerivAt.comp`,
derivative `3 · smoothStepDeriv (3τ - k)`); at `τ = 1/3, 2/3` both one-sided derivatives are
`0` (`smoothStepDeriv 0 = smoothStepDeriv 1 = 0`), so glue with `HasDerivWithinAt.union`
on `Icc 0 (1/3) ∪ Icc (1/3) 1` etc. (c) Continuity on `passagePathRoom × Icc 0 1`: each branch
is continuous and the branches agree at the corners (`smoothStep 0 = 0`, `smoothStep 1 = 1`);
use `ContinuousOn.if` or `continuousOn_piecewise`. (d) `inverseAction_spec`: `‖w - A‖ ≤ 16‖δ‖‖A‖`,
and `‖1 + δ q / w‖ ≥ 1/2` gives `‖w'‖ ≤ 2‖A'‖`. -/
/-- The endpoint path is holomorphic in the clocks and the correction for each parameter value,
continuously differentiable in the parameter with the stated derivative, jointly continuous
with its derivative, within `16 ‖δ‖ ‖A‖` of the action path and at most twice as fast.
Source: `06-additive.tex:134–145`. -/
theorem additiveBPassagePath_regular {θ s ε M : ℝ} (hθ : 3 ≤ θ) (hM : 1 ≤ M)
    (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε) (hε : ε ≤ 1 / 512) :
    IsOpen (passagePathRoom θ s ε) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => additiveBPassagePath M p.1 p.2.1 p.2.2 τ)
          (passagePathRoom θ s ε) ∧
        AnalyticOnNhd ℂ (fun p : ℂ × ℂ × ℂ => additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ)
          (passagePathRoom θ s ε)) ∧
      ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ => additiveBPassagePath M x.1.1 x.1.2.1 x.1.2.2 x.2)
        (passagePathRoom θ s ε ×ˢ Icc 0 1) ∧
      ContinuousOn (fun x : (ℂ × ℂ × ℂ) × ℝ =>
          additiveBPassagePathDeriv M x.1.1 x.1.2.1 x.1.2.2 x.2)
        (passagePathRoom θ s ε ×ˢ Icc 0 1) ∧
      ∀ p ∈ passagePathRoom θ s ε, ∀ τ ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun σ => additiveBPassagePath M p.1 p.2.1 p.2.2 σ)
          (additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ) (Icc 0 1) τ ∧
        ‖additiveBPassagePath M p.1 p.2.1 p.2.2 τ - additiveBActionPath M p.1 p.2.2 τ‖ ≤
          16 * ‖p.2.1‖ * ‖additiveBActionPath M p.1 p.2.2 τ‖ ∧
        ‖additiveBPassagePathDeriv M p.1 p.2.1 p.2.2 τ‖ ≤
          2 * ‖additiveBActionPathDeriv M p.1 p.2.2 τ‖ := by
  refine ⟨passagePathRoom_isOpen θ s ε, ?_⟩
  refine ⟨?_, ?_⟩
  · intro τ hτ
    constructor
    · intro p hp
      exact analyticAt_additiveBPassagePath hθ hM hs hε0 hε hp hτ
    · intro p hp
      exact analyticAt_additiveBPassagePathDeriv hθ hM hs hε0 hε hp hτ
  · refine ⟨continuousOn_additiveBPassagePath hθ hM hs hε0 hε, ?_⟩
    refine ⟨continuousOn_additiveBPassagePathDeriv hθ hM hs hε0 hε, ?_⟩
    intro p hp τ hτ
    have hroom := additiveBPassagePath_actionRoom hθ hM hs hε0 hε hp hτ
    have hclose := (inverseAction_spec.2 _ hroom).2.1
    have hsmall := additiveBPassagePath_denominator_bound hθ hM hs hε0 hε hp hτ
    refine ⟨additiveBPassagePath_hasDerivWithinAt hθ hM hs hε0 hε hp hτ, ?_, ?_⟩
    · simpa [additiveBPassagePath] using hclose
    · have htri : (1 : ℝ) ≤
          ‖(1 : ℂ) + p.2.1 * p.1 /
            additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ +
          ‖p.2.1 * p.1 /
            additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ := by
        calc
          (1 : ℝ) = ‖((1 : ℂ) +
              p.2.1 * p.1 / additiveBPassagePath M p.1 p.2.1 p.2.2 τ) -
                p.2.1 * p.1 / additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ := by
            simp
          _ ≤ _ := norm_sub_le _ _
      have hden : (1 / 2 : ℝ) ≤
          ‖(1 : ℂ) + p.2.1 * p.1 /
            additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ := by
        linarith [htri, hsmall.2]
      have hdenPos : 0 <
          ‖(1 : ℂ) + p.2.1 * p.1 /
            additiveBPassagePath M p.1 p.2.1 p.2.2 τ‖ := by
        linarith
      rw [additiveBPassagePathDeriv, norm_div]
      apply (div_le_iff₀ hdenPos).2
      have hmul := mul_le_mul_of_nonneg_left hden
        (norm_nonneg (additiveBActionPathDeriv M p.1 p.2.2 τ))
      nlinarith

end Hilbert16.AdditiveB
