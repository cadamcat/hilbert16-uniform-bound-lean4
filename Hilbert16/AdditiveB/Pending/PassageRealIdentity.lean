import Mathlib.Analysis.ODE.Gronwall
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.Pending.InverseAction
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditiveB.Pending.PassageActionRoom
import Hilbert16.AdditiveB.Pending.PassageFieldBounds
import Hilbert16.AdditiveB.Pending.PassagePathRegular
import Hilbert16.AdditiveB.Pending.PassageProfileBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The complex residual passage at real arguments is the real transfer -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (inverseAction inverseAction_spec additiveAClockRoom)
open scoped Topology

private lemma additiveB_inverseAction_real {q δ A W Q : ℝ} (hq : 0 < q)
    (hδ : |δ| < 1 / 64) (hA : q ≤ A) (hAQ : A ≤ Q) (hW : q < W)
    (hact : action q δ W = Q) :
    ∃ w : ℝ, q ≤ w ∧ w ≤ W ∧ action q δ w = A ∧
      inverseAction ((q : ℂ), (δ : ℂ), (A : ℂ)) = (w : ℂ) := by
  let f : ℝ → ℝ := fun x => action q δ x
  have hfcont : ContinuousOn f (Icc q W) := by
    have hdiv : ContinuousOn (fun x : ℝ => x / q) (Icc q W) :=
      continuousOn_id.div_const q
    have hlog : ContinuousOn (fun x : ℝ => Real.log (x / q)) (Icc q W) :=
      Real.continuousOn_log.comp hdiv fun x hx =>
        ne_of_gt (div_pos (lt_of_lt_of_le hq hx.1) hq)
    exact continuousOn_id.add ((continuousOn_const.mul continuousOn_const).mul hlog)
  have hleft : f q ≤ A := by
    simpa [f, action, hq.ne'] using hA
  have hright : A ≤ f W := by
    change A ≤ action q δ W
    rw [hact]
    exact hAQ
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hW.le hfcont ⟨hleft, hright⟩
  have hwpos : 0 < w := lt_of_lt_of_le hq hw.1
  have hratio_pos : 0 < w / q := div_pos hwpos hq
  have hratio_ge : 1 ≤ w / q := by
    calc
      1 = q / q := (div_self hq.ne').symm
      _ ≤ w / q := div_le_div_of_nonneg_right hw.1 hq.le
  have hlog_nonneg : 0 ≤ Real.log (w / q) := Real.log_nonneg hratio_ge
  have hlog_bound := Real.log_le_sub_one_of_pos hratio_pos
  have hqlog : 0 ≤ q * Real.log (w / q) := mul_nonneg hq.le hlog_nonneg
  have hqlog_bound : q * Real.log (w / q) ≤ w - q := by
    calc
      q * Real.log (w / q) ≤ q * (w / q - 1) :=
        mul_le_mul_of_nonneg_left hlog_bound hq.le
      _ = w - q := by field_simp
  have hdelta_eq : w - A = -(δ * (q * Real.log (w / q))) := by
    dsimp [f, action] at hfw
    nlinarith [hfw]
  have hdist : |w - A| = |δ| * (q * Real.log (w / q)) := by
    rw [hdelta_eq, abs_neg, abs_mul, abs_of_nonneg hqlog]
  have hdist_bound : |w - A| ≤ |δ| * w := by
    rw [hdist]
    calc
      |δ| * (q * Real.log (w / q)) ≤ |δ| * (w - q) :=
        mul_le_mul_of_nonneg_left hqlog_bound (abs_nonneg δ)
      _ ≤ |δ| * w := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg δ)
        linarith
  have hδle : |δ| ≤ 1 / 64 := le_of_lt hδ
  have hδw : |δ| * w ≤ (1 / 64 : ℝ) * w :=
    mul_le_mul_of_nonneg_right hδle hwpos.le
  have hwle : w ≤ A + (1 / 64 : ℝ) * w := by
    have := le_abs_self (w - A)
    linarith
  have hApos : 0 < A := lt_of_lt_of_le hq hA
  have hwupper : w ≤ A * (64 / 63 : ℝ) := by nlinarith
  have hnear : |w - A| ≤ A / 4 := by
    calc
      |w - A| ≤ |δ| * w := hdist_bound
      _ ≤ (1 / 64 : ℝ) * w := hδw
      _ ≤ (1 / 64 : ℝ) * (A * (64 / 63 : ℝ)) :=
        mul_le_mul_of_nonneg_left hwupper (by norm_num)
      _ ≤ A / 4 := by nlinarith [hApos]
  have hnormq : ‖(q : ℂ)‖ = q := by simp [Complex.norm_real, abs_of_pos hq]
  have hnormA : ‖(A : ℂ)‖ = A := by simp [Complex.norm_real, abs_of_pos hApos]
  have hroom : ((q : ℂ), (δ : ℂ), (A : ℂ)) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
    rw [Hilbert16.AdditiveA.inverseActionRoom]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Complex.norm_real] using hδ
    · rw [hnormq, hnormA]
      nlinarith [hq]
    · rw [hnormq, hnormA]
      have hprod : (((A : ℂ) * starRingEnd ℂ (q : ℂ)).re) = A * q := by simp
      rw [hprod]
      nlinarith [mul_pos hApos hq]
  have hcomplex :
      (w : ℂ) + (δ : ℂ) * (q : ℂ) * Complex.log ((w : ℂ) / (q : ℂ)) = (A : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_log hratio_pos.le]
    have hcast := congrArg (fun x : ℝ => (x : ℂ)) (by simpa [f, action] using hfw)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul] using hcast
  have hnear_complex : ‖(w : ℂ) - (A : ℂ)‖ ≤ ‖(A : ℂ)‖ / 4 := by
    simpa [Complex.norm_real, abs_of_pos hApos, ← Complex.ofReal_sub] using hnear
  have hunique := (inverseAction_spec.2 _ hroom).2.2 (w : ℂ) hnear_complex hcomplex
  exact ⟨w, hw.1, hw.2, hfw, hunique.symm⟩

private lemma additiveB_exp_log_ratio_real {w c : ℝ} (hw : 0 < w) (hc : 0 < c)
    (r : ℚ) :
    Complex.exp (((r : ℚ) : ℂ) * (Complex.log (w : ℂ) - Complex.log (c : ℂ))) =
      ((w / c) ^ (r : ℝ) : ℝ) := by
  rw [← Complex.ofReal_log hw.le, ← Complex.ofReal_log hc.le]
  rw [Real.rpow_def_of_pos (div_pos hw hc), Complex.ofReal_exp]
  congr 1
  rw [Real.log_div (ne_of_gt hw) (ne_of_gt hc)]
  push_cast
  ring

private lemma additiveB_complexAction_real {q δ w : ℝ} (hq : 0 < q) (hw : 0 < w) :
    Hilbert16.AdditiveA.complexAction (q : ℂ) (δ : ℂ) (w : ℂ) = (action q δ w : ℂ) := by
  rw [Hilbert16.AdditiveA.complexAction, action, ← Complex.ofReal_div,
    ← Complex.ofReal_log (div_nonneg hw.le hq.le)]
  push_cast
  ring

private lemma additiveB_exp_real (x : ℝ) :
    Complex.exp (x : ℂ) = (Real.exp x : ℂ) := (Complex.ofReal_exp x).symm

private lemma additiveBPassageSlowProfiles_real {S : AdditiveBSpec} {q Q w : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w) (χ : Space S.slow.count) :
    passageSlowProfiles S (q : ℂ) (Q : ℂ) (w : ℂ) (complexify χ) =
      complexify (slowProfiles S.slow q Q w χ) := by
  funext j
  change ((χ j : ℝ) : ℂ) *
      Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) -
          Complex.log (if S.slow.exponent j < 0 then (q : ℂ) else (Q : ℂ)))) =
    ((χ j * (if S.slow.exponent j < 0 then w / q else w / Q) ^
      (S.slow.exponent j : ℝ) : ℝ) : ℂ)
  by_cases hj : S.slow.exponent j < 0
  · simp only [if_pos hj]
    have hp := additiveB_exp_log_ratio_real hw hq (S.slow.exponent j)
    rw [hp, Complex.ofReal_mul]
  · simp only [if_neg hj]
    have hp := additiveB_exp_log_ratio_real hw hQ (S.slow.exponent j)
    rw [hp, Complex.ofReal_mul]

private lemma additiveBPassageLeftProfiles_real {S : AdditiveBSpec} {q δ w : ℝ}
    (hq : 0 < q) (hw : 0 < w) (e : Space S.left.count) :
    passageLeftProfiles S (q : ℂ) (δ : ℂ) (w : ℂ) (complexify e) =
      complexify (additiveLeftProfiles S.left S.leftPower q δ w e) := by
  funext j
  change ((e j : ℝ) : ℂ) *
      Complex.exp (((S.leftPower j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) - Complex.log (q : ℂ))) *
      Complex.exp (-((S.left.weight j : ℝ) : ℂ) *
        (Hilbert16.AdditiveA.complexAction (q : ℂ) (δ : ℂ) (w : ℂ) - (q : ℂ))) =
    ((e j * (w / q) ^ (S.leftPower j : ℝ) *
      Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q)) : ℝ) : ℂ)
  rw [additiveB_exp_log_ratio_real hw hq (S.leftPower j),
    additiveB_complexAction_real hq hw]
  have hdecay :
      Complex.exp (-((S.left.weight j : ℝ) : ℂ) *
        ((action q δ w : ℂ) - (q : ℂ))) =
      (Real.exp (-(S.left.weight j : ℝ) * (action q δ w - q)) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      additiveB_exp_real]
  rw [hdecay]
  push_cast
  ring

private lemma additiveBPassageRightProfiles_real {S : AdditiveBSpec} {q Q δ w : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w) (d : Space S.right.count) :
    passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (w : ℂ) (complexify d) =
      complexify (additiveRightProfiles S.right S.rightPower q Q δ w d) := by
  funext j
  change ((d j : ℝ) : ℂ) *
      Complex.exp (((S.rightPower j : ℚ) : ℂ) *
        (Complex.log (w : ℂ) - Complex.log (Q : ℂ))) *
      Complex.exp (-((S.right.weight j : ℝ) : ℂ) *
        ((Q : ℂ) - Hilbert16.AdditiveA.complexAction (q : ℂ) (δ : ℂ) (w : ℂ))) =
    ((d j * (w / Q) ^ (S.rightPower j : ℝ) *
      Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w)) : ℝ) : ℂ)
  rw [additiveB_exp_log_ratio_real hw hQ (S.rightPower j),
    additiveB_complexAction_real hq hw]
  have hdecay :
      Complex.exp (-((S.right.weight j : ℝ) : ℂ) *
        ((Q : ℂ) - (action q δ w : ℂ))) =
      (Real.exp (-(S.right.weight j : ℝ) * (Q - action q δ w)) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      additiveB_exp_real]
  rw [hdecay]
  push_cast
  ring

private lemma additiveB_complexify_append {m n : ℕ} (x : Space m) (y : Space n) :
    complexify (Fin.append x y) = Fin.append (complexify x) (complexify y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

private lemma additiveB_norm_complexify {n : ℕ} (x : Space n) :
    ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private lemma additiveB_complexify_sub {n : ℕ} (x y : Space n) :
    complexify (x - y) = complexify x - complexify y := by
  ext j
  simp [complexify]

private lemma additiveB_realValue_cast {n : ℕ} (F : BoundedAnalyticField n)
    (x : Space n) (hx : complexify x ∈ F.domain) :
    F.value (complexify x) = (F.realValue x : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [BoundedAnalyticField.realValue, Complex.ofReal_im]
    exact F.real_values x hx

private lemma additiveB_actionPath_real {M q Q : ℝ} {τ : ℝ}
    (hQ : 0 < Q) :
    additiveBActionPath M (q : ℂ) (Q : ℂ) τ =
      ((if τ ≤ 1 / 3 then q + smoothStep (3 * τ) * (M * Real.log Q)
        else if τ ≤ 2 / 3 then (q + M * Real.log Q) +
          smoothStep (3 * τ - 1) * (Q - q - 2 * M * Real.log Q)
        else (Q - M * Real.log Q) + smoothStep (3 * τ - 2) * (M * Real.log Q) : ℝ) : ℂ) := by
  have hlog : Complex.log (Q : ℂ) = (Real.log Q : ℂ) :=
    (Complex.ofReal_log hQ.le).symm
  unfold additiveBActionPath
  rw [hlog]
  split_ifs <;> push_cast <;> ring

private lemma additiveB_path_real_bounds {θ s ε M q Q δ p : ℝ}
    (hθ : 3 ≤ θ) (hM : 1 ≤ M) (hs : 2 * M + 1 ≤ s) (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 512) (hq : 0 < q) (hQ : 0 < Q)
    {upper : Bool} (hclock : ((q : ℂ), (Q : ℂ)) ∈ additiveWideClockRoom θ s ε upper)
    (hδ : |δ| < 1 / 1024) (hp : q < p) (hendpoint : action q δ p = Q)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ w : ℝ, q ≤ w ∧ w ≤ p ∧
      additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ = (w : ℂ) := by
  have hδc : ‖(δ : ℂ)‖ < 1 / 1024 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hδ
  have hroom := additiveBActionPath_room hθ hM hs hε0 hε hclock hδc hτ
  let A : ℝ := (additiveBActionPath M (q : ℂ) (Q : ℂ) τ).re
  have hAcast : additiveBActionPath M (q : ℂ) (Q : ℂ) τ = (A : ℂ) := by
    change additiveBActionPath M (q : ℂ) (Q : ℂ) τ =
      (((additiveBActionPath M (q : ℂ) (Q : ℂ) τ).re : ℝ) : ℂ)
    rw [additiveB_actionPath_real hQ]
    simp
  have hAlo : q ≤ A := by
    have h := hroom.2.2.2.1
    rw [hAcast, ← Complex.ofReal_sub, Complex.ofReal_re] at h
    linarith
  have hAhi : A ≤ Q := by
    have h := hroom.2.2.2.2.1
    rw [hAcast, ← Complex.ofReal_sub, Complex.ofReal_re] at h
    linarith
  obtain ⟨w, hwq, hwp, hroot, hinverse⟩ :=
    additiveB_inverseAction_real hq (by linarith) hAlo hAhi hp hendpoint
  refine ⟨w, hwq, hwp, ?_⟩
  unfold additiveBPassagePath
  rw [hAcast]
  exact hinverse

private lemma additiveB_passageEquation_real {S : AdditiveBSpec}
    {q Q δ w : ℝ} {χ : Space S.slow.count} {e : Space S.left.count}
    {d : Space S.right.count} {η : Space S.ordinaryDimension} {v : ℝ}
    (hq : 0 < q) (hQ : 0 < Q) (hw : 0 < w)
    (hX : ‖passageSlowProfiles S (q : ℂ) (Q : ℂ) (w : ℂ) (complexify χ)‖ ≤
      S.profileRadius / 2)
    (hE : ‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (w : ℂ) (complexify e)‖ ≤
      S.profileRadius / 4)
    (hH : ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (w : ℂ) (complexify d)‖ ≤
      S.profileRadius / 4)
    (hv : |v - S.stateCenter| < S.stateRadius)
    (hη : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius) :
    passageEquation S (q : ℂ) (Q : ℂ)
        ((δ : ℂ), complexify χ, complexify e, complexify d, (v : ℂ), complexify η)
        (w : ℂ) (v : ℂ) =
      (S.field.realValue (Fin.append
        (Fin.append (Fin.append (Fin.append (slowProfiles S.slow q Q w χ)
          (additiveLeftProfiles S.left S.leftPower q δ w e))
          (additiveRightProfiles S.right S.rightPower q Q δ w d))
        (fun _ : Fin 1 => v)) η) : ℂ) := by
  let X := slowProfiles S.slow q Q w χ
  let E := additiveLeftProfiles S.left S.leftPower q δ w e
  let H := additiveRightProfiles S.right S.rightPower q Q δ w d
  let R : Space (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => v)) η
  have hXeq := additiveBPassageSlowProfiles_real hq hQ hw χ
  have hEeq := additiveBPassageLeftProfiles_real (δ := δ) hq hw e
  have hHeq := additiveBPassageRightProfiles_real (δ := δ) hq hQ hw d
  have hXlt : ‖complexify X‖ < S.profileRadius := by
    rw [← hXeq]
    exact lt_of_le_of_lt hX (by linarith [S.profileRadius_positive])
  have hElt : ‖complexify E‖ < S.profileRadius := by
    rw [← hEeq]
    exact lt_of_le_of_lt hE (by linarith [S.profileRadius_positive])
  have hHlt : ‖complexify H‖ < S.profileRadius := by
    rw [← hHeq]
    exact lt_of_le_of_lt hH (by linarith [S.profileRadius_positive])
  have hv' : ‖(v : ℂ) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
    simpa [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub] using hv
  have hroom := S.larger_room (complexify X) (complexify E) (complexify H)
    (v : ℂ) (complexify η) hXlt hElt hHlt hv' hη
  have hsingleton : complexify (fun _ : Fin 1 => v) =
      (fun _ : Fin 1 => (v : ℂ)) := by
    funext j
    rfl
  have hargs :
      passageArguments S (q : ℂ) (Q : ℂ)
        ((δ : ℂ), complexify χ, complexify e, complexify d, (v : ℂ), complexify η)
        (w : ℂ) (v : ℂ) = complexify R := by
    dsimp [passageArguments, R, X, E, H]
    rw [hXeq, hEeq, hHeq]
    rw [additiveB_complexify_append, additiveB_complexify_append,
      additiveB_complexify_append, additiveB_complexify_append, hsingleton]
  have hroomR : complexify R ∈ S.field.domain := by
    dsimp [R, X, E, H]
    rw [additiveB_complexify_append, additiveB_complexify_append,
      additiveB_complexify_append, additiveB_complexify_append, hsingleton]
    exact hroom
  have hvalue := additiveB_realValue_cast S.field R hroomR
  change S.field.value (passageArguments S (q : ℂ) (Q : ℂ)
    ((δ : ℂ), complexify χ, complexify e, complexify d, (v : ℂ), complexify η)
    (w : ℂ) (v : ℂ)) = _
  rw [hargs]
  exact hvalue

set_option maxHeartbeats 50000000
/- Proof sketch (06-additive.tex:129–163). Write `(q, Q, δ, χ, e, d, z₀, η) := C.layout x`
(real), `M := passageMargin D`, `p := C.outerEndpoint x`, `A τ := additiveBActionPath M q Q τ`,
`γ τ := additiveBPassagePath M q δ Q τ`. Take `Cs, Cf` from `passage_profile_bounds` and
`c₁ D := min (1/1024) (min (1 / (4 (Cs D + Cf D)))
(1 / (512 (Cf D + 1) (|D.boundRatio| + 1)))`.
(i) The path is real and stays between `q` and `p`: `log Q` is real, so `A τ` is real; the
action path room puts it between `q` and `Q`. For real `A ≥ q`, the real equation
`W + δ q log (W/q) = A` has a solution `W` near `A` (intermediate value theorem), which equals
`inverseAction (q, δ, A)` by the uniqueness clause of `inverseAction_spec`
(`additiveBActionPath_room` gives the room; the clock room lies in the wide one,
`additiveAClockRoom_subset_wide`). Thus `γ τ` is real and lies in `[q,p]`, with endpoints
`γ 0 = q` and `γ 1 = inverseAction (q, δ, Q) = p` (hypothesis).
(ii) Reparametrize the real solution: `t τ := (γ τ - q) / (p - q) ∈ [0,1]`,
`ψ τ := K.solution x (t τ)`. By `K.solution_derivative`, `C.field_identity` (with
`w = q + t (p - q) = γ τ`) and the chain rule,
`ψ' τ = (p - q) G_ℝ(profiles at γ τ, ψ τ) · γ' τ / (p - q)`. At real arguments the complex
profiles are the real ones (`Complex.ofReal_cpow`-type identities: for `w, c > 0`,
`exp (r (log w - log c)) = (w / c)^r`; the action is real), and
`S.field.value (complexify v) = (S.field.realValue v : ℂ)` by `S.field.real_values`; so `ψ`
solves the complex equation of the trajectory with `ψ 0 = z₀ = u 0` (`C.input_identity`,
`K.solution_initial`).
(iii) `ψ` stays in half the state room: `‖ψ τ - z₀‖ ≤ ∫ ‖G‖ ‖γ'‖ ≤ 8 bound/ρ_S · 2 Cf · C.amplitude
≤ r_S / 4` (first part of `passage_field_bounds`, valid on the whole state room where
`C.trajectory_room` keeps `ψ`; profiles small by `passage_profile_bounds` and `c₁`), and
`|z₀ - c| < C.inputRadius ≤ r_S / 8`.
(iv) Uniqueness: both `u` and `ψ` solve `y' = v τ y` with `v τ y := γ' τ · G(γ τ, y)`, which is
Lipschitz on `closedBall c (r_S/2)` with constant `32 bound/(ρ_S r_S) · F τ`, bounded on `[0,1]`
(second part of `passage_field_bounds`); `ODE_solution_unique_of_mem_Icc` (or a Gronwall
argument with `norm_le_gronwallBound_of_norm_deriv_right_le`) gives `u = ψ` on `[0,1]`.
Then `u 1 = ψ 1 = K.solution x 1 = K.transfer x` (`K.transfer_identity`). -/
/-- For certificates with amplitude below a fixed fraction of the profile box (depending only on
the room data), input radius within an eighth of the state room and parameter slack within half
of the parameter room, every solution of the complex residual equation along the endpoint path
from the input state that stays in half the state room ends at the real transfer, when the real
clocks lie in the clock room and the outer endpoint is the inverse action.
Source: `06-additive.tex:129–163`. -/
theorem passage_real_identity : ∃ c₁ : AdditiveBRoomData → ℝ, (∀ D, 0 < c₁ D ∧ c₁ D ≤ 1 / 1024) ∧
    ∀ (S : AdditiveBSpec) {a : ℕ} {K : ScalarKernel a} (C : AdditiveBCertificate K S)
      {θ s ε : ℝ}, 3 ≤ θ → θ ≤ C.threshold → 2 * passageMargin (additiveBRoomData S) + 1 ≤ s →
      0 < ε → ε ≤ 1 / 512 → C.amplitude ≤ c₁ (additiveBRoomData S) * min 1 S.profileRadius →
      C.inputRadius ≤ S.stateRadius / 8 → C.parameterSlack ≤ S.parameterRadius / 2 →
      ∀ x ∈ K.domain,
        ((additiveBRealPoint C x).1, (additiveBRealPoint C x).2.1) ∈ additiveAClockRoom θ s ε true →
        inverseAction ((additiveBRealPoint C x).1, (additiveBRealPoint C x).2.2.1,
          (additiveBRealPoint C x).2.1) = (C.outerEndpoint x : ℂ) →
        ∀ u : ℝ → ℂ, u 0 = (additiveBRealPoint C x).2.2.2.2.2.2.1 →
          (∀ τ ∈ Icc (0 : ℝ) 1, ‖u τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 ∧
            HasDerivWithinAt u
              (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S))
                  (additiveBRealPoint C x).1 (additiveBRealPoint C x).2.2.1
                  (additiveBRealPoint C x).2.1 τ *
                passageEquation S (additiveBRealPoint C x).1 (additiveBRealPoint C x).2.1
                  (additiveBRealPoint C x).2.2
                  (additiveBPassagePath (passageMargin (additiveBRoomData S))
                    (additiveBRealPoint C x).1 (additiveBRealPoint C x).2.2.1
                    (additiveBRealPoint C x).2.1 τ) (u τ)) (Icc 0 1) τ) →
          (K.transfer x : ℂ) = u 1 := by
  obtain ⟨Cs, Cf, hCsCf, hprofiles⟩ := passage_profile_bounds
  let c₁ : AdditiveBRoomData → ℝ := fun D =>
    min (1 / 1024) (min (1 / (4 * (Cs D + Cf D)))
      (1 / (512 * (Cf D + 1) * (|D.boundRatio| + 1))))
  have hc₁ : ∀ D, 0 < c₁ D ∧ c₁ D ≤ 1 / 1024 := by
    intro D
    have hCs := hCsCf D |>.1
    have hCf := hCsCf D |>.2
    have hden1 : 0 < 4 * (Cs D + Cf D) := by positivity
    have hden2 : 0 < 512 * (Cf D + 1) * (|D.boundRatio| + 1) := by positivity
    dsimp [c₁]
    refine ⟨?_, min_le_left _ _⟩
    apply lt_min
    · norm_num
    · apply lt_min
      · exact one_div_pos.mpr hden1
      · exact one_div_pos.mpr hden2
  refine ⟨c₁, hc₁, ?_⟩
  intro S a K C θ s ε hθ hθC hs hε0 hε hamp hInput hParam x hx hclock hInv u hu0 hu
  let D := additiveBRoomData S
  let M := passageMargin D
  let q : ℝ := (C.layout x).1
  let Q : ℝ := (C.layout x).2.1
  let δ : ℝ := (C.layout x).2.2.1
  let χ : Space S.slow.count := (C.layout x).2.2.2.1
  let e : Space S.left.count := (C.layout x).2.2.2.2.1
  let d : Space S.right.count := (C.layout x).2.2.2.2.2.1
  let z₀ : ℝ := (C.layout x).2.2.2.2.2.2.1
  let η : Space S.ordinaryDimension := (C.layout x).2.2.2.2.2.2.2
  let p : ℝ := C.outerEndpoint x
  let clockPoint : ℂ × ℂ × ℂ := ((q : ℂ), (δ : ℂ), (Q : ℂ))
  let args : AdditiveBBoundedPoint S :=
    ((δ : ℂ), complexify χ, complexify e, complexify d, (z₀ : ℂ), complexify η)
  have hadm := (C.admitted x).mp hx
  dsimp [q, Q, δ, χ, e, d, z₀, η] at hadm
  rcases hadm with ⟨hqC, hqQ, hδ, hχ, he, hd, hz₀, hη⟩
  change C.threshold < q at hqC
  change 4 * q < Q at hqQ
  change |δ| < C.amplitude at hδ
  change ‖χ‖ < C.amplitude at hχ
  change ‖e‖ < C.amplitude at he
  change ‖d‖ < C.amplitude at hd
  change |z₀ - S.stateCenter| < C.inputRadius at hz₀
  change ‖η - S.parameterCenter‖ < C.parameterSlack at hη
  have hq : 0 < q := by linarith [hθ, hθC, hqC]
  have hQ : 0 < Q := by linarith [hq, hqQ]
  have hend := C.endpoint x hx
  dsimp [q, Q, δ, p] at hend
  rcases hend with ⟨hpq, hact⟩
  change q < p at hpq
  have hM : 1 ≤ M := by
    dsimp [M, passageMargin]
    have hleft : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun j hj => abs_nonneg _
    have hright : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun j hj => abs_nonneg _
    linarith
  have hroomData := hCsCf D
  have hc₁A : c₁ D ≤ 1 / 1024 := (hc₁ D).2
  have hc₁B : c₁ D ≤ 1 / (4 * (Cs D + Cf D)) := by
    dsimp [c₁]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₁C : c₁ D ≤ 1 / (512 * (Cf D + 1) * (|D.boundRatio| + 1)) := by
    dsimp [c₁]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hc₁pos : 0 < c₁ D := (hc₁ D).1
  have hminProf : min 1 S.profileRadius ≤ S.profileRadius := min_le_right _ _
  have hminOne : min 1 S.profileRadius ≤ 1 := min_le_left _ _
  have hampProf : C.amplitude ≤ c₁ D * S.profileRadius := by
    calc
      C.amplitude ≤ c₁ D * min 1 S.profileRadius := hamp
      _ ≤ c₁ D * S.profileRadius := mul_le_mul_of_nonneg_left hminProf hc₁pos.le
  have hCsC₁ : Cs D * c₁ D ≤ 1 / 4 := by
    have hden : 0 < 4 * (Cs D + Cf D) := by nlinarith [(hCsCf D).1, (hCsCf D).2]
    have hfrac : Cs D / (4 * (Cs D + Cf D)) ≤ 1 / 4 := by
      apply (div_le_iff₀ hden).2
      nlinarith [(hCsCf D).2]
    calc
      Cs D * c₁ D ≤ Cs D * (1 / (4 * (Cs D + Cf D))) :=
        mul_le_mul_of_nonneg_left hc₁B (hCsCf D).1.le
      _ = Cs D / (4 * (Cs D + Cf D)) := by ring
      _ ≤ 1 / 4 := hfrac
  have hCfC₁ : Cf D * c₁ D ≤ 1 / 4 := by
    have hden : 0 < 4 * (Cs D + Cf D) := by nlinarith [(hCsCf D).1, (hCsCf D).2]
    have hfrac : Cf D / (4 * (Cs D + Cf D)) ≤ 1 / 4 := by
      apply (div_le_iff₀ hden).2
      nlinarith [(hCsCf D).1]
    calc
      Cf D * c₁ D ≤ Cf D * (1 / (4 * (Cs D + Cf D))) :=
        mul_le_mul_of_nonneg_left hc₁B (hCsCf D).2.le
      _ = Cf D / (4 * (Cs D + Cf D)) := by ring
      _ ≤ 1 / 4 := hfrac
  have hCsAmp : Cs D * C.amplitude ≤ S.profileRadius / 4 := by
    calc
      Cs D * C.amplitude ≤ Cs D * (c₁ D * S.profileRadius) :=
        mul_le_mul_of_nonneg_left hampProf (hCsCf D).1.le
      _ = (Cs D * c₁ D) * S.profileRadius := by ring
      _ ≤ S.profileRadius / 4 := by nlinarith [S.profileRadius_positive]
  have hCfAmp : Cf D * C.amplitude ≤ S.profileRadius / 4 := by
    calc
      Cf D * C.amplitude ≤ Cf D * (c₁ D * S.profileRadius) :=
        mul_le_mul_of_nonneg_left hampProf (hCsCf D).2.le
      _ = (Cf D * c₁ D) * S.profileRadius := by ring
      _ ≤ S.profileRadius / 4 := by nlinarith [S.profileRadius_positive]
  have hamp1024 : C.amplitude ≤ 1 / 1024 := by
    calc
      C.amplitude ≤ c₁ D * min 1 S.profileRadius := hamp
      _ ≤ c₁ D * 1 := mul_le_mul_of_nonneg_left hminOne hc₁pos.le
      _ ≤ 1 / 1024 := by nlinarith [hc₁A, hc₁pos]
  have hδsmall : |δ| < 1 / 1024 := hδ.trans_le hamp1024
  have hδnorm : ‖(δ : ℂ)‖ < 1 / 1024 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hδsmall
  have hclock' : ((q : ℂ), (Q : ℂ)) ∈ additiveAClockRoom θ s ε true := by
    change ((additiveBRealPoint C x).1, (additiveBRealPoint C x).2.1) ∈ _ at hclock
    simpa [additiveBRealPoint, q, Q] using hclock
  have hwide : ((q : ℂ), (Q : ℂ)) ∈ additiveWideClockRoom θ s ε true :=
    additiveAClockRoom_subset_wide θ s ε true hclock'
  have hpathroom : clockPoint ∈ passagePathRoom θ s ε := by
    change ((q : ℂ), (Q : ℂ)) ∈
      (additiveWideClockRoom θ s ε true ∪ additiveWideClockRoom θ s ε false) ∧
      ‖(δ : ℂ)‖ < 1 / 1024
    exact ⟨Or.inl hwide, hδnorm⟩
  have hprofilePoint := hprofiles S hθ hs hε0 hε clockPoint hpathroom args
  have hχnorm : ‖complexify χ‖ = ‖χ‖ := additiveB_norm_complexify χ
  have henorm : ‖complexify e‖ = ‖e‖ := additiveB_norm_complexify e
  have hdnorm : ‖complexify d‖ = ‖d‖ := additiveB_norm_complexify d
  have hηroom : ‖complexify η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := by
    rw [← additiveB_complexify_sub, additiveB_norm_complexify]
    exact le_of_lt (lt_of_lt_of_le hη hParam)
  have hηlt : ‖complexify η - complexify S.parameterCenter‖ < S.parameterRadius := by
    exact lt_of_le_of_lt hηroom (by linarith [S.parameterRadius_positive])
  have hXsmall (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖passageSlowProfiles S (q : ℂ) (Q : ℂ)
        (additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ) (complexify χ)‖ ≤
          S.profileRadius / 2 := by
    have h := (hprofilePoint.1 τ hτ).1
    calc
      _ ≤ Cs D * ‖complexify χ‖ := h
      _ ≤ Cs D * C.amplitude := by
        rw [hχnorm]
        exact mul_le_mul_of_nonneg_left hχ.le (hCsCf D).1.le
      _ ≤ S.profileRadius / 4 := hCsAmp
      _ ≤ S.profileRadius / 2 := by nlinarith [S.profileRadius_positive]
  have hEsmall (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖passageLeftProfiles S (q : ℂ) (δ : ℂ)
        (additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ) (complexify e)‖ ≤
          S.profileRadius / 4 := by
    have h := (hprofilePoint.1 τ hτ).2.1
    calc
      _ ≤ Cf D * ‖complexify e‖ := h
      _ ≤ Cf D * C.amplitude := by
        rw [henorm]
        exact mul_le_mul_of_nonneg_left he.le (hCsCf D).2.le
      _ ≤ S.profileRadius / 4 := hCfAmp
  have hHsmall (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ)
        (additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ) (complexify d)‖ ≤
          S.profileRadius / 4 := by
    have h := (hprofilePoint.1 τ hτ).2.2
    calc
      _ ≤ Cf D * ‖complexify d‖ := h
      _ ≤ Cf D * C.amplitude := by
        rw [hdnorm]
        exact mul_le_mul_of_nonneg_left hd.le (hCsCf D).2.le
      _ ≤ S.profileRadius / 4 := hCfAmp
  have hregular := additiveBPassagePath_regular hθ hM hs hε0 hε
  let γ : ℝ → ℂ := fun τ => additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ
  let γ' : ℝ → ℂ := fun τ => additiveBPassagePathDeriv M (q : ℂ) (δ : ℂ) (Q : ℂ) τ
  let w : ℝ → ℝ := fun τ => (γ τ).re
  let t : ℝ → ℝ := fun τ => (w τ - q) / (p - q)
  have hγreal (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      γ τ = (w τ : ℂ) ∧ q ≤ w τ ∧ w τ ≤ p := by
    obtain ⟨w', hw'q, hw'p, hγ⟩ :=
      additiveB_path_real_bounds hθ hM hs hε0 hε hq hQ hwide hδsmall hpq hact hτ
    have hwEq : w τ = w' := by
      dsimp [w, γ]
      rw [hγ]
      simp
    refine ⟨?_, ?_, ?_⟩
    · simpa [hwEq] using hγ
    · simpa [hwEq] using hw'q
    · simpa [hwEq] using hw'p
  have htrange (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : t τ ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨-, hwq, hwp⟩ := hγreal τ hτ
    have hpqpos : 0 < p - q := by linarith
    dsimp [t]
    constructor
    · exact div_nonneg (by linarith) hpqpos.le
    · exact (div_le_one hpqpos).2 (by linarith)
  have hline (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : q + t τ * (p - q) = w τ := by
    have hpqpos : p - q ≠ 0 := ne_of_gt (by linarith [hpq])
    dsimp [t]
    field_simp
    ring
  have hγzero : γ 0 = (q : ℂ) := by
    have hA0 : additiveBActionPath M (q : ℂ) (Q : ℂ) 0 = (q : ℂ) := by
      rw [additiveB_actionPath_real hQ]
      norm_num [smoothStep]
      <;> ring
    have hroom0 : ((q : ℂ), (δ : ℂ), (q : ℂ)) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
      rw [Hilbert16.AdditiveA.inverseActionRoom]
      refine ⟨?_, ?_, ?_⟩
      · simpa [Complex.norm_real] using (show |δ| < 1 / 64 by linarith)
      · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq] using (by linarith : q / 2 < q)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
        have hprod : (((q : ℂ) * starRingEnd ℂ (q : ℂ)).re) = q * q := by simp
        rw [hprod]
        nlinarith
    have hinv0 : inverseAction ((q : ℂ), (δ : ℂ), (q : ℂ)) = (q : ℂ) := by
      have h := (inverseAction_spec.2 _ hroom0).2.2 (q : ℂ)
        (by simp; positivity) (by simp [hq.ne'])
      exact h.symm
    change inverseAction ((q : ℂ), (δ : ℂ),
      additiveBActionPath M (q : ℂ) (Q : ℂ) 0) = (q : ℂ)
    rw [hA0, hinv0]
  have htzero : t 0 = 0 := by
    change ((γ 0).re - q) / (p - q) = 0
    rw [hγzero]
    simp
  have hAone : additiveBActionPath M (q : ℂ) (Q : ℂ) 1 = (Q : ℂ) := by
    rw [additiveB_actionPath_real hQ]
    norm_num [smoothStep]
    <;> ring
  have hγone : γ 1 = (p : ℂ) := by
    dsimp [γ, additiveBPassagePath]
    rw [hAone]
    exact hInv
  have htone : t 1 = 1 := by
    dsimp [t, w]
    rw [hγone]
    simp only [Complex.ofReal_re]
    field_simp [ne_of_gt (sub_pos.mpr hpq)] <;> ring_nf
  have hγder (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt γ (γ' τ) (Icc 0 1) τ := by
    simpa [γ, γ'] using (hregular.2.2.2.2 clockPoint hpathroom τ hτ).1
  have hγspeed (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖γ' τ‖ ≤ 2 * ‖additiveBActionPathDeriv M (q : ℂ) (Q : ℂ) τ‖ := by
    simpa [γ, γ'] using (hregular.2.2.2.2 clockPoint hpathroom τ hτ).2.2
  have hAderCast (τ : ℝ) :
      additiveBActionPathDeriv M (q : ℂ) (Q : ℂ) τ =
        ((if τ ≤ 1 / 3 then 3 * smoothStepDeriv (3 * τ) * (M * Real.log Q)
          else if τ ≤ 2 / 3 then 3 * smoothStepDeriv (3 * τ - 1) *
            (Q - q - 2 * (M * Real.log Q))
          else 3 * smoothStepDeriv (3 * τ - 2) * (M * Real.log Q) : ℝ) : ℂ) := by
    have hlog : Complex.log (Q : ℂ) = (Real.log Q : ℂ) :=
      (Complex.ofReal_log hQ.le).symm
    unfold additiveBActionPathDeriv
    rw [hlog]
    split_ifs <;> push_cast <;> ring
  have hγder_real (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      γ' τ = (((γ' τ).re : ℝ) : ℂ) := by
    have hγτ := (hγreal τ hτ).1
    have hden : 1 + (δ : ℂ) * (q : ℂ) / γ τ =
        ((1 + δ * q / w τ : ℝ) : ℂ) := by
      rw [hγτ]
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_mul]
    have hdenPath : 1 + (δ : ℂ) * (q : ℂ) /
        additiveBPassagePath M (q : ℂ) (δ : ℂ) (Q : ℂ) τ =
          ((1 + δ * q / w τ : ℝ) : ℂ) := by
      change 1 + (δ : ℂ) * (q : ℂ) / γ τ = _
      exact hden
    apply Complex.ext
    · rfl
    · dsimp [γ']
      rw [additiveBPassagePathDeriv, hAderCast τ, hdenPath, ← Complex.ofReal_div]
      exact Complex.ofReal_im _
  have hγreder (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt w (γ' τ).re (Icc 0 1) τ := by
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ (hγder τ hτ)
  have htder (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt t ((γ' τ).re / (p - q)) (Icc 0 1) τ := by
    dsimp [t]
    exact ((hγreder τ hτ).sub_const q).div_const (p - q)
  let Y : ℝ → ℂ := fun τ => (K.solution x (t τ) : ℂ)
  have hYder (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt Y
        (γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)) (Icc 0 1) τ := by
    have htτ := htrange τ hτ
    have hsol := K.solution_derivative x hx (t τ) htτ
    have hcomp := hsol.comp_hasDerivWithinAt τ (htder τ hτ)
    have hYraw := hcomp.ofReal_comp
    have hγτ := hγreal τ hτ |>.1
    have hwτ : 0 < w τ := by
      obtain ⟨-, hwq, -⟩ := hγreal τ hτ
      linarith
    have hXw : ‖passageSlowProfiles S (q : ℂ) (Q : ℂ) (w τ : ℂ)
        (complexify χ)‖ ≤ S.profileRadius / 2 := by
      simpa [γ, hγτ] using hXsmall τ hτ
    have hEw : ‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (w τ : ℂ)
        (complexify e)‖ ≤ S.profileRadius / 4 := by
      simpa [γ, hγτ] using hEsmall τ hτ
    have hHw : ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (w τ : ℂ)
        (complexify d)‖ ≤ S.profileRadius / 4 := by
      simpa [γ, hγτ] using hHsmall τ hτ
    have hlineτ := hline τ hτ
    have hfield := C.field_identity x (t τ) (K.solution x (t τ))
      (K.solution_room x hx (t τ) htτ) hx
    have hfield' : K.field (x, t τ, K.solution x (t τ)) =
        (p - q) * S.field.realValue
          (Fin.append (Fin.append (Fin.append
            (Fin.append (slowProfiles S.slow q Q (q + t τ * (p - q)) χ)
              (additiveLeftProfiles S.left S.leftPower q δ (q + t τ * (p - q)) e))
            (additiveRightProfiles S.right S.rightPower q Q δ (q + t τ * (p - q)) d))
            (fun _ : Fin 1 => K.solution x (t τ))) η) := by
      simpa [q, Q, δ, χ, e, d, η, p] using hfield
    rw [hlineτ] at hfield'
    have hstate : |K.solution x (t τ) - S.stateCenter| < S.stateRadius :=
      C.trajectory_room x hx (t τ) htτ
    have hEqReal :
        passageEquation S (q : ℂ) (Q : ℂ)
          ((δ : ℂ), complexify χ, complexify e, complexify d, (K.solution x (t τ) : ℂ),
            complexify η) (w τ : ℂ) (K.solution x (t τ) : ℂ) =
          (S.field.realValue (Fin.append
            (Fin.append (Fin.append
              (Fin.append (slowProfiles S.slow q Q (w τ) χ)
                (additiveLeftProfiles S.left S.leftPower q δ (w τ) e))
              (additiveRightProfiles S.right S.rightPower q Q δ (w τ) d))
            (fun _ : Fin 1 => K.solution x (t τ))) η) : ℂ) :=
      additiveB_passageEquation_real (S := S) (q := q) (Q := Q)
        (δ := δ) (w := w τ) (χ := χ) (e := e) (d := d) (η := η)
        (v := K.solution x (t τ)) hq hQ hwτ hXw hEw hHw hstate hηlt
    have hEq : passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) =
        (S.field.realValue
          (Fin.append (Fin.append (Fin.append
            (Fin.append (slowProfiles S.slow q Q (w τ) χ)
              (additiveLeftProfiles S.left S.leftPower q δ (w τ) e))
            (additiveRightProfiles S.right S.rightPower q Q δ (w τ) d))
            (fun _ : Fin 1 => K.solution x (t τ))) η) : ℂ) := by
      rw [hγτ]
      change passageEquation S (q : ℂ) (Q : ℂ)
        ((δ : ℂ), complexify χ, complexify e, complexify d,
          (K.solution x (t τ) : ℂ), complexify η)
        (w τ : ℂ) (K.solution x (t τ) : ℂ) = _
      exact hEqReal
    have hfieldComplex : (K.field (x, t τ, K.solution x (t τ)) : ℂ) =
        (p - q : ℂ) * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) := by
      have hc := congrArg (fun r : ℝ => (r : ℂ)) hfield'
      simp only [Complex.ofReal_mul] at hc
      rw [← hEq] at hc
      simpa [args, γ, Y] using hc
    have hpqne : p - q ≠ 0 := ne_of_gt (sub_pos.mpr hpq)
    have hcoef : (K.field (x, t τ, K.solution x (t τ)) : ℂ) *
          (((γ' τ).re / (p - q) : ℝ) : ℂ) =
        γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) := by
      have hcancel : (p - q : ℂ) * (((γ' τ).re / (p - q) : ℝ) : ℂ) =
          (((γ' τ).re : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
        congr 1
        field_simp [hpqne]
      rw [hfieldComplex]
      calc
        ((p - q : ℂ) * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)) *
            (((γ' τ).re / (p - q) : ℝ) : ℂ) =
            passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) *
              ((p - q : ℂ) * (((γ' τ).re / (p - q) : ℝ) : ℂ)) := by ring
        _ = passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) *
              (((γ' τ).re : ℝ) : ℂ) := by rw [hcancel]
        _ = γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ) := by
              rw [← hγder_real τ hτ]
              ring
    have hYraw' : HasDerivWithinAt Y
        ((K.field (x, t τ, K.solution x (t τ)) : ℂ) *
          (((γ' τ).re / (p - q) : ℝ) : ℂ)) (Icc 0 1) τ := by
      simpa [Y] using hYraw
    exact hYraw'.congr_deriv hcoef
  have hYcont : ContinuousOn Y (Icc 0 1) := by
    intro τ hτ
    exact (hYder τ hτ).continuousWithinAt
  let F : ℝ → ℝ := fun τ =>
    (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
      ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
        ‖γ' τ‖
  have hFint : IntervalIntegrable F MeasureTheory.volume 0 1 := by
    simpa [F, γ, γ', clockPoint, args] using hprofilePoint.2.1
  have hFtotal : ∫ τ in (0 : ℝ)..1, F τ ≤
      Cf D * (‖complexify e‖ + ‖complexify d‖) := by
    simpa [F, γ, γ', clockPoint, args] using hprofilePoint.2.2
  have hFnonneg (τ : ℝ) : 0 ≤ F τ := by
    dsimp [F]
    positivity
  let k₀ : ℝ := 8 * S.field.bound / S.profileRadius
  have hk₀ : 0 ≤ k₀ := by
    dsimp [k₀]
    exact div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      S.profileRadius_positive.le
  have hYrhsBound (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ ≤ k₀ * F τ := by
    have hFB := passage_field_bounds S (hXsmall τ hτ) (hEsmall τ hτ) (hHsmall τ hτ) hηroom
    have hstate : ‖Y τ - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      dsimp [Y]
      have htτ := htrange τ hτ
      have hr := C.trajectory_room x hx (t τ) htτ
      simpa [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub] using hr
    have hval := hFB.1 (Y τ) hstate
    have hval' : ‖passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ ≤
        k₀ * (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
          ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) := by
      change ‖passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ ≤ _ at hval
      simpa [k₀] using hval
    calc
      ‖γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ =
          ‖γ' τ‖ * ‖passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ := norm_mul _ _
      _ ≤ ‖γ' τ‖ * (k₀ *
          (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
            ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖)) :=
            mul_le_mul_of_nonneg_left hval' (norm_nonneg _)
      _ = k₀ * F τ := by dsimp [F]; ring
  have hBint : IntervalIntegrable (fun τ => k₀ * F τ) MeasureTheory.volume 0 1 :=
    hFint.const_mul k₀
  have hYderivBound (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
      ‖deriv Y τ‖ ≤ k₀ * F τ := by
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hτ
    have hAt := (hYder τ hτ').hasDerivAt (Icc_mem_nhds hτ.1 hτ.2)
    rw [hAt.deriv]
    exact hYrhsBound τ hτ'
  have hYdisp (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖Y τ - Y 0‖ ≤ ∫ σ in (0 : ℝ)..τ, k₀ * F σ := by
    have hτ0 : 0 ≤ τ := hτ.1
    have hYcτ : ContinuousOn Y (Icc (0 : ℝ) τ) :=
      hYcont.mono (Icc_subset_Icc_right hτ.2)
    have hYbτ : ∀ᵐ σ, σ ∈ Ioo (0 : ℝ) τ → ‖deriv Y σ‖ ≤ k₀ * F σ :=
      Filter.Eventually.of_forall fun σ hστ =>
        hYderivBound σ (Ioo_subset_Ioo_right hτ.2 hστ)
    have hBintτ : IntervalIntegrable (fun σ => k₀ * F σ) MeasureTheory.volume 0 τ :=
      hBint.mono_set (uIcc_subset_uIcc (by norm_num) (by simpa using hτ))
    have hYboundAE :
        (fun σ => ‖deriv Y σ‖) ≤ᵐ[MeasureTheory.volume.restrict (uIoc 0 τ)]
          (fun σ => k₀ * F σ) := by
      rw [uIoc_of_le hτ0, ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).2 hYbτ
    have hDerInt : IntervalIntegrable (deriv Y) MeasureTheory.volume 0 τ := by
      apply hBintτ.mono_fun' (aestronglyMeasurable_deriv _ _)
      exact hYboundAE
    have hDerAt (σ : ℝ) (hστ : σ ∈ Ioo (0 : ℝ) τ) :
        HasDerivAt Y (deriv Y σ) σ := by
      have hσ01 : σ ∈ Icc (0 : ℝ) 1 :=
        ⟨le_of_lt hστ.1, le_of_lt (hστ.2.trans_le hτ.2)⟩
      have hAt := (hYder σ hσ01).hasDerivAt
        (Icc_mem_nhds hστ.1 (hστ.2.trans_le hτ.2))
      exact hAt.congr_deriv hAt.deriv.symm
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ0
      hYcτ hDerAt hDerInt
    rw [← hFTC]
    have hYboundIoc : ∀ᵐ σ ∂MeasureTheory.volume, σ ∈ Ioc 0 τ →
        ‖deriv Y σ‖ ≤ k₀ * F σ := by
      have hYboundU := MeasureTheory.ae_imp_of_ae_restrict hYboundAE
      simpa [uIoc_of_le hτ0] using hYboundU
    exact intervalIntegral.norm_integral_le_of_norm_le hτ0 hYboundIoc hBintτ
  have hpartial_le (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      (∫ σ in (0 : ℝ)..τ, k₀ * F σ) ≤ ∫ σ in (0 : ℝ)..1, k₀ * F σ := by
    apply intervalIntegral.integral_mono_interval (by norm_num) hτ.1 hτ.2
    · exact Filter.Eventually.of_forall fun σ => mul_nonneg hk₀ (hFnonneg σ)
    · exact hBint
  have htotalBound : k₀ * (∫ τ in (0 : ℝ)..1, F τ) ≤ S.stateRadius / 32 := by
    have hsum : ‖complexify e‖ + ‖complexify d‖ ≤ 2 * C.amplitude := by
      rw [henorm, hdnorm]
      linarith [he, hd]
    have hratio : D.boundRatio = S.field.bound / S.stateRadius := rfl
    have hratioPos : 0 < D.boundRatio := by
      rw [hratio]
      exact div_pos S.field.bound_positive S.stateRadius_positive
    have hCfPos : 0 < Cf D := (hCsCf D).2
    have hboundEq : S.field.bound = D.boundRatio * S.stateRadius := by
      rw [hratio]
      field_simp [S.stateRadius_positive.ne']
    have hc₁C' : c₁ D ≤ 1 / (512 * (Cf D + 1) * (D.boundRatio + 1)) := by
      simpa [abs_of_pos hratioPos] using hc₁C
    have hfactor : 16 * Cf D * D.boundRatio * c₁ D ≤ 1 / 32 := by
      have hden : 0 < 512 * (Cf D + 1) * (D.boundRatio + 1) := by
        have hcf : 0 < Cf D + 1 := by linarith
        have hratio : 0 < D.boundRatio + 1 := by linarith
        positivity
      have hprod : Cf D * D.boundRatio ≤ (Cf D + 1) * (D.boundRatio + 1) := by
        nlinarith [hCsCf D |>.2, hratioPos]
      have hcoef : 0 ≤ 16 * Cf D * D.boundRatio :=
        mul_nonneg (mul_nonneg (by norm_num) hCfPos.le) hratioPos.le
      calc
        16 * Cf D * D.boundRatio * c₁ D =
            (16 * Cf D * D.boundRatio) * c₁ D := by ring
        _ ≤ (16 * Cf D * D.boundRatio) *
            (1 / (512 * (Cf D + 1) * (D.boundRatio + 1))) :=
              mul_le_mul_of_nonneg_left hc₁C' hcoef
        _ = 16 * Cf D * D.boundRatio /
            (512 * (Cf D + 1) * (D.boundRatio + 1)) := by ring
        _ ≤ 16 / 512 := by
          apply (div_le_iff₀ hden).2
          nlinarith [hprod]
        _ = 1 / 32 := by norm_num
    calc
      k₀ * (∫ τ in (0 : ℝ)..1, F τ) ≤
          k₀ * (Cf D * (‖complexify e‖ + ‖complexify d‖)) :=
            mul_le_mul_of_nonneg_left hFtotal hk₀
      _ ≤ k₀ * (Cf D * (2 * C.amplitude)) := by
        apply mul_le_mul_of_nonneg_left _ hk₀
        exact mul_le_mul_of_nonneg_left hsum (hCsCf D).2.le
      _ ≤ k₀ * (Cf D * (2 * (c₁ D * S.profileRadius))) := by
        apply mul_le_mul_of_nonneg_left _ hk₀
        apply mul_le_mul_of_nonneg_left
        · exact mul_le_mul_of_nonneg_left hampProf (by norm_num)
        · exact (hCsCf D).2.le
      _ = 16 * S.field.bound * Cf D * c₁ D := by
        dsimp [k₀]
        field_simp [S.profileRadius_positive.ne']
        ring
      _ = (16 * Cf D * D.boundRatio * c₁ D) * S.stateRadius := by rw [hboundEq]; ring
      _ ≤ S.stateRadius / 32 := by nlinarith [hfactor, S.stateRadius_positive]
  have hY0 : Y 0 = (z₀ : ℂ) := by
    dsimp [Y]
    rw [htzero, K.solution_initial x hx]
    exact congrArg (fun v : ℝ => (v : ℂ)) (by simpa [z₀] using C.input_identity x hx)
  have hYdispSmall (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖Y τ - Y 0‖ ≤ S.stateRadius / 32 := by
    calc
      ‖Y τ - Y 0‖ ≤ ∫ σ in (0 : ℝ)..τ, k₀ * F σ := hYdisp τ hτ
      _ ≤ ∫ σ in (0 : ℝ)..1, k₀ * F σ := hpartial_le τ hτ
      _ = k₀ * (∫ σ in (0 : ℝ)..1, F σ) := by rw [intervalIntegral.integral_const_mul]
      _ ≤ S.stateRadius / 32 := htotalBound
  have hYhalf (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖Y τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
    have hstart : ‖Y 0 - (S.stateCenter : ℂ)‖ = |z₀ - S.stateCenter| := by
      rw [hY0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖Y τ - (S.stateCenter : ℂ)‖ =
          ‖(Y τ - Y 0) + (Y 0 - (S.stateCenter : ℂ))‖ := by congr 1 <;> abel
      _ ≤ ‖Y τ - Y 0‖ + ‖Y 0 - (S.stateCenter : ℂ)‖ := norm_add_le _ _
      _ ≤ S.stateRadius / 32 + C.inputRadius := by
        rw [hstart]
        exact add_le_add (hYdispSmall τ hτ) (le_of_lt hz₀)
      _ ≤ S.stateRadius / 32 + S.stateRadius / 8 := by gcongr
      _ < S.stateRadius / 2 := by linarith [S.stateRadius_positive]
  have hspeedBound : 0 ≤ 18 * (‖(Q : ℂ)‖ + M * (Real.log ‖(Q : ℂ)‖ + 2)) := by
    have hQnorm : 1 ≤ ‖(Q : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hQ]
      have hq3 : 3 < q := by linarith [hθ, hθC, hqC]
      linarith [hqQ, hq3]
    have hlog : 0 ≤ Real.log ‖(Q : ℂ)‖ := Real.log_nonneg hQnorm
    positivity
  let V : ℝ := 18 * (‖(Q : ℂ)‖ + M * (Real.log ‖(Q : ℂ)‖ + 2))
  have hV : 0 ≤ V := by dsimp [V]; exact hspeedBound
  have hspeedGlobal (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) : ‖γ' τ‖ ≤ V := by
    have hAct := additiveBActionPath_room hθ hM hs hε0 hε hwide hδnorm hτ
    have hAspeed :
        ‖additiveBActionPathDeriv M (q : ℂ) (Q : ℂ) τ‖ ≤
          9 * (‖(Q : ℂ)‖ + M * (Real.log ‖(Q : ℂ)‖ + 2)) := by
      exact hAct.2.2.2.2.2.2.2.2.2
    calc
      ‖γ' τ‖ ≤ 2 * ‖additiveBActionPathDeriv M (q : ℂ) (Q : ℂ) τ‖ := hγspeed τ hτ
      _ ≤ 2 * (9 * (‖(Q : ℂ)‖ + M * (Real.log ‖(Q : ℂ)‖ + 2))) := by gcongr
      _ = V := by dsimp [V]; ring
  have hfastSum (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
        ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖ ≤
        2 * Cf D * C.amplitude := by
    have h := hprofilePoint.1 τ hτ
    have hE : ‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ ≤
        Cf D * ‖complexify e‖ := by simpa [args, clockPoint, γ] using h.2.1
    have hH : ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖ ≤
        Cf D * ‖complexify d‖ := by simpa [args, clockPoint, γ] using h.2.2
    calc
      _ ≤ Cf D * ‖complexify e‖ + Cf D * ‖complexify d‖ := add_le_add hE hH
      _ = Cf D * (‖complexify e‖ + ‖complexify d‖) := by ring
      _ ≤ Cf D * (2 * C.amplitude) := by
        apply mul_le_mul_of_nonneg_left _ (hCsCf D).2.le
        rw [henorm, hdnorm]
        linarith [he, hd]
      _ = 2 * Cf D * C.amplitude := by ring
  let Kglobal : ℝ := V *
    ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) * (2 * Cf D * C.amplitude))
  have hLcoef : 0 ≤ 32 * S.field.bound / (S.profileRadius * S.stateRadius) :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
  have hCfNonneg : 0 ≤ Cf D := (hCsCf D).2.le
  have hAmpNonneg : 0 ≤ C.amplitude := C.amplitude_positive.le
  have hfastCoef : 0 ≤ 2 * Cf D * C.amplitude :=
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hCfNonneg) hAmpNonneg
  have hKglobal : 0 ≤ Kglobal := by
    dsimp [Kglobal]
    exact mul_nonneg hV (mul_nonneg hLcoef hfastCoef)
  have hLipTime (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      LipschitzOnWith ⟨Kglobal, hKglobal⟩
        (fun v => γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) v)
        (Metric.closedBall (S.stateCenter : ℂ) (S.stateRadius / 2)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv v' hv'
    rw [Metric.mem_closedBall, dist_eq_norm] at hv hv'
    rw [dist_eq_norm, dist_eq_norm]
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hτ
    have hFB := passage_field_bounds S (hXsmall τ hτ') (hEsmall τ hτ')
      (hHsmall τ hτ') hηroom
    have hval := hFB.2 v v' hv hv'
    have hL := hLcoef
    have hspeed := hspeedGlobal τ hτ'
    have hfast := hfastSum τ hτ'
    have hreal :
        ‖γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) v -
          γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) v'‖ ≤
          Kglobal * ‖v - v'‖ := by
      have h1 : ‖γ' τ‖ *
          ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
            (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
              ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
            ‖v - v'‖) ≤
          V * ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
            (2 * Cf D * C.amplitude) * ‖v - v'‖) := by
        have hspeedStep : ‖γ' τ‖ *
            ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
              ‖v - v'‖) ≤
            V * ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
              ‖v - v'‖) :=
          mul_le_mul_of_nonneg_right hspeed (by positivity)
        have hfastStep :
            V * ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
              ‖v - v'‖) ≤
            V * ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (2 * Cf D * C.amplitude) * ‖v - v'‖) := by
          apply mul_le_mul_of_nonneg_left ?_ hV
          calc
            (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                  ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
                ‖v - v'‖ =
              (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                ((‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                  ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
                  ‖v - v'‖) := by ring
            _ ≤ (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                ((2 * Cf D * C.amplitude) * ‖v - v'‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hfast (norm_nonneg _)) hL
            _ = (32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                (2 * Cf D * C.amplitude) * ‖v - v'‖ := by ring
        exact hspeedStep.trans hfastStep
      calc
        _ = ‖γ' τ‖ * ‖passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) v -
              passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) v'‖ := by
                rw [← mul_sub, norm_mul]
        _ ≤ ‖γ' τ‖ *
              ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
                (‖passageLeftProfiles S (q : ℂ) (δ : ℂ) (γ τ) (complexify e)‖ +
                  ‖passageRightProfiles S (q : ℂ) (Q : ℂ) (δ : ℂ) (γ τ) (complexify d)‖) *
                ‖v - v'‖) := mul_le_mul_of_nonneg_left hval (norm_nonneg _)
        _ ≤ V * ((32 * S.field.bound / (S.profileRadius * S.stateRadius)) *
              (2 * Cf D * C.amplitude) * ‖v - v'‖) := h1
        _ = Kglobal * ‖v - v'‖ := by dsimp [Kglobal]; ring
    exact_mod_cast hreal
  have hUcont : ContinuousOn u (Icc (0 : ℝ) 1) := by
    intro τ hτ
    exact (hu τ hτ).2.continuousWithinAt
  have huMem (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      u τ ∈ Metric.closedBall (S.stateCenter : ℂ) (S.stateRadius / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hu τ (Ico_subset_Icc_self hτ)).1.le
  have hYmem (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      Y τ ∈ Metric.closedBall (S.stateCenter : ℂ) (S.stateRadius / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hYhalf τ (Ico_subset_Icc_self hτ)).le
  have hroomWithin (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      Icc (0 : ℝ) 1 ∈ 𝓝[Ici τ] τ := by
    have hupper : Iic (1 : ℝ) ∈ 𝓝 τ := Iic_mem_nhds hτ.2
    apply Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hupper))
    intro r hr
    exact ⟨le_trans hτ.1 hr.1, hr.2⟩
  have huDeriv (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt u
        (γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (u τ)) (Ici τ) τ := by
    exact (hu τ (Ico_subset_Icc_self hτ)).2.mono_of_mem_nhdsWithin (hroomWithin τ hτ)
  have hYDeriv (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt Y
        (γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)) (Ici τ) τ := by
    exact (hYder τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin (hroomWithin τ hτ)
  let diffCurve : ℝ → ℂ := fun τ => u τ - Y τ
  let diffField : ℝ → ℂ := fun τ =>
    γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (u τ) -
      γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)
  have hstart : u 0 = Y 0 := hu0.trans hY0.symm
  have hdiffCont : ContinuousOn diffCurve (Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun τ => u τ - Y τ) (Icc (0 : ℝ) 1)
    exact hUcont.sub hYcont
  have hdiffDeriv (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt diffCurve (diffField τ) (Ici τ) τ := by
    change HasDerivWithinAt (fun σ => u σ - Y σ)
      (γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (u τ) -
        γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)) (Ici τ) τ
    exact (huDeriv τ hτ).sub (hYDeriv τ hτ)
  have hdiffBound (τ : ℝ) (hτ : τ ∈ Ico (0 : ℝ) 1) :
      ‖diffField τ‖ ≤ Kglobal * ‖diffCurve τ‖ := by
    have h := (hLipTime τ hτ).dist_le_mul (u τ) (huMem τ hτ) (Y τ) (hYmem τ hτ)
    rw [dist_eq_norm, dist_eq_norm] at h
    have h' :
        ‖γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (u τ) -
          γ' τ * passageEquation S (q : ℂ) (Q : ℂ) args (γ τ) (Y τ)‖ ≤
          Kglobal * ‖u τ - Y τ‖ := by exact_mod_cast h
    simpa [diffField, diffCurve] using h'
  have hdiffInit : diffCurve 0 = 0 := by simp [diffCurve, hstart]
  have hgronwall := norm_le_gronwallBound_of_norm_deriv_right_le
    (δ := 0) (K := Kglobal) (ε := 0) (a := 0) (b := 1)
    hdiffCont hdiffDeriv (by simp [hdiffInit]) (fun τ hτ => by
      calc
        ‖diffField τ‖ ≤ Kglobal * ‖diffCurve τ‖ := hdiffBound τ hτ
        _ = Kglobal * ‖diffCurve τ‖ + 0 := by simp)
  have hzero : ‖u 1 - Y 1‖ ≤ 0 := by
    have h := hgronwall 1 ⟨zero_le_one, le_rfl⟩
    simpa [diffCurve, gronwallBound_ε0_δ0] using h
  have hEq1 : u 1 = Y 1 := by
    have hnorm : ‖u 1 - Y 1‖ = 0 := le_antisymm hzero (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  calc
    (K.transfer x : ℂ) = (K.solution x 1 : ℂ) := by rw [K.transfer_identity x hx]
    _ = Y 1 := by simp [Y, htone]
    _ = u 1 := hEq1.symm

end Hilbert16.AdditiveB
