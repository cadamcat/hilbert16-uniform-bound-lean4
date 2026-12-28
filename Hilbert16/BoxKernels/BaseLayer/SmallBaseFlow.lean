import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.Pending.InnerBallLipschitz
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.TerminalAnnuli.LayerSolution
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Regular base flows of small autonomous fields

An autonomous bounded holomorphic base field with room around a state
center has a real-analytic flow on a fixed open domain: the flow at time
`t` is the normalized passage of the field scaled by `t`. Scaling the
normalized time shows that it solves the base equation in `t`, reversing it
inverts the flow, so the flow is regular in the initial state.
Source: 07-regular.tex:29-40; 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology NNReal

variable {k : ℕ}

/-- Base field arguments at a time, a state and parameters. -/
def baseArgs (t z : ℝ) (η : Space k) : Space (1 + 1 + k) :=
  Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η

/-- Data of an autonomous small base field. -/
structure AutoBaseData (k : ℕ) where
  field : BoundedAnalyticField (1 + 1 + k)
  autonomous : ∀ (t t' z : ℝ) (η : Space k),
    field.realValue (baseArgs t z η) = field.realValue (baseArgs t' z η)
  stateCenter : ℝ
  stateRadius : ℝ
  stateRadius_pos : 0 < stateRadius
  parameterCenter : Space k
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  stateBound : ℝ
  stateSlack : ℝ
  stateSlack_pos : 0 < stateSlack
  room : ∀ (t z : ℂ) (η : ComplexSpace k),
    (∃ r ∈ Icc (0 : ℝ) 1, ‖t - (r : ℂ)‖ < stateSlack) →
    ‖z - (stateCenter : ℂ)‖ < stateBound → ‖η - complexify parameterCenter‖ < parameterRadius →
    Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η ∈ field.domain
  small : stateRadius + 6 * field.bound + stateSlack < stateBound

namespace AutoBaseData

variable (B : AutoBaseData k)

/-- Packed flow parameters: base parameters and a time scale. -/
def pack (η : Space k) (c : ℝ) : Space (k + 1) := Fin.append η (fun _ : Fin 1 => c)
def unpackη (p : Space (k + 1)) : Space k := fun l => p (Fin.castAdd 1 l)
def unpackc (p : Space (k + 1)) : ℝ := p (Fin.natAdd k 0)

@[simp] theorem unpackη_pack (η : Space k) (c : ℝ) : unpackη (pack η c) = η := by
  funext l; simp [unpackη, pack]
@[simp] theorem unpackc_pack (η : Space k) (c : ℝ) : unpackc (pack η c) = c := by
  simp [unpackc, pack]

/-- The tube radius of the scaled passages. -/
def tubeRadius : ℝ := (B.stateRadius + 6 * B.field.bound + B.stateBound) / 2

theorem tubeRadius_lt : B.tubeRadius < B.stateBound := by
  unfold tubeRadius; linarith [B.small, B.stateSlack_pos]

theorem tubeRadius_gt : B.stateRadius + 6 * B.field.bound < B.tubeRadius := by
  unfold tubeRadius; linarith [B.small, B.stateSlack_pos]

theorem args_domain {η : Space k} (hη : ‖η - B.parameterCenter‖ < B.parameterRadius) {z : ℝ}
    (hz : |z - B.stateCenter| < B.stateBound) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    complexify (baseArgs t z η) ∈ B.field.domain := by
  have h := B.room (t : ℂ) (z : ℂ) (complexify η) ⟨t, ht, by simpa using B.stateSlack_pos⟩
    (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hz)
    (by
      have heq : complexify η - complexify B.parameterCenter =
          complexify (η - B.parameterCenter) := by
        funext j; simp [complexify, Complex.ofReal_sub]
      rw [heq, norm_complexify]; exact hη)
  unfold baseArgs
  rw [complexify_append, complexify_append]
  exact h

theorem realValue_abs_le {x : Space (1 + 1 + k)} (hx : complexify x ∈ B.field.domain) :
    |B.field.realValue x| ≤ B.field.bound :=
  (Complex.abs_re_le_norm _).trans (B.field.bounded _ hx)

/-- The base field is Lipschitz in the state on the passage tube. -/
theorem lipschitz {η : Space k} (hη : ‖η - B.parameterCenter‖ < B.parameterRadius) {z₁ z₂ : ℝ}
    (h₁ : |z₁ - B.stateCenter| < B.tubeRadius) (h₂ : |z₂ - B.stateCenter| < B.tubeRadius) :
    |B.field.realValue (baseArgs 0 z₁ η) - B.field.realValue (baseArgs 0 z₂ η)| ≤
      (4 * B.field.bound / (B.stateBound - B.tubeRadius)) * |z₁ - z₂| := by
  set g : ℂ → ℂ := fun w => B.field.value (Fin.append (Fin.append (fun _ : Fin 1 => ((0 : ℝ) : ℂ))
    (fun _ : Fin 1 => w)) (complexify η)) with hg
  have hηc : ‖complexify η - complexify B.parameterCenter‖ < B.parameterRadius := by
    have heq : complexify η - complexify B.parameterCenter =
        complexify (η - B.parameterCenter) := by
      funext j; simp [complexify, Complex.ofReal_sub]
    rw [heq, norm_complexify]; exact hη
  have hdom : ∀ w ∈ ball ((B.stateCenter : ℝ) : ℂ) B.stateBound,
      Fin.append (Fin.append (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) (fun _ : Fin 1 => w))
        (complexify η) ∈ B.field.domain := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    exact B.room _ _ _ ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using B.stateSlack_pos⟩ hw hηc
  have hdiff : DifferentiableOn ℂ g (ball ((B.stateCenter : ℝ) : ℂ) B.stateBound) := by
    intro w hw
    have harg : AnalyticAt ℂ (fun w : ℂ => Fin.append (Fin.append
        (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) (fun _ : Fin 1 => w)) (complexify η)) w := by
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun m => ?_) (fun m => ?_) i
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [Fin.append_left]; exact analyticAt_const
        · simp only [Fin.append_left, Fin.append_right]; exact analyticAt_id
      · simp only [Fin.append_right]; exact analyticAt_const
    exact (AnalyticAt.comp (g := B.field.value) (f := fun w : ℂ => Fin.append (Fin.append
        (fun _ : Fin 1 => ((0 : ℝ) : ℂ)) (fun _ : Fin 1 => w)) (complexify η))
        (B.field.analytic _ (hdom w hw)) harg).differentiableAt.differentiableWithinAt
  have hbd : ∀ w ∈ ball ((B.stateCenter : ℝ) : ℂ) B.stateBound, ‖g w‖ ≤ B.field.bound :=
    fun w hw => B.field.bounded _ (hdom w hw)
  have hm : ∀ z : ℝ, |z - B.stateCenter| < B.tubeRadius →
      ((z : ℝ) : ℂ) ∈ ball ((B.stateCenter : ℝ) : ℂ) B.tubeRadius := by
    intro z hz
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hL := lipschitz_on_inner_ball B.tubeRadius_lt hdiff hbd (hm z₁ h₁) (hm z₂ h₂)
  have hre : ∀ z : ℝ, B.field.realValue (baseArgs 0 z η) = (g (z : ℂ)).re := by
    intro z
    show (B.field.value (complexify _)).re = _
    unfold baseArgs
    rw [complexify_append, complexify_append]
    rfl
  rw [hre, hre, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (hL.trans ?_)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The scaled passages as a small scalar field. -/
def flowField : SmallFieldFlow (k + 1) where
  params := {p | ‖unpackη p - B.parameterCenter‖ < B.parameterRadius ∧ |unpackc p| < 2}
  params_open := by
    have h1 : Continuous (fun p : Space (k + 1) => unpackη p) :=
      continuous_pi fun l => continuous_apply _
    have h2 : Continuous (fun p : Space (k + 1) => unpackc p) := continuous_apply _
    exact (isOpen_lt (h1.sub continuous_const).norm continuous_const).inter
      (isOpen_lt h2.abs continuous_const)
  center := B.stateCenter
  radius := B.tubeRadius
  slack := 1
  slack_pos := one_pos
  field := fun w => unpackc w.1 * B.field.realValue (baseArgs 0 w.2.2 (unpackη w.1))
  bound := ⟨2 * B.field.bound, by have := B.field.bound_positive; positivity⟩
  lip := ⟨2 * (4 * B.field.bound / (B.stateBound - B.tubeRadius)), by
    have := B.field.bound_positive; have := B.tubeRadius_lt
    exact mul_nonneg (by norm_num) (div_nonneg (by linarith) (by linarith))⟩
  analytic := by
    intro w hw
    have hz : |w.2.2 - B.stateCenter| < B.stateBound := lt_trans hw.2.2 B.tubeRadius_lt
    have hdom := B.args_domain hw.1.1 hz 0 ⟨le_rfl, zero_le_one⟩
    have hG := bounded_field_real_analytic B.field _ hdom
    have hargs : AnalyticAt ℝ (fun w : Space (k + 1) × ℝ × ℝ =>
        baseArgs 0 w.2.2 (unpackη w.1)) w := by
      refine AnalyticAt.pi fun i => ?_
      refine Fin.addCases (fun m => ?_) (fun l => ?_) i
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
        · simp only [baseArgs, Fin.append_left]; exact analyticAt_const
        · simp only [baseArgs, Fin.append_left, Fin.append_right]
          exact analyticAt_snd.comp analyticAt_snd
      · simp only [baseArgs, Fin.append_right, unpackη]
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) _).analyticAt
          _).comp analyticAt_fst
    have hc : AnalyticAt ℝ (fun w : Space (k + 1) × ℝ × ℝ => unpackc w.1) w :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => ℝ) _).analyticAt
        _).comp analyticAt_fst
    exact hc.mul (AnalyticAt.comp (g := B.field.realValue) hG hargs)
  bounded := by
    intro p hp t _ z hz
    have hz' : |z - B.stateCenter| < B.stateBound := lt_trans hz B.tubeRadius_lt
    have h1 := B.realValue_abs_le (B.args_domain hp.1 hz' 0 ⟨le_rfl, zero_le_one⟩)
    show |unpackc p * B.field.realValue (baseArgs 0 z (unpackη p))| ≤ 2 * B.field.bound
    rw [abs_mul]
    have hB := B.field.bound_positive
    nlinarith [hp.2, abs_nonneg (unpackc p)]
  lipschitz := by
    intro p hp t _ z₁ z₂ h₁ h₂
    have hL := B.lipschitz hp.1 h₁ h₂
    show |unpackc p * B.field.realValue (baseArgs 0 z₁ (unpackη p)) -
      unpackc p * B.field.realValue (baseArgs 0 z₂ (unpackη p))| ≤
        2 * (4 * B.field.bound / (B.stateBound - B.tubeRadius)) * |z₁ - z₂|
    rw [← mul_sub, abs_mul]
    have hK : 0 ≤ 4 * B.field.bound / (B.stateBound - B.tubeRadius) := by
      have := B.field.bound_positive; have := B.tubeRadius_lt
      exact div_nonneg (by linarith) (by linarith)
    have h2 := hp.2
    calc |unpackc p| * |B.field.realValue (baseArgs 0 z₁ (unpackη p)) -
          B.field.realValue (baseArgs 0 z₂ (unpackη p))|
        ≤ 2 * ((4 * B.field.bound / (B.stateBound - B.tubeRadius)) * |z₁ - z₂|) :=
          mul_le_mul h2.le hL (abs_nonneg _) (by norm_num)
      _ = _ := by ring

/-- The base flow: the scaled passage at the time. -/
def flow (w : Space k × ℝ × ℝ) : ℝ := B.flowField.transfer (pack w.1 w.2.1, w.2.2)

/-- The larger domain of the base flow. -/
def largerDomain : Set (Space k × ℝ × ℝ) :=
  {w | ‖w.1 - B.parameterCenter‖ < B.parameterRadius ∧ w.2.1 ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) ∧
    |w.2.2 - B.stateCenter| < B.stateRadius + 2 * B.field.bound}

theorem largerDomain_open : IsOpen B.largerDomain := by
  refine IsOpen.inter (isOpen_lt ((continuous_fst.sub continuous_const).norm) continuous_const) ?_
  refine IsOpen.inter (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)) ?_
  exact isOpen_lt (((continuous_snd.comp continuous_snd).sub continuous_const).abs) continuous_const

theorem pack_inputs {η : Space k} (hη : ‖η - B.parameterCenter‖ < B.parameterRadius) {c z : ℝ}
    (hc : |c| < 2) (hz : |z - B.stateCenter| + 2 * B.field.bound < B.tubeRadius) :
    (pack η c, z) ∈ B.flowField.inputs :=
  ⟨⟨by simpa using hη, by simpa using hc⟩, hz⟩

theorem largerDomain_inputs {w : Space k × ℝ × ℝ} (hw : w ∈ B.largerDomain) {c : ℝ}
    (hc : |c| < 2) : (pack w.1 c, w.2.2) ∈ B.flowField.inputs := by
  refine B.pack_inputs hw.1 hc ?_
  have := hw.2.2
  have := B.field.bound_positive
  linarith [B.tubeRadius_gt]

/-- The zero time scale fixes every state. -/
theorem transfer_zero {η : Space k} {z : ℝ} (h : (pack η 0, z) ∈ B.flowField.inputs) :
    B.flowField.transfer (pack η 0, z) = z := by
  have hu := B.flowField.actual_unique h (fun _ => z) rfl
    (fun t _ _ => by
      show HasDerivAt (fun _ => z) (unpackc (pack η 0) * _) t
      rw [unpackc_pack, zero_mul]
      exact hasDerivAt_const t z) continuousOn_const
  have := hu (right_mem_Icc.mpr zero_le_one)
  exact this.symm

/-- Scaling the normalized time scales the passage. -/
theorem transfer_scale {η : Space k} {c z σ : ℝ} (h : (pack η c, z) ∈ B.flowField.inputs)
    (hσ : σ ∈ Icc (0 : ℝ) 1) (h' : (pack η (σ * c), z) ∈ B.flowField.inputs) :
    B.flowField.transfer (pack η (σ * c), z) = B.flowField.passage (pack η c) z σ := by
  obtain ⟨hs0, hs⟩ := B.flowField.passage_spec h
  set v : ℝ → ℝ := fun s => B.flowField.passage (pack η c) z (σ * s) with hv
  have hvd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt v
      (B.flowField.field (pack η (σ * c), s, v s)) s := by
    intro s hs'
    have hσs : σ * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hσ.1 hs'.1,
      by nlinarith [hσ.1, hσ.2, hs'.1, hs'.2]⟩
    have hd := (hs (σ * s) hσs).1
    have hc : HasDerivAt (fun s : ℝ => σ * s) σ s := by simpa using (hasDerivAt_id s).const_mul σ
    have hcomp : HasDerivAt v (B.flowField.field (pack η c, σ * s,
        B.flowField.passage (pack η c) z (σ * s)) * σ) s := hd.comp s hc
    convert hcomp using 1
    show unpackc (pack η (σ * c)) * _ = unpackc (pack η c) * _ * σ
    simp only [unpackc_pack, unpackη_pack]
    ring
  have hvc : ContinuousOn v (Icc 0 1) := fun s hs' => (hvd s hs').continuousAt.continuousWithinAt
  have hu := B.flowField.actual_unique h' v (by simp [hv, hs0]) (fun s hs' _ => hvd s hs') hvc
  have := hu (right_mem_Icc.mpr zero_le_one)
  simp only [hv, mul_one] at this
  exact this.symm

theorem passage_ratio_hasDerivAt {η : Space k} {c z : ℝ} (hc0 : c ≠ 0)
    (h : (pack η c, z) ∈ B.flowField.inputs) {s : ℝ} (hs : s / c ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => B.flowField.passage (pack η c) z (s / c))
      (B.field.realValue (baseArgs 0 (B.flowField.passage (pack η c) z (s / c)) η)) s := by
  obtain ⟨_, hsp⟩ := B.flowField.passage_spec h
  have hd := (hsp (s / c) hs).1
  have hl : HasDerivAt (fun s : ℝ => s / c) (1 / c) s := by
    simpa using (hasDerivAt_id s).div_const c
  have hcomp : HasDerivAt (fun s => B.flowField.passage (pack η c) z (s / c))
      (B.flowField.field (pack η c, s / c, B.flowField.passage (pack η c) z (s / c)) * (1 / c)) s :=
    hd.comp s hl
  convert hcomp using 1
  show _ = unpackc (pack η c) * B.field.realValue (baseArgs 0 _ (unpackη (pack η c))) * (1 / c)
  simp only [unpackc_pack, unpackη_pack]
  field_simp

/-- The base flow solves the base equation in time. -/
theorem flow_hasDerivAt {w : Space k × ℝ × ℝ} (hw : w ∈ B.largerDomain) :
    HasDerivAt (fun s => B.flow (w.1, s, w.2.2))
      (B.field.realValue (baseArgs w.2.1 (B.flow w) w.1)) w.2.1 := by
  obtain ⟨η, t, z⟩ := w
  simp only at hw ⊢
  have hin : ∀ c : ℝ, |c| < 2 → (pack η c, z) ∈ B.flowField.inputs := fun c hc =>
    B.largerDomain_inputs (w := (η, t, z)) hw hc
  have hp : (7 / 4 : ℝ) ≠ 0 := by norm_num
  have hm : (-(7 / 4) : ℝ) ≠ 0 := by norm_num
  have hP := hin (7 / 4) (by norm_num [abs_of_pos])
  have hM := hin (-(7 / 4)) (by rw [abs_neg]; norm_num [abs_of_pos])
  have eqR : ∀ s ∈ Icc (0 : ℝ) (7 / 4),
      B.flow (η, s, z) = B.flowField.passage (pack η (7 / 4)) z (s / (7 / 4)) := by
    intro s hs
    have hσ : s / (7 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by
      rw [div_le_one (by norm_num)]; exact hs.2⟩
    have hs2 : |s / (7 / 4) * (7 / 4)| < 2 := by
      rw [div_mul_cancel₀ _ hp, abs_of_nonneg hs.1]; linarith [hs.2]
    have := B.transfer_scale hP hσ (hin _ hs2)
    rw [div_mul_cancel₀ _ hp] at this
    exact this
  have eqL : ∀ s ∈ Icc (-(7 / 4) : ℝ) 0,
      B.flow (η, s, z) = B.flowField.passage (pack η (-(7 / 4))) z (s / (-(7 / 4))) := by
    intro s hs
    have hσ : s / (-(7 / 4)) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg_of_nonpos hs.2 (by norm_num), by
      rw [div_le_one_of_neg (by norm_num)]; exact hs.1⟩
    have hs2 : |s / (-(7 / 4)) * (-(7 / 4))| < 2 := by
      rw [div_mul_cancel₀ _ hm, abs_of_nonpos hs.2]; linarith [hs.1]
    have := B.transfer_scale hM hσ (hin _ hs2)
    rw [div_mul_cancel₀ _ hm] at this
    exact this
  have hval : ∀ s, B.field.realValue (baseArgs 0 (B.flow (η, s, z)) η) =
      B.field.realValue (baseArgs t (B.flow (η, s, z)) η) := fun s => B.autonomous _ _ _ _
  have ht := hw.2.1
  rcases lt_trichotomy t 0 with hneg | h0 | hpos
  · have hσ : t / (-(7 / 4)) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg_of_nonpos hneg.le (by norm_num), by
      rw [div_le_one_of_neg (by norm_num)]; linarith [ht.1]⟩
    have hd := B.passage_ratio_hasDerivAt hm hM hσ
    have hev : (fun s => B.flowField.passage (pack η (-(7 / 4))) z (s / (-(7 / 4)))) =ᶠ[𝓝 t]
        fun s => B.flow (η, s, z) := by
      filter_upwards [Ioo_mem_nhds (show (-(7 / 4) : ℝ) < t by linarith [ht.1]) hneg] with s hs
      exact (eqL s ⟨hs.1.le, hs.2.le⟩).symm
    have := hd.congr_of_eventuallyEq hev.symm
    rw [← eqL t ⟨by linarith [ht.1], hneg.le⟩, hval] at this
    exact this
  · subst h0
    have hσR : (0 : ℝ) / (7 / 4) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hσL : (0 : ℝ) / (-(7 / 4)) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hdR := (B.passage_ratio_hasDerivAt hp hP hσR).hasDerivWithinAt (s := Ici 0)
    have hdL := (B.passage_ratio_hasDerivAt hm hM hσL).hasDerivWithinAt (s := Iic 0)
    rw [← eqR 0 ⟨le_rfl, by norm_num⟩] at hdR
    rw [← eqL 0 ⟨by norm_num, le_rfl⟩] at hdL
    have hR : HasDerivWithinAt (fun s => B.flow (η, s, z))
        (B.field.realValue (baseArgs 0 (B.flow (η, 0, z)) η)) (Ici 0) 0 := by
      refine hdR.congr_of_eventuallyEq ?_ (eqR 0 ⟨le_rfl, by norm_num⟩)
      filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 7 / 4 by norm_num)] with s hs
      exact eqR s hs
    have hL : HasDerivWithinAt (fun s => B.flow (η, s, z))
        (B.field.realValue (baseArgs 0 (B.flow (η, 0, z)) η)) (Iic 0) 0 := by
      refine hdL.congr_of_eventuallyEq ?_ (eqL 0 ⟨by norm_num, le_rfl⟩)
      filter_upwards [Icc_mem_nhdsLE (show (-(7 / 4) : ℝ) < 0 by norm_num)] with s hs
      exact eqL s hs
    have hU := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hU
    exact hU
  · have hσ : t / (7 / 4) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [div_le_one (by norm_num)]; linarith [ht.2]⟩
    have hd := B.passage_ratio_hasDerivAt hp hP hσ
    have hev : (fun s => B.flowField.passage (pack η (7 / 4)) z (s / (7 / 4))) =ᶠ[𝓝 t]
        fun s => B.flow (η, s, z) := by
      filter_upwards [Ioo_mem_nhds hpos (show t < 7 / 4 by linarith [ht.2])] with s hs
      exact (eqR s ⟨hs.1.le, hs.2.le⟩).symm
    have := hd.congr_of_eventuallyEq hev.symm
    rw [← eqR t ⟨hpos.le, by linarith [ht.2]⟩, hval] at this
    exact this

/-- The reversed time scale returns the transfer to the input. -/
theorem transfer_neg {η : Space k} {c z : ℝ} (h : (pack η c, z) ∈ B.flowField.inputs)
    (h' : (pack η (-c), B.flowField.transfer (pack η c, z)) ∈ B.flowField.inputs) :
    B.flowField.transfer (pack η (-c), B.flowField.transfer (pack η c, z)) = z := by
  obtain ⟨hs0, hs⟩ := B.flowField.passage_spec h
  set y : ℝ → ℝ := fun s => B.flowField.passage (pack η c) z (1 - s) with hy
  have hy0 : y 0 = B.flowField.transfer (pack η c, z) := by simp only [hy, sub_zero]; rfl
  have hyd : ∀ t ∈ Icc (0 : ℝ) 1, |y t - B.flowField.center| < B.flowField.radius →
      HasDerivAt y (B.flowField.field (pack η (-c), t, y t)) t := by
    intro t ht _
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd := (hs (1 - t) ht').1
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub 1
    have hcomp : HasDerivAt y (B.flowField.field (pack η c, 1 - t,
        B.flowField.passage (pack η c) z (1 - t)) * -1) t := hd.comp t hc
    convert hcomp using 1
    show unpackc (pack η (-c)) * _ = unpackc (pack η c) * _ * -1
    simp only [unpackc_pack, unpackη_pack]
    ring
  have hyc : ContinuousOn y (Icc 0 1) := by
    intro t ht
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ((hs (1 - t) ht').1.continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hu := B.flowField.actual_unique h' y hy0 hyd hyc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  simp only [hy, sub_self] at h1
  rw [hs0] at h1
  exact h1.symm

theorem flow_analytic : AnalyticOnNhd ℝ B.flow B.largerDomain := by
  intro w hw
  have hin := B.largerDomain_inputs hw (c := w.2.1)
    (by rw [abs_lt]; constructor <;> linarith [hw.2.1.1, hw.2.1.2])
  have hT := B.flowField.transfer_analytic _ hin
  have hl : AnalyticAt ℝ (fun w : Space k × ℝ × ℝ => (pack w.1 w.2.1, w.2.2)) w := by
    refine AnalyticAt.prod ?_ (analyticAt_snd.comp analyticAt_snd)
    refine AnalyticAt.pi fun i => ?_
    refine Fin.addCases (fun l => ?_) (fun m => ?_) i
    · simp only [pack, Fin.append_left]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) l).analyticAt _).comp
        analyticAt_fst
    · simp only [pack, Fin.append_right]
      exact analyticAt_fst.comp analyticAt_snd
  exact AnalyticAt.comp (g := B.flowField.transfer) hT hl

/-- The base flow is regular in the initial state. -/
theorem flow_regular {w : Space k × ℝ × ℝ} (hw : w ∈ B.largerDomain) :
    deriv (fun v => B.flow (w.1, w.2.1, v)) w.2.2 ≠ 0 := by
  obtain ⟨η, t, z⟩ := w
  simp only at hw ⊢
  have ht : |t| < 3 / 2 := by rw [abs_lt]; exact ⟨hw.2.1.1, hw.2.1.2⟩
  have h := B.largerDomain_inputs (w := (η, t, z)) hw (c := t) (by linarith)
  have hdisp := ((B.flowField.passage_spec h).2 1 ⟨zero_le_one, le_rfl⟩).2
  have hB := B.field.bound_positive
  have hgt := B.tubeRadius_gt
  have h' : (pack η (-t), B.flowField.transfer (pack η t, z)) ∈ B.flowField.inputs := by
    refine B.pack_inputs hw.1 (by rw [abs_neg]; linarith) ?_
    have h1 : |B.flowField.transfer (pack η t, z) - z| ≤ 2 * B.field.bound := hdisp
    have h2 := hw.2.2
    calc |B.flowField.transfer (pack η t, z) - B.stateCenter| + 2 * B.field.bound
        ≤ |B.flowField.transfer (pack η t, z) - z| + |z - B.stateCenter| + 2 * B.field.bound := by
          linarith [abs_sub_le (B.flowField.transfer (pack η t, z)) z B.stateCenter]
      _ < B.tubeRadius := by linarith
  have hT1 : AnalyticAt ℝ (fun v => B.flowField.transfer (pack η t, v)) z :=
    AnalyticAt.comp (g := B.flowField.transfer) (B.flowField.transfer_analytic _ h)
      (analyticAt_const.prod analyticAt_id)
  have hT2 : AnalyticAt ℝ (fun v => B.flowField.transfer (pack η (-t), v))
      (B.flowField.transfer (pack η t, z)) :=
    AnalyticAt.comp (g := B.flowField.transfer) (B.flowField.transfer_analytic _ h')
      (analyticAt_const.prod analyticAt_id)
  have hev : ∀ᶠ v in 𝓝 z, B.flowField.transfer (pack η (-t), B.flowField.transfer (pack η t, v)) = v := by
    have hA : ∀ᶠ v in 𝓝 z, (pack η t, v) ∈ B.flowField.inputs :=
      ((continuous_const.prodMk continuous_id).continuousAt (x := z)).preimage_mem_nhds
        (B.flowField.inputs_open.mem_nhds h)
    have hBv : ∀ᶠ v in 𝓝 z, (pack η (-t), B.flowField.transfer (pack η t, v)) ∈ B.flowField.inputs :=
      (continuousAt_const.prodMk hT1.continuousAt).preimage_mem_nhds
        (B.flowField.inputs_open.mem_nhds h')
    filter_upwards [hA, hBv] with v hv hv'
    exact B.transfer_neg hv hv'
  intro h0
  change deriv (fun v => B.flowField.transfer (pack η t, v)) z = 0 at h0
  have hcomp := hT2.differentiableAt.hasDerivAt.comp z hT1.differentiableAt.hasDerivAt
  have hid : HasDerivAt (fun v => B.flowField.transfer (pack η (-t), B.flowField.transfer (pack η t, v)))
      1 z := (hasDerivAt_id z).congr_of_eventuallyEq hev
  have := hcomp.unique hid
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- The regular base flow of an autonomous small base field. -/
def toRegularBaseFlow : RegularBaseFlow k where
  stateCenter := B.stateCenter
  stateRadius := B.stateRadius
  stateRadius_positive := B.stateRadius_pos
  parameterCenter := B.parameterCenter
  parameterRadius := B.parameterRadius
  parameterRadius_positive := B.parameterRadius_pos
  stateBound := B.stateBound
  stateBound_positive := by linarith [B.small, B.stateRadius_pos, B.stateSlack_pos,
    B.field.bound_positive]
  stateSlack := B.stateSlack
  stateSlack_positive := B.stateSlack_pos
  field := B.field
  field_room := B.room
  flow := B.flow
  largerDomain := B.largerDomain
  larger_open := B.largerDomain_open
  flow_analytic := B.flow_analytic
  room := fun η z t hη hz ht => ⟨hη, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    by have := B.field.bound_positive; linarith⟩
  trajectory_room := by
    intro η z t hw
    have hin := B.largerDomain_inputs (w := (η, t, z)) hw (c := t)
      (by rw [abs_lt]; constructor <;> linarith [hw.2.1.1, hw.2.1.2])
    have hdisp : |B.flowField.transfer (pack η t, z) - z| ≤ 2 * B.field.bound :=
      ((B.flowField.passage_spec hin).2 1 ⟨zero_le_one, le_rfl⟩).2
    have h2 : |z - B.stateCenter| < B.stateRadius + 2 * B.field.bound := hw.2.2
    have hs := B.small
    have hb := B.field.bound_positive
    show |B.flowField.transfer (pack η t, z) - B.stateCenter| + B.stateSlack < B.stateBound
    linarith [abs_sub_le (B.flowField.transfer (pack η t, z)) z B.stateCenter]
  initial := fun η z hw => B.transfer_zero (B.largerDomain_inputs (w := (η, 0, z)) hw
    (by norm_num))
  solution := fun η z t hw => B.flow_hasDerivAt (w := (η, t, z)) hw
  regular := fun η z t hw => B.flow_regular (w := (η, t, z)) hw

#print axioms toRegularBaseFlow

end AutoBaseData

end Hilbert16.BoxKernels
