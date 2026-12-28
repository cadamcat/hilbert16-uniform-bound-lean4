import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # The full explicit additive field on a physical subinterval -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

def additiveASegmentFieldArgument (S : AdditiveASpec) (q Q : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (lo hi : ℝ) (w : ℝ × ℝ) :=
  Fin.append (Fin.append (slowProfiles S.slow q Q (additiveASegmentPoint S lo hi w.1) χ)
    (fun _ : Fin 1 => w.2)) η

def additiveASegmentFieldDomain (S : AdditiveASpec) (q Q : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (lo hi : ℝ) : Set (ℝ × ℝ) :=
  {w | 0 < additiveASegmentPoint S lo hi w.1 ∧
    complexify (additiveASegmentFieldArgument S q Q χ η lo hi w) ∈ S.field.domain}

def additiveASegmentField (S : AdditiveASpec) (q Q δ : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (lo hi : ℝ) (w : ℝ × ℝ) : ℝ :=
  (-S.sign) * (hi - lo) *
    (S.sign * (1 + δ * q / additiveASegmentPoint S lo hi w.1) * w.2 +
      S.field.realValue (additiveASegmentFieldArgument S q Q χ η lo hi w) /
        additiveASegmentPoint S lo hi w.1)

theorem additiveASegmentPoint_analytic (S : AdditiveASpec) (lo hi : ℝ) (w : ℝ × ℝ) :
    AnalyticAt ℝ (fun u : ℝ × ℝ => additiveASegmentPoint S lo hi u.1) w := by
  unfold additiveASegmentPoint
  split_ifs
  · exact analyticAt_const.add (analyticAt_fst.mul analyticAt_const)
  · exact analyticAt_const.sub (analyticAt_fst.mul analyticAt_const)

theorem additiveASegmentFieldArgument_analytic (S : AdditiveASpec) (q Q : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (lo hi : ℝ)
    (hq : 0 < q) (hQ : 0 < Q) (w : ℝ × ℝ) (hw : 0 < additiveASegmentPoint S lo hi w.1) :
    AnalyticAt ℝ (additiveASegmentFieldArgument S q Q χ η lo hi) w := by
  have hu := additiveASegmentPoint_analytic S lo hi w
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [additiveASegmentFieldArgument, Fin.append_left, slowProfiles]
      split_ifs
      · exact analyticAt_const.mul
          (analyticAt_positive_rpow _ w _ (hu.div analyticAt_const hq.ne') (div_pos hw hq))
      · exact analyticAt_const.mul
          (analyticAt_positive_rpow _ w _ (hu.div analyticAt_const hQ.ne') (div_pos hw hQ))
    · simp only [additiveASegmentFieldArgument, Fin.append_left, Fin.append_right]
      exact analyticAt_snd
  · simp only [additiveASegmentFieldArgument, Fin.append_right]
    exact analyticAt_const

/-- The full field is analytic at arbitrary admitted states of its
original forcing source, beyond the normalized source's small state box.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem additiveASegmentField_analytic (S : AdditiveASpec) (q Q δ : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (lo hi : ℝ)
    (hq : 0 < q) (hQ : 0 < Q) :
    AnalyticOnNhd ℝ (additiveASegmentField S q Q δ χ η lo hi)
      (additiveASegmentFieldDomain S q Q χ η lo hi) := by
  intro w hw
  have hu := additiveASegmentPoint_analytic S lo hi w
  have hg := (bounded_field_real_analytic S.field _ hw.2).comp
    (additiveASegmentFieldArgument_analytic S q Q χ η lo hi hq hQ w hw.1)
  exact analyticAt_const.mul
    (((analyticAt_const.mul (analyticAt_const.add (analyticAt_const.div hu hw.1.ne'))).mul
      analyticAt_snd).add (hg.div hu hw.1.ne'))

/-- The actual old state restricted to a physical subinterval solves the
full explicit field in the damped orientation. -/
theorem additiveA_original_segment_derivative {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) {x : Space a} (hx : x ∈ K.domain) (lo hi : ℝ)
    (hqlo : (C.layout x).1 ≤ lo) (hlohi : lo ≤ hi) (hhip : hi ≤ C.outerEndpoint x)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s => additiveAPhysicalState C x (additiveASegmentPoint S lo hi s))
      (additiveASegmentField S (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1
        (C.layout x).2.2.2.1 (C.layout x).2.2.2.2.2 lo hi
        (t, additiveAPhysicalState C x (additiveASegmentPoint S lo hi t))) t := by
  have hp := additiveASegmentPoint_mem S lo hi hlohi ht
  have hw : additiveASegmentPoint S lo hi t ∈ Icc (C.layout x).1 (C.outerEndpoint x) :=
    ⟨hqlo.trans hp.1, hp.2.trans hhip⟩
  have hd := (additiveAPhysicalState_derivative C hx hw).comp t
    (additiveASegmentPoint_derivative S lo hi t)
  apply hd.congr_deriv
  dsimp only [additiveASegmentField, additiveASegmentFieldArgument, additiveAPhysicalForcing]
  ring

/-- The original profile tube admits every state in the full analytic
state disk at any physical point, independently of a normalized input cap. -/
theorem additiveA_original_physical_argument_mem {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    {x : Space a} (hx : x ∈ K.domain) {w : ℝ}
    (hw : w ∈ Icc (C.layout x).1 (C.outerEndpoint x)) (z : ℝ) (hz : |z| < S.stateRadius) :
    complexify (Fin.append (Fin.append
      (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1)
      (fun _ : Fin 1 => z)) (C.layout x).2.2.2.2.2) ∈ S.field.domain := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working
  have hd : 0 < C.outerEndpoint x - (C.layout x).1 := sub_pos.mpr (C.endpoint x hx).1
  let u := (w - (C.layout x).1) / (C.outerEndpoint x - (C.layout x).1)
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hw.1) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right hw.2 _)⟩
  have hp := (hb x hx u hu).1
  have heq : (C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1) = w := by
    dsimp only [u]
    rw [div_mul_cancel₀ _ hd.ne']
    ring
  change ‖slowProfiles S.slow (C.layout x).1 (C.layout x).2.1
    ((C.layout x).1 + u * (C.outerEndpoint x - (C.layout x).1)) (C.layout x).2.2.2.1‖ ≤ ρ at hp
  rw [heq] at hp
  have hmem := S.larger_room
    (complexify (slowProfiles S.slow (C.layout x).1 (C.layout x).2.1 w (C.layout x).2.2.2.1))
    (z : ℂ) (complexify (C.layout x).2.2.2.2.2)
    (by rw [Hilbert16.TerminalModels.norm_complexify]; exact hp.trans_lt hρS)
    (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hz)
    (by rw [Hilbert16.TerminalModels.norm_complexify_sub];
        exact ((C.admitted x).mp hx).2.2.2.2.2.trans C.parameterSlack_small)
  have hstate : complexify (fun _ : Fin 1 => z) = (fun _ : Fin 1 => (z : ℂ)) := rfl
  simpa only [Hilbert16.TerminalAnnuli.complexify_append, hstate] using hmem

end Hilbert16.RawPackets
