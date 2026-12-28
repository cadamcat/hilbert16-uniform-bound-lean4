import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Original action coordinates inside the multiplicative source

The source action inverse is the original inverse with translated action
origin. All signed profiles agree before comparing either solution.
Source: 06-additive.tex:129–168; 10-terminal.tex:530–555,890–945.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
  (w : ℝ) (η : Space S.ordinaryDimension)
  (hw : |w - S.stateCenter| < S.stateRadius)
  (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
  (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)

/-- The retained source layout is the complete multiplicative tuple. -/
theorem multiplicative_source_layout (x : Space a) :
    Q.certificate.layout (multiplicativeArgument (S := S) C c x) =
      (c * (C.layout x).1, (C.layout x).2.1 / c, (C.layout x).2.2.1 / c,
        multiplicativeSlow S.slow c (C.layout x).2.2.2.1,
        multiplicativeLeft S.left S.leftPower (C.layout x).1 (C.layout x).2.2.1 c
          (C.layout x).2.2.2.2.1,
        multiplicativeRight S.right S.rightPower (C.layout x).1 (C.layout x).2.1
          (C.layout x).2.2.1 c (C.layout x).2.2.2.2.2.1,
        additiveBActionState C x (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c),
        (C.layout x).2.2.2.2.2.2.2) := by
  rw [Q.layout_eq]
  exact (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).apply_symm_apply _

include hc in
/-- The action inverse agrees at every nonnegative source action time. -/
theorem multiplicative_source_action_point {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : 0 ≤ u) :
    additiveBActionPoint Q.certificate (multiplicativeArgument (S := S) C c x) u =
      additiveBActionPoint C x
        (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c + u) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hs : 0 ≤ multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hc).le) hm.1.le).trans
      (multiplicative_left_cut_lower _ _ c hm.1.le hm.2.1.le hc)
  have hf := action_point_fraction C hx hs hu zero_le_one
  dsimp only at hf
  simp only [mul_one, multiplicative_left_point C hx c hc,
    mul_div_cancel_right₀ c hm.1.ne'] at hf
  conv_lhs =>
    unfold additiveBActionPoint
    rw [multiplicative_source_layout C w η hw hη Q c]
  exact hf.symm

/-- The source action length is precisely the difference of original cuts. -/
theorem multiplicative_source_action_length (x : Space a) :
    additiveBActionLength Q.certificate (multiplicativeArgument (S := S) C c x) =
      multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c -
        multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c := by
  unfold additiveBActionLength
  rw [multiplicative_source_layout C w η hw hη Q c]
  exact (multiplicative_cut_gap _ _ _ _).symm

include hc in
/-- Every signed profile is retained at the same original physical point. -/
theorem multiplicative_source_action_profiles {x : Space a} (hx : x ∈ K.domain)
    {u : ℝ} (hu : 0 ≤ u) :
    let y := multiplicativeArgument (S := S) C c x
    let (q', Q', δ', χ', e', d', _, _) := Q.certificate.layout y
    let v' := additiveBActionPoint Q.certificate y u
    let (q, Q₀, δ, χ, e, d, _, _) := C.layout x
    let v := additiveBActionPoint C x
      (multiplicativeLeftCut q δ c + u)
    slowProfiles S.slow q' Q' v' χ' = slowProfiles S.slow q Q₀ v χ ∧
      additiveLeftProfiles S.left S.leftPower q' δ' v' e' =
        additiveLeftProfiles S.left S.leftPower q δ v e ∧
      additiveRightProfiles S.right S.rightPower q' Q' δ' v' d' =
        additiveRightProfiles S.right S.rightPower q Q₀ δ v d := by
  have hm := additiveB_admitted_action_ratio C hx
  have hQ : 0 < (C.layout x).2.1 := by
    have hh := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hh, hm.1]
  have hs : 0 ≤ multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c :=
    (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hc).le) hm.1.le).trans
      (multiplicative_left_cut_lower _ _ c hm.1.le hm.2.1.le hc)
  have hv := action_point_positive C hx (add_nonneg hs hu)
  dsimp only
  rw [multiplicative_source_action_point C w η hw hη Q c hc hx hu]
  rw [multiplicative_source_layout C w η hw hη Q c]
  exact ⟨multiplicative_slow_reanchor _ _ _ _ _ _ hm.1 hQ (zero_lt_one.trans hc) hv,
    multiplicative_left_reanchor _ _ _ _ _ _ _ hm.1 (zero_lt_one.trans hc) hv,
    multiplicative_right_reanchor _ _ _ _ _ _ _ _ hm.1 hQ (zero_lt_one.trans hc) hv⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
