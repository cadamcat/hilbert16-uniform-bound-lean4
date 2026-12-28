import Hilbert16.AdditiveA.Pending.TransformCurve
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Admission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MultiplicativeProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.PhysicalFlow
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.Recenter
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SlowScale
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # The actual central source is the original physical transfer

Exact signed profile identities identify the independent central field.
Uniqueness in the retained source room then identifies the whole transfer.
Source: 06-additive.tex:146–168; 10-terminal.tex:890–945,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- The independent central clock order gives ordered original action cuts. -/
theorem multiplicative_cut_order (q Q δ c : ℝ) (hq : 0 ≤ q)
    (hδ : |δ| ≤ 1 / 4) (hc : 1 < c) (hclock : c * q ≤ Q / c) :
    0 ≤ multiplicativeLeftCut q δ c ∧
      multiplicativeLeftCut q δ c ≤ multiplicativeRightCut q Q δ c := by
  constructor
  · exact (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hc).le) hq).trans
      (multiplicative_left_cut_lower q δ c hq hδ hc)
  · have hgap := multiplicative_cut_gap q Q δ c
    linarith only [hgap, hclock]

/-- The central source formula is the same original physical equation,
including all original signed slow and fast profiles. -/
theorem multiplicative_physical_formula {x : Space a} (hx : x ∈ K.domain)
    (c : ℝ) (hc : 1 < c) (hclock : c * (C.layout x).1 ≤ (C.layout x).2.1 / c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
    let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
    let (q, Q, δ, χ, e, d, _, η) := C.layout x
    let v := actionPhysicalPoint C x s r t
    addBFormula S (multiplicativeArgument C c x) t z =
      (additiveBActionPoint C x r - additiveBActionPoint C x s) *
        S.field.realValue (Fin.append (Fin.append (Fin.append
          (Fin.append (slowProfiles S.slow q Q v χ)
            (additiveLeftProfiles S.left S.leftPower q δ v e))
              (additiveRightProfiles S.right S.rightPower q Q δ v d))
                (fun _ : Fin 1 => z)) η) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hcpos : 0 < c := zero_lt_one.trans hc
  have hQ : 0 < (C.layout x).2.1 := by
    have hh := (lt_div_iff₀ hm.1).mp hm.2.2
    linarith only [hh, hm.1]
  have ho := multiplicative_cut_order _ _ _ c hm.1.le hm.2.1.le hc hclock
  have hv := action_physical_point_mem C hx ho.1 ho.2 ht
  have hvpos : 0 < actionPhysicalPoint C x
      (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c)
      (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) t := by
    rw [multiplicative_left_point C hx c hc] at hv
    exact (mul_pos hcpos hm.1).trans_le hv.1
  have hpoint : c * (C.layout x).1 + t *
      (additiveBActionPoint C x (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1
        (C.layout x).2.2.1 c) - c * (C.layout x).1) =
      actionPhysicalPoint C x (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c)
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) t := by
    simp only [actionPhysicalPoint, multiplicative_left_point C hx c hc]
  dsimp only
  simp only [addBFormula_eq, addBArg, addBSlow, addBLeft, addBRight, addBW]
  rw [multiplicative_canonical_endpoint C hx c hc hclock]
  simp only [addBInner, addBOuter, addBDelta, addBChi, addBLeftAmp, addBRightAmp, addBParam,
    ← additiveLayout_clock, ← additiveLayout_outer, ← additiveLayout_action,
    ← additiveLayout_slow, ← additiveLayout_left, ← additiveLayout_right, ← additiveLayout_param,
    multiplicativeArgument, ContinuousLinearEquiv.apply_symm_apply]
  rw [hpoint, multiplicative_slow_reanchor _ _ _ _ _ _ hm.1 hQ hcpos hvpos,
    multiplicative_left_reanchor _ _ _ _ _ _ _ hm.1 hcpos hvpos,
    multiplicative_right_reanchor _ _ _ _ _ _ _ _ hm.1 hQ hcpos hvpos,
    multiplicative_left_point C hx c hc]

/-- Admission and the original state tube identify the actual retained
source transfer with the original right-cut state. -/
theorem multiplicative_source_transfer {x : Space a} (hx : x ∈ K.domain)
    (w : ℝ) (η : Space S.ordinaryDimension)
    (hw : |w - S.stateCenter| < S.stateRadius)
    (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (Q : LargeInnerResidualSourceKernel (recenterResidualSpec S w η hw hη)) (c : ℝ) (hc : 1 < c)
    (had : multiplicativeArgument (S := S) C c x ∈ Q.kernel.domain)
    (hend : multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c ≤
      additiveBActionLength C x)
    (htube : ∀ u ∈ Icc (multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c)
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c),
      |additiveBActionState C x u - w| < (recenterResidualSpec S w η hw hη).stateRadius) :
    Q.kernel.transfer (multiplicativeArgument (S := S) C c x) =
      additiveBActionState C x
        (multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c) := by
  have hm := additiveB_admitted_action_ratio C hx
  have hbox := had
  rw [Q.domain_eq] at hbox
  change multiplicativeArgument (S := S) C c x ∈ admitBox S.slow.count S.left.count
    S.right.count S.ordinaryDimension Q.room.thr Q.room.amp Q.room.inRad Q.room.pSlack w η at hbox
  have hguard := ((multiplicativeArgument_mem_admitBox C c x Q.room.thr Q.room.amp
    Q.room.inRad Q.room.pSlack w η).mp hbox).2.1
  have hclock : c * (C.layout x).1 ≤ (C.layout x).2.1 / c := by
    have hq := mul_pos (zero_lt_one.trans hc) hm.1
    linarith only [hguard, hq]
  have ho := multiplicative_cut_order _ _ _ c hm.1.le hm.2.1.le hc hclock
  let s := multiplicativeLeftCut (C.layout x).1 (C.layout x).2.2.1 c
  let r := multiplicativeRightCut (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 c
  have heq := Q.transfer_eq (multiplicativeArgument (S := S) C c x) had
    (actionPhysicalState C x s r) ?_ ?_ ?_
  · exact heq.trans (actionPhysicalState_one C x s r)
  · rw [actionPhysicalState_zero]
    change additiveBActionState C x s = addBState S (multiplicativeArgument C c x)
    simp only [addBState, ← additiveLayout_state, multiplicativeArgument,
      ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · intro t ht
    have hd := action_physical_derivative C hx ho.1 ho.2 hend ht
    have hf := multiplicative_physical_formula C hx c hc hclock ht
      (actionPhysicalState C x s r t)
    change HasDerivAt (actionPhysicalState C x s r)
      (addBFormula S (multiplicativeArgument C c x) t (actionPhysicalState C x s r t)) t
    rcases hl : C.layout x with ⟨q, Q₀, δ, χ, e, d, z, η₀⟩
    simp only [hl] at hd hf
    rw [hf]
    simpa only [s, r, hl] using hd
  · intro t ht
    obtain ⟨u, hu, he⟩ := action_physical_state_as_action C hx ho.1 ho.2 ht
    change |actionPhysicalState C x s r t - w| < _
    rw [he]
    exact htube u hu

end Hilbert16.RawPackets.AdditiveBActionNormalization
