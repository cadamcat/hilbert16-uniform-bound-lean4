import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
/-! # Original additive segments in canonical independent arguments

The canonical tuple reanchors the same physical passage at a chosen
original action point. Its profiles and its physical endpoint are exact.
Source: 06-additive.tex:62–86; 10-terminal.tex:530–555,890–945;
11-counting.tex:734–767.
-/

noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

/-- Physical action points retain the order of their original action
coordinates, for either sign of the old logarithmic correction. -/
theorem original_action_point_mono {x : Space a} (hx : x ∈ K.domain)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    additiveBActionPoint C x s ≤ additiveBActionPoint C x u := by
  have hm := additiveB_admitted_action_ratio C hx
  have hγ : |(C.layout x).2.2.1 * (C.layout x).1| ≤ (C.layout x).1 / 2 := by
    rw [abs_mul, abs_of_pos hm.1]
    nlinarith only [hm.1, hm.2.1]
  have hmono := strictMonoOn_additiveAction _ _ hm.1 hγ
  have h₀ := additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs
  have h₁ := additiveB_action_point_spec _ _ u hm.1 hm.2.1 (hs.trans hsu)
  change (C.layout x).1 ≤ additiveBActionPoint C x s ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x s) = (C.layout x).1 + s at h₀
  change (C.layout x).1 ≤ additiveBActionPoint C x u ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x u) = (C.layout x).1 + u at h₁
  by_contra hh
  have he := hmono h₁.1 h₀.1 (lt_of_not_ge hh)
  change action _ _ (additiveBActionPoint C x u) < action _ _ (additiveBActionPoint C x s) at he
  rw [h₀.2, h₁.2] at he
  linarith only [he, hsu]

/-- The exact independent additive arguments of an original segment. -/
def reanchoredLayout (x : Space a) (s h : ℝ) :
    AdditiveBArguments S.slow.count S.left.count S.right.count S.ordinaryDimension :=
  let (q, Q, δ, χ, e, d, _, η) := C.layout x
  let v := additiveBActionPoint C x s
  let R := v + h
  (v, R, δ * q / v, reanchoredSlow S.slow q Q v R χ,
    additiveLeftProfiles S.left S.leftPower q δ v e,
    reanchoredRight S.right S.rightPower q Q δ v R d,
    additiveBActionState C x s, η)

def reanchoredPoint (x : Space a) (s h : ℝ) : Space (bDim S) :=
  (additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension).symm
    (reanchoredLayout C x s h)

theorem reanchoredPoint_layout (x : Space a) (s h : ℝ) :
    additiveLayout S.slow.count S.left.count S.right.count S.ordinaryDimension
      (reanchoredPoint C x s h) = reanchoredLayout C x s h :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- The reanchored action sends the original final physical point to the
new outer action clock, with no endpoint approximation. -/
theorem reanchored_segment_endpoint {x : Space a} (hx : x ∈ K.domain)
    {s h : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) :
    action (additiveBActionPoint C x s)
        ((C.layout x).2.2.1 * (C.layout x).1 / additiveBActionPoint C x s)
        (additiveBActionPoint C x (s + h)) = additiveBActionPoint C x s + h := by
  have hm := additiveB_admitted_action_ratio C hx
  have h₀ := additiveB_action_point_spec _ _ s hm.1 hm.2.1 hs
  have h₁ := additiveB_action_point_spec _ _ (s + h) hm.1 hm.2.1 (add_nonneg hs hh)
  change (C.layout x).1 ≤ additiveBActionPoint C x s ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x s) = (C.layout x).1 + s at h₀
  change (C.layout x).1 ≤ additiveBActionPoint C x (s + h) ∧
    action (C.layout x).1 (C.layout x).2.2.1 (additiveBActionPoint C x (s + h)) = (C.layout x).1 + (s + h) at h₁
  rw [reanchored_action _ _ _ _ hm.1 (action_point_positive C hx hs)
    (action_point_positive C hx (add_nonneg hs hh)), h₀.2, h₁.2]
  ring

/-- Every signed original source profile agrees with its reanchored
counterpart at every positive physical point. -/
theorem reanchored_profiles {x : Space a} (hx : x ∈ K.domain) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (w : ℝ) (hw : 0 < w) :
    let (q, Q, δ, χ, e, d, _, _) := C.layout x
    let (v, R, δ', χ', e', d', _, _) := reanchoredLayout C x s h
    slowProfiles S.slow v R w χ' = slowProfiles S.slow q Q w χ ∧
      additiveLeftProfiles S.left S.leftPower v δ' w e' =
        additiveLeftProfiles S.left S.leftPower q δ w e ∧
      additiveRightProfiles S.right S.rightPower v R δ' w d' =
        additiveRightProfiles S.right S.rightPower q Q δ w d := by
  have hq := (additiveB_admitted_action_ratio C hx).1
  have hQ : 0 < (C.layout x).2.1 := by
    have had := ((C.admitted _).mp hx).2.1
    change 4 * (C.layout x).1 < (C.layout x).2.1 at had
    linarith only [had, hq]
  have hv := action_point_positive C hx hs
  have hR : 0 < additiveBActionPoint C x s + h := add_pos_of_pos_of_nonneg hv hh
  rcases hl : C.layout x with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hq hQ ⊢
  simp only [reanchoredLayout, hl]
  exact ⟨slowProfiles_reanchored S.slow q Q _ _ w χ hq hQ hv hR hw,
    additiveLeftProfiles_reanchored S.left S.leftPower q δ _ w e hq hv hw,
    additiveRightProfiles_reanchored S.right S.rightPower q Q δ _ _ w d hq hQ hv hR hw⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
