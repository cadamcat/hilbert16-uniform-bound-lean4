import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.PowerAnnuli.ClockPowerChange
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
import Hilbert16.TerminalAnnuli.SwapData
/-!
# A factor room around a whole ball of ordinary values

Annulus data keep factor rooms only around the realized ordinary blocks. A
terminal box needs one complex ball containing all realized factor
arguments, so the near-root band of the power-swap annulus needs a room of
the factor around a whole ball of ordinary values containing every realized
ordinary block. An annulus form has such a room (its larger factor ball).
Exchanging clock and state inverts the factor, which keeps such a room only
where the factor stays near one; this holds on the whole ball once the
factor is normalized to equal one at zero profiles and zero state for every
ordinary value, not only for the realized ones. The normalized factor
`F(w) - F(π w) + 1`, with `π` the projection onto the ordinary block, has
this property and agrees with `F` at every realized argument.
Source: 09-subdivision.tex:233-254; 10-terminal.tex:362-416.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (argOrdC argProfC)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

section Proj

variable {k r : ℕ}

/-- The projection of a complex factor argument onto its ordinary block:
profiles and state are set to zero. -/
def ordProj (w : ComplexSpace (k + r + 1)) : ComplexSpace (k + r + 1) :=
  fun i => if (i : ℕ) < k then w i else 0

/-- Factor arguments whose ordinary block lies within `ρ` of `c` and whose
profiles and state lie within `s` of zero. -/
def ordBallSet (c : ComplexSpace k) (ρ s : ℝ) : Set (ComplexSpace (k + r + 1)) :=
  {w | ‖argOrdC w - c‖ < ρ ∧ ‖argProfC w‖ < s ∧ ‖w (Fin.last _)‖ < s}

theorem ordProj_apply (w : ComplexSpace (k + r + 1)) (i : Fin (k + r + 1)) :
    ordProj w i = if (i : ℕ) < k then w i else 0 := rfl

theorem argOrdC_ordProj (w : ComplexSpace (k + r + 1)) : argOrdC (ordProj w) = argOrdC w := by
  funext i
  simp [argOrdC, ordProj]

theorem argProfC_ordProj (w : ComplexSpace (k + r + 1)) :
    argProfC (ordProj w) = (0 : ComplexSpace r) := by
  funext j
  simp [argProfC, ordProj]

theorem ordProj_last (w : ComplexSpace (k + r + 1)) : ordProj w (Fin.last _) = 0 := by
  simp [ordProj]

theorem ordProj_ordProj (w : ComplexSpace (k + r + 1)) : ordProj (ordProj w) = ordProj w := by
  funext i
  simp only [ordProj]
  split_ifs <;> rfl

theorem ordProj_continuous : Continuous (ordProj (k := k) (r := r)) := by
  refine continuous_pi fun i => ?_
  simp only [ordProj]
  split_ifs
  · exact continuous_apply i
  · exact continuous_const

/-- The projection is complex linear. -/
def ordProjL : ComplexSpace (k + r + 1) →L[ℂ] ComplexSpace (k + r + 1) :=
  ContinuousLinearMap.pi fun i =>
    if (i : ℕ) < k then ContinuousLinearMap.proj i else 0

theorem ordProjL_apply (w : ComplexSpace (k + r + 1)) : ordProjL w = ordProj w := by
  funext i
  simp only [ordProjL, ContinuousLinearMap.pi_apply, ordProj]
  split_ifs <;> simp

theorem ordProj_complexify (x : Space (k + r + 1)) :
    ordProj (complexify x) = complexify (fun i => if (i : ℕ) < k then x i else 0) := by
  funext i
  simp only [ordProj, complexify]
  split_ifs <;> simp

theorem norm_ordProj_le (w : ComplexSpace (k + r + 1)) : ‖ordProj w‖ ≤ ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr fun i => ?_
  simp only [ordProj]
  split_ifs
  · exact norm_le_pi_norm w i
  · simp

/-- The projection of a cell center is the center itself. -/
theorem ordProj_cellCenter (q : Space k) : ordProj (cellCenter (r := r) q) = cellCenter q := by
  funext i
  simp only [ordProj]
  split_ifs with h
  · rfl
  · refine Fin.addCases (fun m => ?_) (fun m => ?_) i h
    · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
      · intro hn
        exact absurd (by simp) hn
      · intro _
        simp [cellCenter, complexify]
    · intro _
      simp [cellCenter, complexify]

/-- The projection of a realized argument with zero state slot is the cell
center of its ordinary block. -/
theorem ordProj_arguments (q : Space k) (X : Space r) (z : ℝ) :
    ordProj (complexify (Fin.append (Fin.append q X) (fun _ : Fin 1 => z))) =
      cellCenter (r := r) q := by
  funext i
  simp only [ordProj]
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun n => ?_) (fun n => ?_) m
    · simp [cellCenter, complexify]
    · simp [cellCenter, complexify]
  · simp [cellCenter, complexify]

/-- The projection is one-Lipschitz around a cell center. -/
theorem ordProj_mem_ball {q : Space k} {w : ComplexSpace (k + r + 1)} {R : ℝ}
    (hw : w ∈ ball (cellCenter (r := r) q) R) : ordProj w ∈ ball (cellCenter (r := r) q) R := by
  rw [mem_ball, dist_eq_norm] at hw ⊢
  have e : ordProj w - cellCenter (r := r) q = ordProj (w - cellCenter (r := r) q) := by
    funext i
    have := congrFun (ordProj_cellCenter (r := r) q) i
    simp only [ordProj, Pi.sub_apply] at this ⊢
    split_ifs with h
    · rfl
    · simp only [h, if_false] at this
      rw [← this]; simp
  rw [e]
  exact lt_of_le_of_lt (norm_ordProj_le _) hw

theorem ordProj_mem_ordBallSet {c : ComplexSpace k} {ρ s : ℝ} {w : ComplexSpace (k + r + 1)}
    (hw : w ∈ ordBallSet c ρ s) : ordProj w ∈ ordBallSet c ρ s := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hs : 0 < s := lt_of_le_of_lt (norm_nonneg _) h3
  refine ⟨?_, ?_, ?_⟩
  · rw [argOrdC_ordProj]; exact h1
  · rw [argProfC_ordProj, norm_zero]; exact hs
  · rw [ordProj_last, norm_zero]; exact hs

end Proj

section Rooms

variable {P : ScalarIdentityPiece A} {ε : ℝ}

/-- A room of the factor around a ball of ordinary values: every realized
ordinary block lies within `ρ` of `c`, and the factor is defined on all
arguments with ordinary block within `2ρ` of `c` and profiles and state
within `2r` of zero. -/
def OrdinaryBallRoom (N : AnnulusData P ε) (ρ r : ℝ) : Prop :=
  0 < ρ ∧ ∃ c : ComplexSpace N.factor.ordinaryCount, ∀ x ∈ P.region,
    ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < ρ ∧
    ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r) ⊆ N.factor.field.domain

/-- A normalized room of the factor around a ball of ordinary values: in
addition the factor is one at zero profiles and zero state on the room. -/
def OrdinaryBall (N : AnnulusData P ε) (ρ r : ℝ) : Prop :=
  0 < ρ ∧ ∃ c : ComplexSpace N.factor.ordinaryCount, ∀ x ∈ P.region,
    ‖complexify (N.factor.ordinary (fun j => x (Fin.castAdd 2 j))) - c‖ < ρ ∧
    ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r) ⊆ N.factor.field.domain ∧
    ∀ w ∈ ordBallSet (r := N.profiles.count) c (2 * ρ) (2 * r),
      N.factor.field.value (ordProj w) = 1

/-- Clock normalization keeps the factor, hence its ordinary-ball room. -/
theorem OrdinaryBall.clockNorm {N : AnnulusData P ε} {ρ r : ℝ} (h : OrdinaryBall N ρ r)
    (hc : N.clockPower ≠ 0) : OrdinaryBall (clockNormData N hc) ρ r := h

end Rooms

section Normalize

variable {k r : ℕ}

/-- The normalized field `F(w) - F(π w) + 1`. -/
def normField (f : BoundedAnalyticField (k + r + 1)) : BoundedAnalyticField (k + r + 1) where
  domain := f.domain ∩ ordProj ⁻¹' f.domain
  domain_open := f.domain_open.inter (f.domain_open.preimage ordProj_continuous)
  value := fun w => f.value w - f.value (ordProj w) + 1
  analytic := by
    intro w hw
    have h1 := f.analytic w hw.1
    have h2 : AnalyticAt ℂ (fun w => f.value (ordProj w)) w := by
      have hL : AnalyticAt ℂ (fun w => ordProjL (k := k) (r := r) w) w := ordProjL.analyticAt w
      have e : (fun w => f.value (ordProj w)) = fun w => f.value (ordProjL (k := k) (r := r) w) := by
        funext w; rw [ordProjL_apply]
      rw [e]
      refine AnalyticAt.comp (g := f.value) ?_ hL
      rw [ordProjL_apply]; exact f.analytic _ hw.2
    exact (h1.sub h2).add analyticAt_const
  bound := 2 * f.bound + 1
  bound_positive := by linarith [f.bound_positive]
  bounded := by
    intro w hw
    have h1 := f.bounded w hw.1
    have h2 := f.bounded _ hw.2
    calc ‖f.value w - f.value (ordProj w) + 1‖
        ≤ ‖f.value w - f.value (ordProj w)‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖f.value w‖ + ‖f.value (ordProj w)‖ + 1 := by
          rw [norm_one]; linarith [norm_sub_le (f.value w) (f.value (ordProj w))]
      _ ≤ 2 * f.bound + 1 := by linarith
  real_values := by
    intro x hx
    set y : Space (k + r + 1) := fun i => if (i : ℕ) < k then x i else 0 with hy
    have e : ordProj (complexify x) = complexify y := ordProj_complexify x
    have h1 : (f.value (complexify x)).im = 0 := f.real_values x hx.1
    have hx2 : complexify y ∈ f.domain := by
      have := hx.2
      simp only [mem_preimage] at this
      rw [show (fun j => (x j : ℂ)) = complexify x from rfl, e] at this
      exact this
    have h2 : (f.value (complexify y)).im = 0 := f.real_values y hx2
    show (f.value (complexify x) - f.value (ordProj (complexify x)) + 1).im = 0
    rw [e, Complex.add_im, Complex.sub_im, h1, h2, Complex.one_im]
    simp

end Normalize

section Normalize2

variable {k r : ℕ}

theorem normField_value (f : BoundedAnalyticField (k + r + 1)) (w : ComplexSpace (k + r + 1)) :
    (normField f).value w = f.value w - f.value (ordProj w) + 1 := rfl

theorem normField_ordProj (f : BoundedAnalyticField (k + r + 1)) (w : ComplexSpace (k + r + 1)) :
    (normField f).value (ordProj w) = 1 := by
  rw [normField_value, ordProj_ordProj]
  ring

end Normalize2

section NormalizeData

variable {P : ScalarIdentityPiece A} {ε : ℝ}

/-- The normalized field agrees with the factor at realized arguments. -/
theorem normField_realized (N : AnnulusData P ε) (x : Space (a + 2)) (hx : x ∈ P.region)
    (X : Space N.profiles.count) :
    (normField N.factor.field).value (complexify (N.factor.arguments
      (fun j => x (Fin.castAdd 2 j)) X 0)) =
      N.factor.field.value (complexify (N.factor.arguments (fun j => x (Fin.castAdd 2 j)) X 0)) := by
  rw [normField_value]
  unfold WeakFactor.arguments
  rw [ordProj_arguments, center_value_one N x hx]
  ring

/-- Annulus data with the normalized factor: the same realized factor
values, the same rooms, and a factor equal to one at zero profiles and zero
state for every ordinary value of its domain. -/
def normalizeData (N : AnnulusData P ε) : AnnulusData P ε where
  profiles := N.profiles
  factor := ⟨N.factor.ordinaryCount, N.factor.ordinary, N.factor.radius,
    N.factor.radius_positive, normField N.factor.field⟩
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := N.amplitude_nonzero
  positive_state := N.positive_state
  normalized := by
    intro x hx
    have h := normField_realized N x hx 0
    show ((normField N.factor.field).value (complexify (N.factor.arguments
      (fun j => x (Fin.castAdd 2 j)) 0 0))).re = 1
    rw [h]
    exact N.normalized x hx
  room := by
    intro x hx w hw
    exact ⟨N.room x hx hw, N.room x hx (ordProj_mem_ball hw)⟩
  ordinary_bound := N.ordinary_bound
  bounds := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := N.bounds x hx
    refine ⟨h1, h2, ?_⟩
    show |((normField N.factor.field).value (complexify (N.factor.arguments
      (fun j => x (Fin.castAdd 2 j)) _ 0))).re - 1| < ε
    rw [normField_realized N x hx]
    exact h3
  identity := by
    intro x hx
    have h := N.identity x hx
    simp only at h ⊢
    rw [h]
    show _ = _ * ((normField N.factor.field).value (complexify (N.factor.arguments
      (fun j => x (Fin.castAdd 2 j)) _ 0))).re
    rw [normField_realized N x hx]
    rfl

/-- The frame of normalized data: the factor bound becomes `2K + 1`. -/
def normFrame (F : TerminalAnalyticFrame) : TerminalAnalyticFrame where
  clockPowers := F.clockPowers
  statePowers := F.statePowers
  profilePowers := F.profilePowers
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound
  analyticBound := 2 * F.analyticBound + 1
  analyticBound_positive := by linarith [F.analyticBound_positive]
  room := F.room
  room_positive := F.room_positive
  regularMargin := F.regularMargin
  regularMargin_positive := F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

theorem normalizeData_fits (N : AnnulusData P ε) (F : TerminalAnalyticFrame)
    (hfit : N.FitsFrame F) : (normalizeData N).FitsFrame (normFrame F) := by
  obtain ⟨h1, ⟨h2a, h2b, h2c⟩, h3, h4⟩ := hfit
  refine ⟨h1, ⟨h2a, ?_, h2c⟩, h3, h4⟩
  show 2 * N.factor.field.bound + 1 ≤ 2 * F.analyticBound + 1
  linarith

/-- Normalization turns an ordinary-ball room into a normalized one. -/
theorem OrdinaryBallRoom.normalize {N : AnnulusData P ε} {ρ r : ℝ} (h : OrdinaryBallRoom N ρ r) :
    OrdinaryBall (normalizeData N) ρ r := by
  obtain ⟨hρ, c, hc⟩ := h
  refine ⟨hρ, c, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hc x hx
  refine ⟨h1, fun w hw => ⟨h2 hw, h2 (ordProj_mem_ordBallSet hw)⟩, fun w hw => ?_⟩
  exact normField_ordProj N.factor.field w

end NormalizeData

end Hilbert16.PowerAnnuli
