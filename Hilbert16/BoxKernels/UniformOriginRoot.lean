import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.ClockJacobianAdditive
import Hilbert16.BoxKernels.EulerKeyIdentity
import Hilbert16.BoxKernels.FactorDrift
import Hilbert16.BoxKernels.FramedDiagonalRates
import Hilbert16.BoxKernels.FramedOriginTransverseDiagonal
import Hilbert16.BoxKernels.JointMovingRoot
import Hilbert16.BoxKernels.JointTransverseDerivNe
import Hilbert16.BoxKernels.OriginRootOfMargin
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.BoxKernels.ProfileAnalyticInverse
import Hilbert16.BoxKernels.ProfileJacobianOrigin
import Hilbert16.BoxKernels.ProfilePowerCorrection
import Hilbert16.BoxKernels.ProfileRootOfJoint
import Hilbert16.BoxKernels.ShortFactorRoom
import Hilbert16.BoxKernels.TransverseCompAnalytic
import Hilbert16.BoxKernels.TransverseCompValue
import Hilbert16.BoxKernels.TransverseDerivAnalytic
import Hilbert16.BoxKernels.UniformCauchyBounds
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.StateEuler
/-!
# Uniform origin root from the frame

The conditional origin root needs an explicit small value plus a uniform
margin on an interval. Both are supplied here with frame-only constants:
the Lipschitz bounds from uniform Cauchy estimates control the profile
move and the state-derivative variation, so the root persists from the
realized slice to the origin slice with half the frame margin. Feeding the
result into the transverse assembly closes the transverse setup of both
simple-root holes.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:199–218, 266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.ScalarSubdivision Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The state line through factor arguments moves at unit speed in the last slot. -/
theorem hasDerivAt_args_state {r : ℕ} (f : ScalarFactor a r) (p : Space a)
    (Y : Space r) (t : ℝ) :
    HasDerivAt (fun z : ℝ => f.arguments p Y z)
      (Pi.single (Fin.last (f.ordinaryCount + r)) (1 : ℝ) :
        Space (f.ordinaryCount + r + 1)) t := by
  rw [hasDerivAt_pi]
  intro j
  unfold ScalarFactor.arguments
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hfun : (fun z : ℝ => (Fin.append (Fin.append (f.ordinary p) Y) (fun _ : Fin 1 => z))
        (Fin.last _)) = id := by
      funext z
      simp only [Fin.append_right_eq_snoc, Fin.snoc_last, Function.id_def]
    have hval : (Pi.single (Fin.last (f.ordinaryCount + r)) (1 : ℝ) :
        Space (f.ordinaryCount + r + 1)) (Fin.last _) = 1 := by
      simp
    rw [hfun, hval]
    exact hasDerivAt_id t
  · have hval : (Pi.single (Fin.last (f.ordinaryCount + r)) (1 : ℝ) :
        Space (f.ordinaryCount + r + 1)) i.castSucc = 0 := by
      have hne : i.castSucc ≠ Fin.last (f.ordinaryCount + r) := Fin.castSucc_ne_last i
      simp [hne]
    rw [hval]
    have hfun : (fun z : ℝ => (Fin.append (Fin.append (f.ordinary p) Y) (fun _ : Fin 1 => z)) i.castSucc)
        = fun _ => (Fin.append (Fin.append (f.ordinary p) Y) (fun _ : Fin 1 => t)) i.castSucc := by
      funext z
      simp only [castSucc_eq_castAdd_one, Fin.append_left]
    rw [hfun]
    exact hasDerivAt_const _ _

/-- The state-slice derivative equals the real part of the transverse complex partial. -/
theorem deriv_value_state_slice
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a) (Y : Space N.profiles.count) (t : ℝ)
    (hmem : complexify (N.factor.arguments p Y t) ∈ N.factor.field.domain) :
    deriv (fun z => N.factor.value p Y z) t
      = ((fderiv ℂ N.factor.field.value (complexify (N.factor.arguments p Y t)))
        (Pi.single (Fin.last (N.factor.ordinaryCount + N.profiles.count)) (1 : ℂ))).re := by
  have hline : HasDerivAt (fun z : ℝ => N.factor.arguments p Y z)
      (Pi.single (Fin.last (N.factor.ordinaryCount + N.profiles.count)) (1 : ℝ) :
        Space (N.factor.ordinaryCount + N.profiles.count + 1)) t :=
    hasDerivAt_args_state N.factor p Y t
  have hF : HasFDerivAt (fun u : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
      N.factor.field.realValue u)
      (fderiv ℝ (fun u : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
        N.factor.field.realValue u) (N.factor.arguments p Y t))
      (N.factor.arguments p Y t) := by
    have han : AnalyticAt ℝ
        (fun u : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
          N.factor.field.realValue u) (N.factor.arguments p Y t) :=
      Hilbert16.ScalarSubdivision.boundedField_realValue_analytic _ _ hmem
    exact han.differentiableAt.hasFDerivAt
  have hcomp := hF.comp_hasDerivAt t hline
  have heq : (fun z : ℝ => N.factor.value p Y z)
      = (fun u : Space (N.factor.ordinaryCount + N.profiles.count + 1) =>
          N.factor.field.realValue u) ∘ (fun z : ℝ => N.factor.arguments p Y z) := rfl
  rw [heq, hcomp.deriv]
  exact fderiv_re_comp_basis N.factor.field.value N.factor.field.analytic hmem _

open Hilbert16.Blueprint.Elimination in
/-- Frame-uniform first-jet bound on the doubled-ball interior. -/
theorem factor_jet_one_le_of_fitsFrame
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {w : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hw : w ∈ Metric.ball N.factor.center (3 * N.factor.radius / 2))
    (j : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) :
    ‖complexProfileJet [j] N.factor.field.value w‖ ≤
      2 * F.analyticBound / F.room := by
  have h1 := complex_jet_one_le N.factor.field N.factor.radius_positive
    N.factor.larger_room hw j
  have hB : N.factor.field.bound ≤ F.analyticBound := hF.2.1
  have hR : F.room ≤ N.factor.radius := hF.2.2
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  calc ‖complexProfileJet [j] N.factor.field.value w‖
      ≤ 2 * N.factor.field.bound / N.factor.radius := h1
    _ ≤ 2 * F.analyticBound / F.room := by gcongr

open Hilbert16.Blueprint.Elimination in
/-- Frame-uniform second-jet bound on the doubled-ball interior. -/
theorem factor_jet_two_le_of_fitsFrame
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {w : ComplexSpace (N.factor.ordinaryCount + N.profiles.count + 1)}
    (hw : w ∈ Metric.ball N.factor.center (3 * N.factor.radius / 2))
    (j k : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) :
    ‖complexProfileJet [k, j] N.factor.field.value w‖ ≤
      16 * F.analyticBound / F.room ^ 2 := by
  have h2 := complex_jet_two_le N.factor.field N.factor.radius_positive
    N.factor.larger_room hw j k
  have hB : N.factor.field.bound ≤ F.analyticBound := hF.2.1
  have hR : F.room ≤ N.factor.radius := hF.2.2
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  calc ‖complexProfileJet [k, j] N.factor.field.value w‖
      ≤ 16 * N.factor.field.bound / N.factor.radius ^ 2 := h2
    _ ≤ 16 * F.analyticBound / F.room ^ 2 := by gcongr

/-- Every factor-argument coordinate moves at most `δ` under a profile and
state move of at most `δ`. -/
theorem factor_arguments_coord_move_le
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (p : Space a) (Y₀ Y₁ : Space N.profiles.count) (t₀ t₁ δ : ℝ)
    (hδ : 0 ≤ δ)
    (hY : ∀ j, |Y₁ j - Y₀ j| ≤ δ) (ht : |t₁ - t₀| ≤ δ) (k :
      Fin (N.factor.ordinaryCount + N.profiles.count + 1)) :
    |(N.factor.arguments p Y₁ t₁ - N.factor.arguments p Y₀ t₀) k| ≤ δ := by
  have h := factor_argument_drift_le N.factor p Y₀ Y₁ t₀ t₁ δ hδ hY ht k
  rw [Pi.sub_apply]
  exact h

/-- Euclidean factor-argument move under a joint profile and state move. -/
theorem dist_factor_arguments_move_le
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (p : Space a) (Y₀ Y₁ : Space N.profiles.count) (t₀ t₁ δ : ℝ)
    (hδ : 0 ≤ δ)
    (hY : ∀ j, |Y₁ j - Y₀ j| ≤ δ) (ht : |t₁ - t₀| ≤ δ) :
    dist (N.factor.arguments p Y₁ t₁) (N.factor.arguments p Y₀ t₀)
      ≤ (Fintype.card (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
        * δ := by
  have hcoord : ∀ k, |(N.factor.arguments p Y₁ t₁ -
      N.factor.arguments p Y₀ t₀) k| ≤ δ :=
    fun k => factor_arguments_coord_move_le N p Y₀ Y₁ t₀ t₁ δ hδ hY ht k
  have hsingle : ∀ k : Fin (N.factor.ordinaryCount + N.profiles.count + 1),
      ‖(Pi.single k (1 : ℝ) :
        Space (N.factor.ordinaryCount + N.profiles.count + 1))‖ ≤ (1 : ℝ) :=
    fun k =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
      by_cases h : j = k
      · subst h; simp
      · simp [h]
  rw [dist_eq_norm,
    pi_single_expand (N.factor.arguments p Y₁ t₁ - N.factor.arguments p Y₀ t₀)]
  calc ‖∑ k, (N.factor.arguments p Y₁ t₁ - N.factor.arguments p Y₀ t₀) k •
        (Pi.single k (1 : ℝ) :
          Space (N.factor.ordinaryCount + N.profiles.count + 1))‖
      ≤ ∑ k, ‖(N.factor.arguments p Y₁ t₁ - N.factor.arguments p Y₀ t₀) k •
          (Pi.single k (1 : ℝ) :
            Space (N.factor.ordinaryCount + N.profiles.count + 1))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin (N.factor.ordinaryCount + N.profiles.count + 1), δ := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, Real.norm_eq_abs]
        calc ‖(N.factor.arguments p Y₁ t₁ - N.factor.arguments p Y₀ t₀) k‖ *
              ‖(Pi.single k (1 : ℝ) :
                Space (N.factor.ordinaryCount + N.profiles.count + 1))‖
            ≤ δ * 1 := by
              apply mul_le_mul (hcoord k) (hsingle k) (norm_nonneg _) hδ
          _ = δ := mul_one _
    _ = (Fintype.card (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
        * δ := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Frame-uniform Lipschitz bound for factor values under argument moves. -/
theorem factor_value_move_le_of_fits
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    (p : Space a) (Y₀ Y₁ : Space N.profiles.count) (t₀ t₁ : ℝ)
    (hmem₀ : complexify (N.factor.arguments p Y₀ t₀) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2))
    (hmem₁ : complexify (N.factor.arguments p Y₁ t₁) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2)) :
    |N.factor.value p Y₀ t₀ - N.factor.value p Y₁ t₁|
      ≤ (F.argumentCountBound : ℝ) * (2 * F.analyticBound / F.room)
        * dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) := by
  have hB : N.factor.field.bound ≤ F.analyticBound := hF.2.1
  have hbound : ∀ w ∈ Metric.ball N.factor.center (3 * N.factor.radius / 2),
      ∀ j : Fin (N.factor.ordinaryCount + N.profiles.count + 1),
        ‖((fderiv ℂ N.factor.field.value w) (Pi.single j (1 : ℂ))).re‖ ≤
          2 * F.analyticBound / F.room := by
    intro w hw j
    have hjet := factor_jet_one_le_of_fitsFrame N F hF hw j
    have hrw : ((fderiv ℂ N.factor.field.value w) (Pi.single j (1 : ℂ))).re
        = (Hilbert16.Blueprint.Elimination.complexProfileJet [j]
          N.factor.field.value w).re := rfl
    rw [hrw, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hjet
  have hlip := lipschitz_re_comp_of_jet_bound N.factor.field.value
    N.factor.field.analytic N.factor.radius_positive N.factor.larger_room
    hbound hmem₀ hmem₁
  have hcard : (Fintype.card
      (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
      ≤ (F.argumentCountBound : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hF.1
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hK : (0 : ℝ) ≤ 2 * F.analyticBound / F.room := by positivity
  have hdist : (0 : ℝ) ≤
      dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) :=
    dist_nonneg
  have hmono : (Fintype.card
      (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) *
        (2 * F.analyticBound / F.room) *
        dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁)
      ≤ (F.argumentCountBound : ℝ) * (2 * F.analyticBound / F.room) *
        dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) := by
    apply mul_le_mul_of_nonneg_right _ hdist
    exact mul_le_mul_of_nonneg_right hcard hK
  have heq : N.factor.value p Y₀ t₀ - N.factor.value p Y₁ t₁
      = (N.factor.field.value (complexify (N.factor.arguments p Y₀ t₀))).re -
        (N.factor.field.value (complexify (N.factor.arguments p Y₁ t₁))).re := rfl
  rw [heq]
  exact (hlip).trans hmono

/-- Frame-uniform Lipschitz bound for state-slice derivatives. -/
theorem factor_deriv_move_le_of_fits
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    (p : Space a) (Y₀ Y₁ : Space N.profiles.count) (t₀ t₁ : ℝ)
    (hdom₀ : complexify (N.factor.arguments p Y₀ t₀) ∈ N.factor.field.domain)
    (hdom₁ : complexify (N.factor.arguments p Y₁ t₁) ∈ N.factor.field.domain)
    (hmem₀ : complexify (N.factor.arguments p Y₀ t₀) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2))
    (hmem₁ : complexify (N.factor.arguments p Y₁ t₁) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2)) :
    |deriv (fun z => N.factor.value p Y₀ z) t₀ -
      deriv (fun z => N.factor.value p Y₁ z) t₁|
      ≤ (F.argumentCountBound : ℝ) * (16 * F.analyticBound / F.room ^ 2)
        * dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) := by
  rw [deriv_value_state_slice N p Y₀ t₀ hdom₀,
    deriv_value_state_slice N p Y₁ t₁ hdom₁]
  have hbound : ∀ w ∈ Metric.ball N.factor.center (3 * N.factor.radius / 2),
      ∀ j : Fin (N.factor.ordinaryCount + N.profiles.count + 1),
        ‖((fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet
          [Fin.last (N.factor.ordinaryCount + N.profiles.count)]
          N.factor.field.value) w) (Pi.single j (1 : ℂ))).re‖ ≤
          16 * F.analyticBound / F.room ^ 2 := by
    intro w hw j
    have hjet := factor_jet_two_le_of_fitsFrame N F hF hw
      (Fin.last (N.factor.ordinaryCount + N.profiles.count)) j
    have hrw : ((fderiv ℂ (Hilbert16.Blueprint.Elimination.complexProfileJet
        [Fin.last (N.factor.ordinaryCount + N.profiles.count)]
        N.factor.field.value) w) (Pi.single j (1 : ℂ))).re
        = (Hilbert16.Blueprint.Elimination.complexProfileJet [j,
          Fin.last (N.factor.ordinaryCount + N.profiles.count)]
          N.factor.field.value w).re := rfl
    rw [hrw, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans hjet
  have hlip := lipschitz_re_comp_of_jet_bound
    (Hilbert16.Blueprint.Elimination.complexProfileJet
      [Fin.last (N.factor.ordinaryCount + N.profiles.count)]
      N.factor.field.value)
    (analyticOnNhd_jet_single N.factor.field
      (Fin.last (N.factor.ordinaryCount + N.profiles.count)))
    N.factor.radius_positive N.factor.larger_room hbound hmem₀ hmem₁
  have hcard : (Fintype.card
      (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
      ≤ (F.argumentCountBound : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hF.1
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hK : (0 : ℝ) ≤ 16 * F.analyticBound / F.room ^ 2 := by positivity
  have hdist : (0 : ℝ) ≤
      dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) :=
    dist_nonneg
  have hmono : (Fintype.card
      (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) *
        (16 * F.analyticBound / F.room ^ 2) *
        dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁)
      ≤ (F.argumentCountBound : ℝ) * (16 * F.analyticBound / F.room ^ 2) *
        dist (N.factor.arguments p Y₀ t₀) (N.factor.arguments p Y₁ t₁) := by
    apply mul_le_mul_of_nonneg_right _ hdist
    exact mul_le_mul_of_nonneg_right hcard hK
  exact (hlip).trans hmono

/-- A realized root persists to an exact origin root with half the margin.

From a realized-slice root `zc` (zero equation + frame margin) with small
profile and small state distance, the frame-uniform Lipschitz bounds give
the small-value and margin inputs of the conditional origin-root lemma:
the origin slice is close in value (profile move) and retains half the
margin on a small interval (derivative variation). The resulting root
lies in the doubled slice with the margin retained.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:199–218. -/
theorem exists_origin_root_of_realized_root
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (zc : ℝ) (r ε' : ℝ) (hr : 0 < r) (hε' : 0 ≤ ε')
    (hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ ε')
    (hclose : |(P.coordinate x).2 - zc| ≤ ε')
    (hzeroX : N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      zc = 0)
    (hmarginX : F.regularMargin ≤ |deriv (N.factor.value
      (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1))
      zc|)
    (hinner : (F.argumentCountBound : ℝ) * (r + 2 * ε')
      ≤ N.factor.radius / 2)
    (hΔroom : r + ε' ≤ F.room)
    (hsmall_arith : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε')
        < F.regularMargin / 2 * r)
    (hvar_arith : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε'))
        ≤ F.regularMargin / 2) :
    ∃ z₀, z₀ ∈ Set.Ioo (zc - r) (zc + r) ∧
      N.factor.value (fun j => x (Fin.castAdd 2 j)) 0 z₀ = 0 ∧
      F.regularMargin / 2 ≤ |deriv (N.factor.value
        (fun j => x (Fin.castAdd 2 j)) 0) z₀| ∧
      F.regularMargin / 2 * |z₀ - zc| ≤
        |N.factor.value (fun j => x (Fin.castAdd 2 j)) 0 zc| ∧
      ((0 : Space N.profiles.count), z₀) ∈ powerFactorSlice N
        (fun j => x (Fin.castAdd 2 j)) := by
  set p : Space a := fun j => x (Fin.castAdd 2 j) with hp
  set X : Space N.profiles.count :=
    N.profiles.value p (P.coordinate x).1 1 with hXdef
  set z : ℝ := (P.coordinate x).2 with hzdef
  have hR : 0 < N.factor.radius := N.factor.radius_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hm : 0 < F.regularMargin := F.regularMargin_positive
  have hDnn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ) := Nat.cast_nonneg _
  have hL1nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (2 * F.analyticBound / F.room) := by positivity
  have hL2nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (16 * F.analyticBound / F.room ^ 2) := by positivity
  have hcard : (Fintype.card
      (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
      ≤ (F.argumentCountBound : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hF.1
  have inner_of_dist : ∀ u : Space
      (N.factor.ordinaryCount + N.profiles.count + 1),
      dist u (N.factor.arguments p X z) ≤ N.factor.radius / 2 →
      complexify u ∈ Metric.ball N.factor.center
        (3 * N.factor.radius / 2) := by
    intro u hu
    have h0 : complexify (N.factor.arguments p X z) ∈
        Metric.ball N.factor.center N.factor.radius := N.room x hx
    rw [Metric.mem_ball] at h0 ⊢
    have hdist : dist (complexify u)
        (complexify (N.factor.arguments p X z))
        ≤ N.factor.radius / 2 := by
      rw [dist_complexify]
      exact hu
    have htri := dist_triangle (complexify u)
      (complexify (N.factor.arguments p X z)) N.factor.center
    linarith
  have hclose' : |zc - z| ≤ ε' := by
    rw [abs_sub_comm]
    exact hclose
  have hYδ : ∀ j : Fin N.profiles.count,
      |(0 : Space N.profiles.count) j - X j| ≤ r + 2 * ε' := by
    intro j
    simp only [Pi.zero_apply, zero_sub, abs_neg]
    exact le_trans (hX j) (by linarith)
  have hmemA1 : complexify (N.factor.arguments p X zc) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2) := by
    apply inner_of_dist
    have hle : dist (N.factor.arguments p X zc)
        (N.factor.arguments p X z)
        ≤ (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
          * ε' :=
      dist_factor_arguments_move_le N p X X z zc ε' hε'
        (fun j => by simpa using hε') hclose'
    have hmono : (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) * ε'
        ≤ (F.argumentCountBound : ℝ) * ε' :=
      mul_le_mul_of_nonneg_right hcard hε'
    have hsmall_le : (F.argumentCountBound : ℝ) * ε'
        ≤ (F.argumentCountBound : ℝ) * (r + 2 * ε') :=
      mul_le_mul_of_nonneg_left (by linarith) hDnn
    linarith [hinner, hle, hmono, hsmall_le]
  have hmemA2 : complexify (N.factor.arguments p 0 zc) ∈
      Metric.ball N.factor.center (3 * N.factor.radius / 2) := by
    apply inner_of_dist
    have hle : dist (N.factor.arguments p 0 zc)
        (N.factor.arguments p X z)
        ≤ (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
          * ε' :=
      dist_factor_arguments_move_le N p X 0 z zc ε' hε'
        (fun j => by simpa using hX j) hclose'
    have hmono : (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) * ε'
        ≤ (F.argumentCountBound : ℝ) * ε' :=
      mul_le_mul_of_nonneg_right hcard hε'
    have hsmall_le : (F.argumentCountBound : ℝ) * ε'
        ≤ (F.argumentCountBound : ℝ) * (r + 2 * ε') :=
      mul_le_mul_of_nonneg_left (by linarith) hDnn
    linarith [hinner, hle, hmono, hsmall_le]
  have hdist2 : dist (N.factor.arguments p 0 zc)
      (N.factor.arguments p X zc)
      ≤ (F.argumentCountBound : ℝ) * ε' := by
    have hle : dist (N.factor.arguments p 0 zc)
        (N.factor.arguments p X zc)
        ≤ (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
          * ε' :=
      dist_factor_arguments_move_le N p X 0 zc zc ε' hε'
        (fun j => by simpa using hX j) (by simp [hε'])
    have hmono : (Fintype.card
        (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) * ε'
        ≤ (F.argumentCountBound : ℝ) * ε' :=
      mul_le_mul_of_nonneg_right hcard hε'
    linarith [hle, hmono]
  have hsmall : |N.factor.value p 0 zc|
      < F.regularMargin / 2 * r := by
    have hLip := factor_value_move_le_of_fits N F hF p 0 X zc zc
      hmemA2 hmemA1
    rw [hzeroX, sub_zero] at hLip
    have hmono : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        dist (N.factor.arguments p 0 zc) (N.factor.arguments p X zc)
        ≤ (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε') :=
      mul_le_mul_of_nonneg_left hdist2 hL1nn
    linarith [hLip, hmono, hsmall_arith]
  have hvar : ∀ t ∈ Set.Icc (zc - r) (zc + r),
      |deriv (fun z => N.factor.value p 0 z) t -
        deriv (fun z => N.factor.value p X z) zc|
        ≤ F.regularMargin / 2 := by
    intro t ht
    have htzc : |t - zc| ≤ r := by
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have htz : |t - z| ≤ r + ε' := by
      have h1 : |t - z| ≤ |t - zc| + |zc - z| := abs_sub_le _ _ _
      linarith [h1, htzc, hclose']
    have hmemt : complexify (N.factor.arguments p 0 t) ∈
        Metric.ball N.factor.center (3 * N.factor.radius / 2) := by
      apply inner_of_dist
      have hle : dist (N.factor.arguments p 0 t)
          (N.factor.arguments p X z)
          ≤ (Fintype.card
            (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
            * (r + 2 * ε') :=
        dist_factor_arguments_move_le N p X 0 z t (r + 2 * ε')
          (by linarith) hYδ
          (le_trans htz (show r + ε' ≤ r + 2 * ε' by linarith))
      have hmono : (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) *
          (r + 2 * ε')
          ≤ (F.argumentCountBound : ℝ) * (r + 2 * ε') :=
        mul_le_mul_of_nonneg_right hcard (by linarith)
      linarith [hinner, hle, hmono]
    have hsub : Metric.ball N.factor.center (3 * N.factor.radius / 2)
        ⊆ Metric.ball N.factor.center (2 * N.factor.radius) :=
      Metric.ball_subset_ball (by linarith)
    have hdomt : complexify (N.factor.arguments p 0 t) ∈
        N.factor.field.domain :=
      N.factor.larger_room (hsub hmemt)
    have hdomA1 : complexify (N.factor.arguments p X zc) ∈
        N.factor.field.domain :=
      N.factor.larger_room (hsub hmemA1)
    have hL := factor_deriv_move_le_of_fits N F hF p 0 X t zc
      hdomt hdomA1 hmemt hmemA1
    have hdistt : dist (N.factor.arguments p 0 t)
        (N.factor.arguments p X zc)
        ≤ (F.argumentCountBound : ℝ) * (r + 2 * ε') := by
      have hle : dist (N.factor.arguments p 0 t)
          (N.factor.arguments p X zc)
          ≤ (Fintype.card
            (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ)
            * (r + 2 * ε') :=
        dist_factor_arguments_move_le N p X 0 zc t (r + 2 * ε')
          (by linarith) hYδ
          (le_trans htzc (show r ≤ r + 2 * ε' by linarith))
      have hmono : (Fintype.card
          (Fin (N.factor.ordinaryCount + N.profiles.count + 1)) : ℝ) *
          (r + 2 * ε')
          ≤ (F.argumentCountBound : ℝ) * (r + 2 * ε') :=
        mul_le_mul_of_nonneg_right hcard (by linarith)
      linarith [hle, hmono]
    have hmono : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        dist (N.factor.arguments p 0 t) (N.factor.arguments p X zc)
        ≤ (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε')) :=
      mul_le_mul_of_nonneg_left hdistt hL2nn
    linarith [hL, hmono, hvar_arith]
  have hg : (∀ t ∈ Set.Icc (zc - r) (zc + r),
      F.regularMargin / 2 ≤ deriv (N.factor.value p 0) t) ∨
      (∀ t ∈ Set.Icc (zc - r) (zc + r),
      deriv (N.factor.value p 0) t ≤ -(F.regularMargin / 2)) := by
    by_cases hsign : 0 ≤ deriv (N.factor.value p X) zc
    · left
      intro t ht
      have hv := hvar t ht
      have hpos : F.regularMargin ≤ deriv (N.factor.value p X) zc := by
        rw [← abs_of_nonneg hsign]
        exact hmarginX
      have hle : -(F.regularMargin / 2) ≤
          deriv (N.factor.value p 0) t -
            deriv (N.factor.value p X) zc :=
        neg_le_of_abs_le (by linarith [abs_le.mp hv])
      linarith
    · right
      intro t ht
      have hv := hvar t ht
      have hneg : deriv (N.factor.value p X) zc ≤ -F.regularMargin := by
        have habs : |deriv (N.factor.value p X) zc| =
            -(deriv (N.factor.value p X) zc) :=
          abs_of_neg (lt_of_not_ge hsign)
        linarith [hmarginX, habs]
      have hle : deriv (N.factor.value p 0) t -
          deriv (N.factor.value p X) zc ≤ F.regularMargin / 2 :=
        le_of_abs_le (by linarith [abs_le.mp hv])
      linarith
  have hXΔ : ∀ j, |N.profiles.value p (P.coordinate x).1 1 j|
      ≤ r + ε' := fun j => le_trans (hX j) (by linarith)
  have hrε : r + |z - zc| ≤ r + ε' := by linarith [hclose]
  obtain ⟨z₀, hz₀mem, hzero, hmargin, hdist, hdoubled⟩ :=
    exists_origin_root_of_margin_and_small_value N F hF (x := x) hx zc r
      (F.regularMargin / 2) (r + ε') hr (half_pos hm)
      (add_nonneg hr.le hε') hΔroom hXΔ hrε hsmall hg
  exact ⟨z₀, hz₀mem, hzero, hmargin, hdist, hdoubled⟩

#print axioms Hilbert16.BoxKernels.hasDerivAt_args_state
#print axioms Hilbert16.BoxKernels.deriv_value_state_slice
#print axioms Hilbert16.BoxKernels.factor_jet_one_le_of_fitsFrame
#print axioms Hilbert16.BoxKernels.factor_jet_two_le_of_fitsFrame
#print axioms Hilbert16.BoxKernels.factor_arguments_coord_move_le
#print axioms Hilbert16.BoxKernels.dist_factor_arguments_move_le
#print axioms Hilbert16.BoxKernels.factor_value_move_le_of_fits
#print axioms Hilbert16.BoxKernels.factor_deriv_move_le_of_fits
#print axioms Hilbert16.BoxKernels.exists_origin_root_of_realized_root

/-- Explicit frame-only root tolerance and catalog tolerance.

With `D ≥ 1`, the interval radius `r` (kept below `R₀/(4D)` for the
inner-ball drift and below `m/(4L₂D)` for the margin variation) and the
catalog tolerance `η` (kept below `R₀/(8D)` for drift, below
`(m·r)/(4L₁D)` for the small value, and below `m/(8L₂D)` for the margin
variation) discharge all four smallness inputs of the realized-to-origin
root persistence, uniformly in the box.
Source: 09-subdivision.tex:365–401; 10-terminal.tex:199–218. -/
theorem exists_frame_root_tolerance (F : TerminalAnalyticFrame)
    (hD : 1 ≤ (F.argumentCountBound : ℝ)) :
    ∃ r η : ℝ, 0 < r ∧ 0 < η ∧ η ≤ F.room / 8 ∧
      (∀ R : ℝ, F.room ≤ R →
        (F.argumentCountBound : ℝ) * (r + 2 * η) ≤ R / 2) ∧
      r + η ≤ F.room ∧
      (F.argumentCountBound : ℝ) * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * η) < F.regularMargin / 2 * r ∧
      (F.argumentCountBound : ℝ) * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * η))
        ≤ F.regularMargin / 2 := by
  have hD0 : (0 : ℝ) < (F.argumentCountBound : ℝ) := by linarith
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hm : (0 : ℝ) < F.regularMargin := F.regularMargin_positive
  have hDnn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ) := hD0.le
  set D : ℝ := (F.argumentCountBound : ℝ) with hDdef
  set B : ℝ := F.analyticBound with hBdef
  set R₀ : ℝ := F.room with hRdef
  set m : ℝ := F.regularMargin with hmdef
  have hDne : D ≠ 0 := ne_of_gt hD0
  set L1 : ℝ := D * (2 * B / R₀) with hL1def
  set L2 : ℝ := D * (16 * B / R₀ ^ 2) with hL2def
  have hL1 : (0 : ℝ) < L1 := by rw [hL1def]; positivity
  have hL2 : (0 : ℝ) < L2 := by rw [hL2def]; positivity
  have h4D : (0 : ℝ) < 4 * D := by positivity
  have hK1 : (0 : ℝ) < 4 * (L1 * D) := by positivity
  have hK2 : (0 : ℝ) < 4 * (L2 * D) := by positivity
  have h8K2 : (0 : ℝ) < 8 * (L2 * D) := by positivity
  refine ⟨min (R₀ / (4 * D)) (m / (4 * (L2 * D))),
    min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
      (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D)))),
    lt_min (by positivity) (by positivity),
    lt_min (by positivity)
      (lt_min (by positivity) (by positivity)), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : R₀ / (8 * D) ≤ R₀ / 8 := by
      rw [show R₀ / (8 * D) = (R₀ / 8) / D by ring]
      exact div_le_self (by positivity) hD
    exact (min_le_left _ _).trans h1
  · intro R hR
    have hr1 : min (R₀ / (4 * D)) (m / (4 * (L2 * D))) ≤ R₀ / (4 * D) :=
      min_le_left _ _
    have hη1 : min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
        (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D))))
        ≤ R₀ / (8 * D) := min_le_left _ _
    have hDr : D * min (R₀ / (4 * D)) (m / (4 * (L2 * D))) ≤ R₀ / 4 := by
      have hle : D * min (R₀ / (4 * D)) (m / (4 * (L2 * D)))
          ≤ D * (R₀ / (4 * D)) :=
        mul_le_mul_of_nonneg_left hr1 hDnn
      have heq : D * (R₀ / (4 * D)) = R₀ / 4 := by
        field_simp
      linarith [hle, heq]
    have hDη : D * min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
        (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D))))
        ≤ R₀ / 8 := by
      have hle : D * min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
          (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D))))
          ≤ D * (R₀ / (8 * D)) :=
        mul_le_mul_of_nonneg_left hη1 hDnn
      have heq : D * (R₀ / (8 * D)) = R₀ / 8 := by
        field_simp
      linarith [hle, heq]
    have hexpand : D * (min (R₀ / (4 * D)) (m / (4 * (L2 * D))) +
        2 * min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
        (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D)))))
        = D * min (R₀ / (4 * D)) (m / (4 * (L2 * D))) +
        2 * (D * min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
        (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D))))) := by
      ring
    linarith [hexpand, hDr, hDη, hR]
  · have hr1 : min (R₀ / (4 * D)) (m / (4 * (L2 * D))) ≤ R₀ / (4 * D) :=
      min_le_left _ _
    have hη1 : min (R₀ / (8 * D)) (min ((m * min (R₀ / (4 * D))
        (m / (4 * (L2 * D)))) / (4 * (L1 * D))) (m / (8 * (L2 * D))))
        ≤ R₀ / 8 := by
      have h1 : R₀ / (8 * D) ≤ R₀ / 8 := by
        rw [show R₀ / (8 * D) = (R₀ / 8) / D by ring]
        exact div_le_self (by positivity) hD
      exact (min_le_left _ _).trans h1
    have hr4 : min (R₀ / (4 * D)) (m / (4 * (L2 * D))) ≤ R₀ / 4 := by
      have h1 : R₀ / (4 * D) ≤ R₀ / 4 := by
        have heq : R₀ / (4 * D) = (R₀ / 4) / D := by ring
        rw [heq]
        exact div_le_self (by positivity) hD
      exact (min_le_left _ _).trans h1
    linarith [hr4, hη1]
  · set r : ℝ := min (R₀ / (4 * D)) (m / (4 * (L2 * D))) with hrdef
    have hη2 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) ≤ (m * r) / (4 * (L1 * D)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hK : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (4 * (L1 * D)) ≤ m * r := by
      have h := (le_div_iff₀ hK1).mp hη2
      linarith [h]
    have e : L1 * (D * min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D))))) =
        min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (L1 * D) := by ring
    have e2 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (4 * (L1 * D)) =
        4 * (min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (L1 * D)) := by ring
    have hrpos : (0 : ℝ) < r := by rw [hrdef]; exact lt_min (by positivity) (by positivity)
    have h4 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (L1 * D) ≤ m * r / 4 := by linarith [hK, e2]
    have hpos : (0 : ℝ) < m * r := mul_pos hm hrpos
    rw [e]
    calc (min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D))))) * (L1 * D)
        ≤ m * r / 4 := h4
      _ < m / 2 * r := by linarith [hpos]
  · set r : ℝ := min (R₀ / (4 * D)) (m / (4 * (L2 * D))) with hrdef
    have hr2 : r ≤ m / (4 * (L2 * D)) := min_le_right _ _
    have hη3 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) ≤ m / (8 * (L2 * D)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hKr : r * (4 * (L2 * D)) ≤ m := by
      have h := (le_div_iff₀ hK2).mp hr2
      linarith [h]
    have hKη : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
        (m / (8 * (L2 * D)))) * (8 * (L2 * D)) ≤ m := by
      have h := (le_div_iff₀ h8K2).mp hη3
      linarith [h]
    have hfin : L2 * (D * (r + 2 * min (R₀ / (8 * D))
        (min ((m * r) / (4 * (L1 * D))) (m / (8 * (L2 * D)))))) =
        (r * (L2 * D)) + 2 * (min (R₀ / (8 * D))
        (min ((m * r) / (4 * (L1 * D))) (m / (8 * (L2 * D)))) *
        (L2 * D)) := by ring
    have hgoal : L2 * (D * (r + 2 * min (R₀ / (8 * D))
        (min ((m * r) / (4 * (L1 * D))) (m / (8 * (L2 * D))))))
        ≤ m / 2 := by
      have e : L2 * (D * (r + 2 * min (R₀ / (8 * D))
          (min ((m * r) / (4 * (L1 * D))) (m / (8 * (L2 * D)))))) =
          (r * (L2 * D)) + 2 * (min (R₀ / (8 * D))
          (min ((m * r) / (4 * (L1 * D))) (m / (8 * (L2 * D)))) *
          (L2 * D)) := by ring
      have e2 : r * (4 * (L2 * D)) = 4 * (r * (L2 * D)) := by ring
      have e3 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
          (m / (8 * (L2 * D)))) * (8 * (L2 * D)) =
          8 * (min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
          (m / (8 * (L2 * D)))) * (L2 * D)) := by
        ring
      have hr4 : r * (L2 * D) ≤ m / 4 := by linarith [hKr, e2]
      have hη4 : min (R₀ / (8 * D)) (min ((m * r) / (4 * (L1 * D)))
          (m / (8 * (L2 * D)))) * (L2 * D) ≤ m / 8 := by linarith [hKη, e3]
      linarith [e, hr4, hη4]
    exact hgoal

#print axioms Hilbert16.BoxKernels.exists_frame_root_tolerance

/-- Transverse diagonal package at a persisted origin root (nonzero time exponent).

The persisted origin root feeds the transverse assembly: the retained
half margin gives a nonvanishing state-slice derivative, and with the
doubled-slice membership, the root equation, and nonzero clock power the
transverse diagonal package fires with analytic diagonal and invariant
functions. These are the inputs of the logarithmic correction.
Source: 10-terminal.tex:266–280. -/
theorem simple_nonzero_transverse_package
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (zc : ℝ)
    (hzeroX : N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      zc = 0)
    (hmarginX : F.regularMargin ≤ |deriv (N.factor.value
      (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1))
      zc|)
    (r ε' : ℝ) (hr : 0 < r) (hε' : 0 ≤ ε')
    (hclose : |(P.coordinate x).2 - zc| ≤ ε')
    (hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ ε')
    (hpow : N.clockPower ≠ 0)
    (hinner : (F.argumentCountBound : ℝ) * (r + 2 * ε')
      ≤ N.factor.radius / 2)
    (hΔroom : r + ε' ≤ F.room)
    (hsmall_arith : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε')
        < F.regularMargin / 2 * r)
    (hvar_arith : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε'))
        ≤ F.regularMargin / 2) :
    ∃ R H S : Space N.profiles.count → ℝ,
      AnalyticAt ℝ R 0 ∧
      AnalyticAt ℝ H 0 ∧
      AnalyticAt ℝ S 0 ∧
      AnalyticAt ℝ (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ∧
      (∀ᶠ x_1 in 𝓝 (0 : Space N.profiles.count),
        (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) x_1 =
            (N.clockPower : ℝ) * H x_1 +
          fderiv ℝ H x_1
            (Hilbert16.TerminalModels.eulerDirection
              (fun j => (N.profiles.clockPower j : ℝ)) x_1) +
          S x_1 ∧
        fderiv ℝ S x_1
            (Hilbert16.TerminalModels.eulerDirection
              (fun j => (N.profiles.clockPower j : ℝ)) x_1) =
          -(N.clockPower : ℝ) * S x_1) ∧
      (N.clockPower = 0 → H 0 = 0) ∧
      S 0 = 0 ∧
      (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 =
          (N.clockPower : ℝ) * H 0 ∧
      H 0 = (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 /
          (N.clockPower : ℝ) ∧
      (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ≠ 0 := by
  set p : Space a := fun j => x (Fin.castAdd 2 j) with hp
  obtain ⟨z₀, hz₀mem, hzero, hmargin, hdist, hdoubled⟩ :=
    exists_origin_root_of_realized_root N F hF hx zc r ε' hr hε'
      hX hclose hzeroX hmarginX hinner hΔroom hsmall_arith hvar_arith
  have hm : (0 : ℝ) < F.regularMargin := F.regularMargin_positive
  have hne : deriv (fun z => N.factor.value p 0 z) z₀ ≠ 0 := by
    intro hcon
    rw [hcon, abs_zero] at hmargin
    linarith [half_pos hm]
  exact framed_origin_transverse_diagonal N p z₀ hdoubled hzero hne hpow

#print axioms Hilbert16.BoxKernels.simple_nonzero_transverse_package

/-- Transverse invariant package at a persisted origin root (zero time exponent).

The same persisted origin root feeds the zero-exponent route: the joint
moving-root linearizer, the descended profile root, and the joint
transverse-derivative map assemble the analytic composed transverse
function, on which the zero-rate diagonal invariant fires at the origin.
These are the inputs of the profile change of variables.
Source: 10-terminal.tex:220–264. -/
theorem simple_zero_transverse_invariant
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hF : N.factor.FitsFrame F)
    {x : Space (a + 2)} (hx : x ∈ P.region)
    (zc : ℝ)
    (hzeroX : N.factor.value (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
      zc = 0)
    (hmarginX : F.regularMargin ≤ |deriv (N.factor.value
      (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1))
      zc|)
    (r ε' : ℝ) (hr : 0 < r) (hε' : 0 ≤ ε')
    (hclose : |(P.coordinate x).2 - zc| ≤ ε')
    (hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ ε')
    (hpow0 : N.clockPower = 0)
    (hinner : (F.argumentCountBound : ℝ) * (r + 2 * ε')
      ≤ N.factor.radius / 2)
    (hΔroom : r + ε' ≤ F.room)
    (hsmall_arith : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε')
        < F.regularMargin / 2 * r)
    (hvar_arith : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε'))
        ≤ F.regularMargin / 2) :
    ∃ R H S : Space N.profiles.count → ℝ,
      AnalyticAt ℝ R 0 ∧
      AnalyticAt ℝ H 0 ∧
      AnalyticAt ℝ S 0 ∧
      AnalyticAt ℝ (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ∧
      (∀ᶠ x_1 in 𝓝 (0 : Space N.profiles.count),
        (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) x_1 =
          fderiv ℝ H x_1
            (Hilbert16.TerminalModels.eulerDirection
              (fun j => (N.profiles.clockPower j : ℝ)) x_1) +
          S x_1 ∧
        fderiv ℝ S x_1
            (Hilbert16.TerminalModels.eulerDirection
              (fun j => (N.profiles.clockPower j : ℝ)) x_1) = 0) ∧
      H 0 = 0 ∧
      S 0 = (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value (fun j => x (Fin.castAdd 2 j))
            (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ∧
      S 0 ≠ 0 := by
  set p : Space a := fun j => x (Fin.castAdd 2 j) with hp
  obtain ⟨z₀, hz₀mem, hzero, hmargin, hdist, hdoubled⟩ :=
    exists_origin_root_of_realized_root N F hF hx zc r ε' hr hε'
      hX hclose hzeroX hmarginX hinner hΔroom hsmall_arith hvar_arith
  have hm : (0 : ℝ) < F.regularMargin := F.regularMargin_positive
  have hne : deriv (fun z => N.factor.value p 0 z) z₀ ≠ 0 := by
    intro hcon
    rw [hcon, abs_zero] at hmargin
    linarith [half_pos hm]
  set w₀ : Space (N.profiles.count + 1) :=
    Fin.snoc (0 : Space N.profiles.count) z₀ with hw₀
  have hfun : (fun j : Fin N.profiles.count => w₀ j.castSucc) =
      (0 : Space N.profiles.count) := by
    funext j
    simp only [hw₀, Fin.snoc_castSucc]
  have hlast : w₀ (Fin.last N.profiles.count) = z₀ := by
    simp only [hw₀, Fin.snoc_last]
  have hmemW : ((fun j : Fin N.profiles.count => w₀ j.castSucc),
      w₀ (Fin.last N.profiles.count)) ∈ powerFactorSlice N p := by
    rw [hfun, hlast]
    exact hdoubled
  have hzeroW : N.factor.value p (fun j : Fin N.profiles.count => w₀ j.castSucc)
      (w₀ (Fin.last N.profiles.count)) = 0 := by
    rw [hfun, hlast]
    exact hzero
  have hneW : deriv (fun z => N.factor.value p
      (fun j : Fin N.profiles.count => w₀ j.castSucc) z)
      (w₀ (Fin.last N.profiles.count)) ≠ 0 := by
    rw [hfun, hlast]
    exact hne
  obtain ⟨jroot, _ψ, hrootA, _hψA, hroot0, _hignore, _hψiff, _hlin⟩ :=
    joint_moving_root_linearizer N p w₀ hmemW hzeroW hneW
  have hD : AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => u j.castSucc)
          (u (Fin.last N.profiles.count))) w
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) w₀ :=
    joint_transverse_deriv_analytic N p w₀ hmemW
  have hpt0 : (Fin.snoc (0 : Space N.profiles.count) z₀ :
      Space (N.profiles.count + 1)) = w₀ := hw₀.symm
  obtain ⟨hR, hRval⟩ :=
    analytic_profile_root_of_joint N jroot w₀ hrootA 0 z₀ hpt0
  have hptR : (Fin.snoc (0 : Space N.profiles.count)
      ((fun Y : Space N.profiles.count =>
        jroot ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) 0) :
      Space (N.profiles.count + 1)) = w₀ := by
    have hbeta : (fun Y : Space N.profiles.count =>
        jroot ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) 0 =
        jroot ((Fin.snoc (0 : Space N.profiles.count) z₀ :
          Space (N.profiles.count + 1))) := rfl
    rw [hbeta, hpt0, hroot0, hlast]
  have hc : ∀ j, (N.profiles.clockPower j : ℝ) *
      (0 : Space N.profiles.count) j = 0 := fun j => by simp
  have hbA := transverse_comp_analytic N _ w₀ hD _ 0 hR hptR
  obtain ⟨H, S, hH, hS, hid, hHz⟩ :=
    framed_diagonal_decomposition_at_rates N _ 0 hbA hc
  have hlamR : (N.clockPower : ℝ) = 0 := by exact_mod_cast hpow0
  have hid' : (∀ᶠ x_1 in 𝓝 (0 : Space N.profiles.count),
      (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y ((fun Y_1 : Space N.profiles.count =>
            jroot ((Fin.snoc Y_1 z₀ :
              Space (N.profiles.count + 1)))) Y) :
            Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) x_1 =
        fderiv ℝ H x_1
          (Hilbert16.TerminalModels.eulerDirection
            (fun j => (N.profiles.clockPower j : ℝ)) x_1) +
        S x_1 ∧
      fderiv ℝ S x_1
          (Hilbert16.TerminalModels.eulerDirection
            (fun j => (N.profiles.clockPower j : ℝ)) x_1) = 0) := by
    filter_upwards [hid] with x hx
    obtain ⟨h1, h2⟩ := hx
    rw [hlamR, zero_mul, zero_add] at h1
    rw [hlamR, neg_zero, zero_mul] at h2
    exact ⟨h1, h2⟩
  have hHzc : H 0 = 0 := hHz hpow0
  have hdir : Hilbert16.TerminalModels.eulerDirection
      (fun j => (N.profiles.clockPower j : ℝ))
      (0 : Space N.profiles.count) = 0 := by
    funext j
    simp [Hilbert16.TerminalModels.eulerDirection]
  have hSc : S 0 = (fun Y : Space N.profiles.count =>
      fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count)))
        ((Fin.snoc Y ((fun Y_1 : Space N.profiles.count =>
          jroot ((Fin.snoc Y_1 z₀ :
            Space (N.profiles.count + 1)))) Y) :
          Space (N.profiles.count + 1)))
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) 0 := by
    have hpair := hid'.self_of_nhds
    have h1 := hpair.1
    rw [hdir, map_zero, zero_add] at h1
    exact h1.symm
  have hDne := joint_transverse_deriv_ne_zero N p w₀ hmemW hneW
  have hbval := transverse_comp_value N
    (fun w : Space (N.profiles.count + 1) =>
      fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => u j.castSucc)
          (u (Fin.last N.profiles.count))) w
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)))
    (fun Y : Space N.profiles.count =>
      jroot ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))) 0 w₀ hptR
  have hEq : S 0 =
      (fun w : Space (N.profiles.count + 1) =>
        fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => u j.castSucc)
            (u (Fin.last N.profiles.count))) w
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) w₀ :=
    hSc.trans hbval
  have hSne : S 0 ≠ 0 := by
    intro hcon
    exact hDne (hEq.symm.trans hcon)
  exact ⟨(fun Y : Space N.profiles.count =>
    jroot ((Fin.snoc Y z₀ : Space (N.profiles.count + 1)))),
    H, S, hR, hH, hS, hbA, hid', hHzc, hSc, hSne⟩

#print axioms Hilbert16.BoxKernels.simple_zero_transverse_invariant

/-- Uniform transverse setup for the nonzero simple-root hole.

From the catalog simple-root hypothesis, the frame-only tolerance gives a
uniform `ηt`: every region point of a box with `ε ≤ ηt` carries the full
transverse diagonal package at a persisted origin root. The realized
profile bound and root closeness come from `N.profile_small` and the
hypothesis; the four smallness inputs by monotonicity from the tolerance.
Source: 10-terminal.tex:266–280. -/
theorem simple_nonzero_transverse_uniform
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow : N.clockPower ≠ 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ R H S : Space N.profiles.count → ℝ,
        AnalyticAt ℝ R 0 ∧
        AnalyticAt ℝ H 0 ∧
        AnalyticAt ℝ S 0 ∧
        AnalyticAt ℝ (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 ∧
        (∀ᶠ x_1 in 𝓝 (0 : Space N.profiles.count),
          (fun Y : Space N.profiles.count =>
            fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
              N.factor.value (fun j => x (Fin.castAdd 2 j))
                (fun j => w j.castSucc)
                (w (Fin.last N.profiles.count)))
              ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
              (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
                Space (N.profiles.count + 1))) x_1 =
              (N.clockPower : ℝ) * H x_1 +
            fderiv ℝ H x_1
              (Hilbert16.TerminalModels.eulerDirection
                (fun j => (N.profiles.clockPower j : ℝ)) x_1) +
            S x_1 ∧
          fderiv ℝ S x_1
              (Hilbert16.TerminalModels.eulerDirection
                (fun j => (N.profiles.clockPower j : ℝ)) x_1) =
            -(N.clockPower : ℝ) * S x_1) ∧
        (N.clockPower = 0 → H 0 = 0) ∧
        S 0 = 0 ∧
        (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 =
            (N.clockPower : ℝ) * H 0 ∧
        H 0 = (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 /
            (N.clockPower : ℝ) ∧
        (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 ≠ 0 := by
  have hD : (1 : ℝ) ≤ (F.argumentCountBound : ℝ) := by
    have h1 : 1 ≤ F.argumentCountBound := by
      have h := hFfact.1
      omega
    exact_mod_cast h1
  have hDnn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ) := by
    have h := hFfact.1
    have h1 : 0 ≤ F.argumentCountBound := Nat.zero_le _
    exact_mod_cast h1
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hL1nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (2 * F.analyticBound / F.room) := by positivity
  have hL2nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (16 * F.analyticBound / F.room ^ 2) := by positivity
  obtain ⟨root, hpt, hroom⟩ := hsimple
  obtain ⟨r, ηt, hr, hη, hη8, hinnerT, hΔT, hsT, hvT⟩ :=
    exists_frame_root_tolerance F hD
  refine ⟨ηt, hη, fun {x} hx hε => ?_⟩
  have h1 := hpt x hx
  obtain ⟨hzeroX, hmarginX, hcloseLt, horig0, horigmargin⟩ := h1
  have hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ ε := fun j =>
    le_of_lt (N.profile_small x hx j)
  have hclose : |(P.coordinate x).2 -
      root (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1 1)| ≤ ε :=
    le_of_lt hcloseLt
  have hinner : (F.argumentCountBound : ℝ) * (r + 2 * ε)
      ≤ N.factor.radius / 2 := by
    have hmono : (F.argumentCountBound : ℝ) * (r + 2 * ε)
        ≤ (F.argumentCountBound : ℝ) * (r + 2 * ηt) :=
      mul_le_mul_of_nonneg_left (by linarith) hDnn
    have hR : F.room ≤ N.factor.radius := hFfact.2.2
    linarith [hmono, hinnerT N.factor.radius hR]
  have hΔroom : r + ε ≤ F.room := by linarith [hΔT]
  have hsmall_arith : (F.argumentCountBound : ℝ)
      * (2 * F.analyticBound / F.room) *
      ((F.argumentCountBound : ℝ) * ε)
      < F.regularMargin / 2 * r := by
    have hmono : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε)
        ≤ (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ηt) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hε hDnn) hL1nn
    linarith [hmono, hsT]
  have hvar_arith : (F.argumentCountBound : ℝ)
      * (16 * F.analyticBound / F.room ^ 2) *
      ((F.argumentCountBound : ℝ) * (r + 2 * ε))
      ≤ F.regularMargin / 2 := by
    have hmono : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε))
        ≤ (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ηt)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hDnn) hL2nn
    linarith [hmono, hvT]
  exact simple_nonzero_transverse_package N F hFfact hx
    (root (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1 1))
    hzeroX hmarginX r ε hr hε0.le hclose hX hpow
    hinner hΔroom hsmall_arith hvar_arith

#print axioms Hilbert16.BoxKernels.simple_zero_transverse_invariant
#print axioms Hilbert16.BoxKernels.simple_nonzero_transverse_uniform

/-- Uniform transverse setup for the zero simple-root hole.

Same tolerance-plus-feed assembly as the nonzero hole, ending with the
zero-rate diagonal invariant package at a persisted origin root.
Source: 10-terminal.tex:220–264. -/
theorem simple_zero_transverse_uniform
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow0 : N.clockPower = 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ R H S : Space N.profiles.count → ℝ,
        AnalyticAt ℝ R 0 ∧
        AnalyticAt ℝ H 0 ∧
        AnalyticAt ℝ S 0 ∧
        AnalyticAt ℝ (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 ∧
        (∀ᶠ x_1 in 𝓝 (0 : Space N.profiles.count),
          (fun Y : Space N.profiles.count =>
            fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
              N.factor.value (fun j => x (Fin.castAdd 2 j))
                (fun j => w j.castSucc)
                (w (Fin.last N.profiles.count)))
              ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
              (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
                Space (N.profiles.count + 1))) x_1 =
            fderiv ℝ H x_1
              (Hilbert16.TerminalModels.eulerDirection
                (fun j => (N.profiles.clockPower j : ℝ)) x_1) +
            S x_1 ∧
          fderiv ℝ S x_1
              (Hilbert16.TerminalModels.eulerDirection
                (fun j => (N.profiles.clockPower j : ℝ)) x_1) = 0) ∧
        H 0 = 0 ∧
        S 0 = (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value (fun j => x (Fin.castAdd 2 j))
              (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) 0 ∧
      S 0 ≠ 0 := by
  have hD : (1 : ℝ) ≤ (F.argumentCountBound : ℝ) := by
    have h1 : 1 ≤ F.argumentCountBound := by
      have h := hFfact.1
      omega
    exact_mod_cast h1
  have hDnn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ) := by
    have h := hFfact.1
    have h1 : 0 ≤ F.argumentCountBound := Nat.zero_le _
    exact_mod_cast h1
  have hBF : (0 : ℝ) < F.analyticBound := F.analyticBound_positive
  have hRF : (0 : ℝ) < F.room := F.room_positive
  have hL1nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (2 * F.analyticBound / F.room) := by positivity
  have hL2nn : (0 : ℝ) ≤ (F.argumentCountBound : ℝ)
      * (16 * F.analyticBound / F.room ^ 2) := by positivity
  obtain ⟨root, hpt, hroom⟩ := hsimple
  obtain ⟨r, ηt, hr, hη, hη8, hinnerT, hΔT, hsT, hvT⟩ :=
    exists_frame_root_tolerance F hD
  refine ⟨ηt, hη, fun {x} hx hε => ?_⟩
  have h1 := hpt x hx
  obtain ⟨hzeroX, hmarginX, hcloseLt, horig0, horigmargin⟩ := h1
  have hX : ∀ j, |N.profiles.value (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1 1 j| ≤ ε := fun j =>
    le_of_lt (N.profile_small x hx j)
  have hclose : |(P.coordinate x).2 -
      root (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j))
          (P.coordinate x).1 1)| ≤ ε :=
    le_of_lt hcloseLt
  have hinner : (F.argumentCountBound : ℝ) * (r + 2 * ε)
      ≤ N.factor.radius / 2 := by
    have hmono : (F.argumentCountBound : ℝ) * (r + 2 * ε)
        ≤ (F.argumentCountBound : ℝ) * (r + 2 * ηt) :=
      mul_le_mul_of_nonneg_left (by linarith) hDnn
    have hR : F.room ≤ N.factor.radius := hFfact.2.2
    linarith [hmono, hinnerT N.factor.radius hR]
  have hΔroom : r + ε ≤ F.room := by linarith [hΔT]
  have hsmall_arith : (F.argumentCountBound : ℝ)
      * (2 * F.analyticBound / F.room) *
      ((F.argumentCountBound : ℝ) * ε)
      < F.regularMargin / 2 * r := by
    have hmono : (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ε)
        ≤ (F.argumentCountBound : ℝ)
        * (2 * F.analyticBound / F.room) *
        ((F.argumentCountBound : ℝ) * ηt) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hε hDnn) hL1nn
    linarith [hmono, hsT]
  have hvar_arith : (F.argumentCountBound : ℝ)
      * (16 * F.analyticBound / F.room ^ 2) *
      ((F.argumentCountBound : ℝ) * (r + 2 * ε))
      ≤ F.regularMargin / 2 := by
    have hmono : (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ε))
        ≤ (F.argumentCountBound : ℝ)
        * (16 * F.analyticBound / F.room ^ 2) *
        ((F.argumentCountBound : ℝ) * (r + 2 * ηt)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) hDnn) hL2nn
    linarith [hmono, hvT]
  exact simple_zero_transverse_invariant N F hFfact hx
    (root (fun j => x (Fin.castAdd 2 j))
      (N.profiles.value (fun j => x (Fin.castAdd 2 j))
        (P.coordinate x).1 1))
    hzeroX hmarginX r ε hr hε0.le hclose hX hpow0
    hinner hΔroom hsmall_arith hvar_arith

#print axioms Hilbert16.BoxKernels.simple_zero_transverse_uniform

/-- Power-corrected diagonal inputs for the nonzero simple-root hole.

The transverse package yields analytic diagonal and invariant functions
with the pinned center values; the diagonal value is nonzero (pinned
constant over nonzero rate), so the power correction fires, giving the
positive analytic factor `h` with the diagonal power equation near the
origin. These are the inputs of the Euler key identity and the clock
Jacobian.
Source: 10-terminal.tex:281–310. -/
theorem simple_nonzero_power_correction
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow : N.clockPower ≠ 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ H S h : Space N.profiles.count → ℝ,
        AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ S 0 ∧ AnalyticAt ℝ h 0 ∧
        h 0 = 1 ∧ (∀ᶠ X in 𝓝 (0 : Space N.profiles.count), 0 < h X) ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
          H X = H 0 * (h X) ^ (N.clockPower : ℝ) +
            S X * Real.log (h X)) ∧
        S 0 = 0 ∧ H 0 ≠ 0 := by
  obtain ⟨ηt, hη, hsetup⟩ :=
    simple_nonzero_transverse_uniform N F hFprof hFfact hsimple hpow hε0
  refine ⟨ηt, hη, fun hx hε => ?_⟩
  obtain ⟨R, H, S, hR, hH, hS, hbA, hid, hHz, hSc, hfc, hHc, hbne⟩ :=
    hsetup hx hε
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hpow
  have hH0 : H 0 ≠ 0 := by
    rw [hHc]
    exact div_ne_zero hbne hlamR
  obtain ⟨h, hh, hh0, hpos, hpow_eq⟩ :=
    analytic_profile_power_correction H S hH hS hSc hH0 _ hlamR
  exact ⟨H, S, h, hH, hS, hh, hh0, hpos, hpow_eq, hSc, hH0⟩

#print axioms Hilbert16.BoxKernels.simple_nonzero_power_correction

/-- Identity Jacobian of the zero-hole profile change of variables.

The uniform invariant package supplies analytic `H`, `S` with `H 0 = 0`
and `S 0 ≠ 0`, so the profile map has identity Jacobian at the origin:
the input of the analytic inverse giving the corrected chart.
Source: 10-terminal.tex:240–264. -/
theorem simple_zero_jacobian_identity
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow0 : N.clockPower = 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ H S : Space N.profiles.count → ℝ,
        AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ S 0 ∧ S 0 ≠ 0 ∧ H 0 = 0 ∧
        fderiv ℝ (fun X : Space N.profiles.count => fun j =>
          X j * Real.exp ((N.profiles.clockPower j : ℝ) * (H X / S X)))
          (0 : Space N.profiles.count) =
          ContinuousLinearMap.id ℝ (Space N.profiles.count) := by
  obtain ⟨ηt, hη, hsetup⟩ :=
    simple_zero_transverse_uniform N F hFprof hFfact hsimple hpow0 hε0
  refine ⟨ηt, hη, fun hx hε => ?_⟩
  obtain ⟨R, H, S, hR, hH, hS, hbA, hid, hHz, hSc, hSne⟩ := hsetup hx hε
  have hjac := profile_map_jacobian_at_origin H S
    (fun j => (N.profiles.clockPower j : ℝ)) hH hS hHz hSne
  exact ⟨H, S, hH, hS, hSne, hHz, hjac⟩

#print axioms Hilbert16.BoxKernels.simple_zero_jacobian_identity

/-- Analytic local inverse of the zero-hole profile change of variables.

The identity Jacobian plus analyticity feed the analytic inverse function
theorem, giving the local inverse with both composition identities near
the origin: the corrected chart for the zero-exponent catalog.
Source: 10-terminal.tex:240–264. -/
theorem simple_zero_profile_inverse
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow0 : N.clockPower = 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ H S : Space N.profiles.count → ℝ,
      ∃ g : Space N.profiles.count → Space N.profiles.count,
        AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ S 0 ∧ S 0 ≠ 0 ∧ H 0 = 0 ∧
        AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
          g ((fun Y : Space N.profiles.count => fun j =>
            Y j * Real.exp ((N.profiles.clockPower j : ℝ) *
              (H Y / S Y))) X) = X) ∧
        (∀ᶠ Y in 𝓝 (0 : Space N.profiles.count),
          (fun X : Space N.profiles.count => fun j =>
            X j * Real.exp ((N.profiles.clockPower j : ℝ) *
              (H X / S X))) (g Y) = Y) := by
  obtain ⟨ηt, hη, hsetup⟩ :=
    simple_zero_jacobian_identity N F hFprof hFfact hsimple hpow0 hε0
  refine ⟨ηt, hη, fun hx hε => ?_⟩
  obtain ⟨H, S, hH, hS, hSne, hHz, hjac⟩ := hsetup hx hε
  obtain ⟨g, hg, hg0, hleft, hright⟩ := analytic_profile_inverse_at_origin
    H S (fun j => (N.profiles.clockPower j : ℝ)) hH hS hHz hSne
  exact ⟨H, S, g, hH, hS, hSne, hHz, hg, hg0, hleft, hright⟩

#print axioms Hilbert16.BoxKernels.simple_zero_profile_inverse

/-- Euler key identity near the origin from diagonal and power data.

The diagonal identities, the power equation, positivity, and analyticity
all hold eventually near the origin; intersecting them gives, at each
nearby point, the derivative data, the pointwise identities, and the
power equation on a neighborhood of that point, which is exactly what
the Euler key identity consumes. Its multiplied-through form feeds the
clock Jacobian.
Source: 10-terminal.tex:281–310. -/
theorem key_identity_eventually_of_power_correction
    {n : ℕ} (b H S h : Space n → ℝ) (r : Fin n → ℝ) (lam H0 : ℝ)
    (hH : AnalyticAt ℝ H (0 : Space n)) (hS : AnalyticAt ℝ S (0 : Space n))
    (hh : AnalyticAt ℝ h (0 : Space n))
    (hid : ∀ᶠ X in 𝓝 (0 : Space n),
      (b X = lam * H X + fderiv ℝ H X
        (Hilbert16.TerminalModels.eulerDirection r X) + S X ∧
      fderiv ℝ S X (Hilbert16.TerminalModels.eulerDirection r X) =
        -lam * S X))
    (hpow_eq : ∀ᶠ X in 𝓝 (0 : Space n),
      H X = H0 * (h X) ^ lam + S X * Real.log (h X))
    (hpos : ∀ᶠ X in 𝓝 (0 : Space n), 0 < h X) :
    ∀ᶠ X in 𝓝 (0 : Space n),
      fderiv ℝ h X (Hilbert16.TerminalModels.eulerDirection r X) *
        (H0 * lam * (h X) ^ lam + S X)
      = (b X - S X - lam * H0 * (h X) ^ lam) * h X := by
  obtain ⟨ε₂, hε₂, hpowU⟩ := Metric.eventually_nhds_iff_ball.mp hpow_eq
  have hanalytic : ∀ᶠ X in 𝓝 (0 : Space n),
      AnalyticAt ℝ h X ∧ AnalyticAt ℝ S X := by
    filter_upwards [hh.eventually_analyticAt, hS.eventually_analyticAt]
      with X h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hid, hanalytic, hpos, Metric.ball_mem_nhds _ hε₂]
    with X hXid hXan hXpos hXball
  obtain ⟨hdiagX, hresX⟩ := hXid
  obtain ⟨hhan, hSan⟩ := hXan
  have hheqX : ∀ᶠ Y in 𝓝 X,
      H Y = H0 * (h Y) ^ lam + S Y * Real.log (h Y) := by
    have hU : Metric.ball (0 : Space n) ε₂ ∈ 𝓝 X :=
      isOpen_ball.mem_nhds hXball
    filter_upwards [hU] with Y hY
    exact hpowU Y hY
  exact euler_log_correction_key_identity b H S h r X lam H0
    hhan.differentiableAt hSan.differentiableAt hXpos hdiagX hresX hheqX

#print axioms Hilbert16.BoxKernels.key_identity_eventually_of_power_correction

/-- Eventual clock Jacobian from diagonal and power-correction data.

The eventual key identity plus eventual analyticity, positivity, and a
nonvanishing denominator give, at each nearby profile point, the
differentiability, near-point positivity, and divided key identity the
clock Jacobian consumes.
Source: 10-terminal.tex:282–298. -/
theorem clock_jacobian_eventually_of_diagonal_power
    {n : ℕ} (b H S h : Space n → ℝ) (r : Fin n → ℝ) (lam H0 C τ : ℝ)
    (hH : AnalyticAt ℝ H (0 : Space n)) (hS : AnalyticAt ℝ S (0 : Space n))
    (hh : AnalyticAt ℝ h (0 : Space n))
    (hid : ∀ᶠ X in 𝓝 (0 : Space n),
      (b X = lam * H X + fderiv ℝ H X
        (Hilbert16.TerminalModels.eulerDirection r X) + S X ∧
      fderiv ℝ S X (Hilbert16.TerminalModels.eulerDirection r X) =
        -lam * S X))
    (hpow_eq : ∀ᶠ X in 𝓝 (0 : Space n),
      H X = H0 * (h X) ^ lam + S X * Real.log (h X))
    (hpos : ∀ᶠ X in 𝓝 (0 : Space n), 0 < h X)
    (hb0 : b 0 = lam * H0)
    (hKev : ∀ᶠ X in 𝓝 (0 : Space n),
      H0 * lam * (h X) ^ lam + S X ≠ 0)
    (hτ : 0 < τ) (hC : 0 < C) :
    ∀ᶠ X in 𝓝 (0 : Space n),
      τ * deriv (fun s => Real.log (C * (s * h X) ^ lam)) τ
        + fderiv ℝ (fun Y => Real.log (C * (τ * h Y) ^ lam)) X
          (Hilbert16.TerminalModels.eulerDirection r X)
      = lam * b X / (b 0 * (h X) ^ lam + S X) := by
  have hkey := key_identity_eventually_of_power_correction b H S h r lam H0
    hH hS hh hid hpow_eq hpos
  have hanalytic : ∀ᶠ X in 𝓝 (0 : Space n),
      AnalyticAt ℝ h X ∧ AnalyticAt ℝ S X := by
    filter_upwards [hh.eventually_analyticAt, hS.eventually_analyticAt]
      with X h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hkey, hanalytic, hpos, hKev] with X hXkey hXan hXpos hXK
  obtain ⟨hhan, _hSan⟩ := hXan
  have hposX : ∀ᶠ Y in 𝓝 X, 0 < h Y :=
    (hhan.differentiableAt.continuousAt.tendsto).eventually
      (eventually_gt_nhds hXpos)
  exact clock_jacobian_of_key_identity h r X b S H0 C lam τ
    hhan.differentiableAt hposX hτ hC hXkey hb0 hXK

#print axioms Hilbert16.BoxKernels.clock_jacobian_eventually_of_diagonal_power

/-- The clock-Jacobian denominator stays nonzero near the origin.

At the origin the denominator equals `H0 * lam` (since `h 0 = 1` and
`S 0 = 0`), which is nonzero; continuity of the power correction and
the invariant function spreads this to a neighborhood.
Source: 10-terminal.tex:282–298. -/
theorem denominator_ne_zero_eventually
    {n : ℕ} (h S : Space n → ℝ) (lam H0 : ℝ)
    (hh : ContinuousAt h (0 : Space n))
    (hS : ContinuousAt S (0 : Space n))
    (hh0 : h 0 = 1) (hS0 : S 0 = 0) (hne : H0 * lam ≠ 0) :
    ∀ᶠ X in 𝓝 (0 : Space n), H0 * lam * (h X) ^ lam + S X ≠ 0 := by
  have h1ne : (h 0 : ℝ) ≠ 0 := by
    rw [hh0]
    exact one_ne_zero
  have hrpow : ContinuousAt (fun X : Space n => (h X) ^ lam) 0 :=
    (Real.continuousAt_rpow_const _ _ (Or.inl h1ne)).comp hh
  have hF : ContinuousAt
      (fun X : Space n => H0 * lam * (h X) ^ lam + S X) 0 :=
    (continuousAt_const.mul hrpow).add hS
  have hF0 : (fun X : Space n => H0 * lam * (h X) ^ lam + S X) 0 ≠ 0 := by
    show H0 * lam * ((h 0) ^ lam) + S 0 ≠ 0
    rw [hh0, hS0, Real.one_rpow, mul_one, add_zero]
    exact hne
  exact hF.tendsto.eventually (compl_singleton_mem_nhds hF0)

#print axioms Hilbert16.BoxKernels.denominator_ne_zero_eventually

/-- Per-point eventual clock Jacobian from the catalog hypothesis.

Combining the transverse uniform setup with the power correction, the
denominator nonvanishing, and the key identity gives, at each region
point of a small box, the clock-Jacobian equation eventually near the
profile origin, with the box clock and amplitude as the action
parameters. This is the analytic input of the rescaled-shell cover.
Source: 10-terminal.tex:282–310. -/
theorem simple_nonzero_jacobian_eventually
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow : N.clockPower ≠ 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ R H S h : Space N.profiles.count → ℝ,
        AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ S 0 ∧
        AnalyticAt ℝ h 0 ∧
        h 0 = 1 ∧ S 0 = 0 ∧ H 0 ≠ 0 ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
          (P.coordinate x).1 *
            deriv (fun s => Real.log (N.amplitude
              (fun j => x (Fin.castAdd 2 j)) * (s * h X) ^
              (N.clockPower : ℝ))) (P.coordinate x).1 +
          fderiv ℝ (fun Y => Real.log (N.amplitude
            (fun j => x (Fin.castAdd 2 j)) *
            ((P.coordinate x).1 * h Y) ^ (N.clockPower : ℝ))) X
            (Hilbert16.TerminalModels.eulerDirection
              (fun j => (N.profiles.clockPower j : ℝ)) X)
          = (N.clockPower : ℝ) *
            (fun Y : Space N.profiles.count =>
              fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
                N.factor.value (fun j => x (Fin.castAdd 2 j))
                  (fun j => w j.castSucc)
                  (w (Fin.last N.profiles.count)))
                ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
                (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
                  Space (N.profiles.count + 1))) X /
            ((fun Y : Space N.profiles.count =>
              fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
                N.factor.value (fun j => x (Fin.castAdd 2 j))
                  (fun j => w j.castSucc)
                  (w (Fin.last N.profiles.count)))
                ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
                (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
                  Space (N.profiles.count + 1))) 0 *
              (h X) ^ (N.clockPower : ℝ) + S X)) := by
  obtain ⟨ηt, hη, hsetup⟩ :=
    simple_nonzero_transverse_uniform N F hFprof hFfact hsimple hpow hε0
  refine ⟨ηt, hη, fun {x} hx hε => ?_⟩
  obtain ⟨R, H, S, hR, hH, hS, hbA, hid, hHz, hSc, hfc, hHc, hbne⟩ :=
    hsetup hx hε
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hpow
  have hH0 : H 0 ≠ 0 := by
    rw [hHc]
    exact div_ne_zero hbne hlamR
  obtain ⟨h, hh, hh0, hpos, hpow_eq⟩ :=
    analytic_profile_power_correction H S hH hS hSc hH0 _ hlamR
  have hH0lam : H 0 * (N.clockPower : ℝ) ≠ 0 :=
    mul_ne_zero hH0 hlamR
  have hKev : ∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
      H 0 * (N.clockPower : ℝ) * (h X) ^ (N.clockPower : ℝ) + S X ≠ 0 :=
    denominator_ne_zero_eventually h S _ _ hh.continuousAt hS.continuousAt
      hh0 hSc hH0lam
  have hτ : (0 : ℝ) < (P.coordinate x).1 := P.positive_clock x hx
  have hC : (0 : ℝ) < N.amplitude (fun j => x (Fin.castAdd 2 j)) :=
    N.amplitude_positive x hx
  have hjac := clock_jacobian_eventually_of_diagonal_power
    (fun Y : Space N.profiles.count =>
      fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value (fun j => x (Fin.castAdd 2 j))
          (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count)))
        ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)))
    H S h (fun j => (N.profiles.clockPower j : ℝ)) _ (H 0)
    (N.amplitude (fun j => x (Fin.castAdd 2 j))) (P.coordinate x).1
    hH hS hh hid hpow_eq hpos hfc hKev hτ hC
  exact ⟨R, H, S, h, hR, hH, hS, hh, hh0, hSc, hH0, hjac⟩

#print axioms Hilbert16.BoxKernels.simple_nonzero_jacobian_eventually

/-- Per-point eventual key identity from the catalog hypothesis.

The transverse uniform setup supplies the diagonal identities and
center ratio; the power correction on the same diagonal functions gives
the eventual power equation and positivity; together they feed the
general eventual key identity. The composed transverse function is the
diagonal input `b`.
Source: 10-terminal.tex:281–298. -/
theorem simple_nonzero_key_identity_uniform
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (F : TerminalAnalyticFrame)
    (hFprof : N.profiles.FitsFrame F) (hFfact : N.factor.FitsFrame F)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ,
      (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hpow : N.clockPower ≠ 0)
    (hε0 : 0 < ε) :
    ∃ ηt : ℝ, 0 < ηt ∧ ∀ {x : Space (a + 2)} (hx : x ∈ P.region),
      ε ≤ ηt →
      ∃ R H S h : Space N.profiles.count → ℝ,
        AnalyticAt ℝ R 0 ∧ AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ S 0 ∧
        AnalyticAt ℝ h 0 ∧
        h 0 = 1 ∧ S 0 = 0 ∧ H 0 ≠ 0 ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count), 0 < h X) ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
          H X = H 0 * (h X) ^ (N.clockPower : ℝ) +
            S X * Real.log (h X)) ∧
        (∀ᶠ X in 𝓝 (0 : Space N.profiles.count),
          fderiv ℝ h X (Hilbert16.TerminalModels.eulerDirection
            (fun j => (N.profiles.clockPower j : ℝ)) X) *
            (H 0 * (N.clockPower : ℝ) * (h X) ^ (N.clockPower : ℝ) + S X)
          = ((fun Y : Space N.profiles.count =>
              fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
                N.factor.value (fun j => x (Fin.castAdd 2 j))
                  (fun j => w j.castSucc)
                  (w (Fin.last N.profiles.count)))
                ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
                (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
                  Space (N.profiles.count + 1))) X - S X -
              (N.clockPower : ℝ) * H 0 * (h X) ^ (N.clockPower : ℝ)) *
            h X) := by
  obtain ⟨ηt, hη, hsetup⟩ :=
    simple_nonzero_transverse_uniform N F hFprof hFfact hsimple hpow hε0
  refine ⟨ηt, hη, fun {x} hx hε => ?_⟩
  obtain ⟨R, H, S, hR, hH, hS, hbA, hid, hHz, hSc, hfc, hHc, hbne⟩ :=
    hsetup hx hε
  have hlamR : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hpow
  have hH0 : H 0 ≠ 0 := by
    rw [hHc]
    exact div_ne_zero hbne hlamR
  obtain ⟨h, hh, hh0, hpos, hpow_eq⟩ :=
    analytic_profile_power_correction H S hH hS hSc hH0 _ hlamR
  have hkey := key_identity_eventually_of_power_correction
    (fun Y : Space N.profiles.count =>
      fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value (fun j => x (Fin.castAdd 2 j))
          (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count)))
        ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)))
    H S h (fun j => (N.profiles.clockPower j : ℝ)) _ (H 0)
    hH hS hh hid hpow_eq hpos
  exact ⟨R, H, S, h, hR, hH, hS, hh, hh0, hSc, hH0, hpos, hpow_eq, hkey⟩

#print axioms Hilbert16.BoxKernels.simple_nonzero_key_identity_uniform

end Hilbert16.BoxKernels
