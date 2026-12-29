import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.TerminalModels.StateEuler
import Hilbert16.BoxKernels.OriginRootOfMargin
import Hilbert16.BoxKernels.UniformCauchyBounds
import Hilbert16.TerminalModels.MovingRootLinearization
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

end Hilbert16.BoxKernels
