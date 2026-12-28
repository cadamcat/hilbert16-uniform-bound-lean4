import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.GeneralSwap
import Hilbert16.Preparation.DefinableRationalPowers
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Normalizing the time power of an annulus

For a nonzero rational time power `λ`, the clock `T = τ^λ` is again a prepared
clock on the same region: it is positive, analytic and definable, and its
velocity `λ τ^(λ-1) τ'` does not vanish. In the clock `T` the annulus
`Du = A τ^λ u^m F(X)` reads `Du = (A/λ) T u^m F(X)`, the profiles keep their
values with time powers divided by `λ`, and the factor is unchanged.
Source: 10-terminal.tex:380-384 (`T = τ^λ`), 418-422 (`w₀ ∝ τ^λ`).
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Rational powers of positive analytic functions are analytic. -/
theorem analyticAt_rpow_of_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {x : X} (hg : AnalyticAt ℝ g x) (hpos : 0 < g x) (p : ℝ) :
    AnalyticAt ℝ (fun y => Real.rpow (g y) p) x := by
  have hlog : AnalyticAt ℝ (fun y => Real.log (g y)) x :=
    (analyticAt_log hpos).comp hg
  have hmul : AnalyticAt ℝ (fun y => Real.log (g y) * p) x := by
    have hc : AnalyticAt ℝ (fun _ : X => p) x := analyticAt_const
    exact AnalyticAt.mul (𝕜 := ℝ) (E := X) (A := ℝ) hlog hc
  have hexp : AnalyticAt ℝ (fun y => Real.exp (Real.log (g y) * p)) x := by
    have h := (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := ℝ) _).comp hmul
    simpa [Real.exp_eq_exp_ℝ, Function.comp_def] using h
  have hev : (fun y => Real.exp (Real.log (g y) * p)) =ᶠ[𝓝 x]
      fun y => Real.rpow (g y) p := by
    filter_upwards [hg.continuousAt (isOpen_Ioi.mem_nhds hpos)] with y hy
    exact (Real.rpow_def_of_pos hy p).symm
  exact hexp.congr hev

/-- The linear map `(s, t) ↦ (α s, t)`. -/
def firstScaleL (α : ℝ) : Plane →L[ℝ] Plane :=
  (α • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem firstScaleL_bijective {α : ℝ} (hα : α ≠ 0) : Function.Bijective (firstScaleL α) := by
  refine ⟨fun w w' h => ?_, fun w => ⟨(α⁻¹ * w.1, w.2), ?_⟩⟩
  · simp only [firstScaleL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hα h.1) h.2
  · simp only [firstScaleL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]

section Piece

variable (P : ScalarIdentityPiece A) (c : ℚ)

/-- The clock velocity after the clock change `T = τ^c`. -/
def powClockVelocity (x : Space (a + 2)) : ℝ :=
  (c : ℝ) * Real.rpow (P.coordinate x).1 ((c : ℝ) - 1) * P.clockVelocity x

/-- The scalar field after the clock change `T = τ^c`. -/
def powClockScalar (p : Space a) (w : Plane) : ℝ :=
  P.scalar p (Real.rpow w.1 ((c : ℝ)⁻¹), w.2) / (c : ℝ)

variable {P c}

theorem powClock_hasFDerivAt (hc : c ≠ 0) (p : Space a) (z : Plane)
    (hz : Fin.append p (planeCoordinates z) ∈ P.region) :
    HasFDerivAt (fun w : Plane =>
        (Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (c : ℝ),
          (P.coordinate (Fin.append p (planeCoordinates w))).2))
      ((firstScaleL ((c : ℝ) *
          Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1 ((c : ℝ) - 1))).comp
        (fderiv ℝ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) z)) z := by
  set g := fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)) with hg
  have hD : HasFDerivAt g (fderiv ℝ g z) z :=
    (P.coordinate_analytic p z hz).differentiableAt.hasFDerivAt
  have hpos : 0 < (g z).1 := P.positive_clock _ hz
  have h1 : HasFDerivAt (fun w => (g w).1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z)) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hD
  have h2 : HasFDerivAt (fun w => (g w).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z)) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z hD
  have h1' := h1.rpow_const (p := (c : ℝ)) (Or.inl hpos.ne')
  have h := h1'.prodMk h2
  convert h using 1
  ext w <;> simp [firstScaleL, smul_eq_mul, mul_assoc] <;> exact Or.inl (Or.inl rfl)

/-- The piece with clock `τ^c` for a nonzero rational `c`. -/
def powClockPiece (hc : c ≠ 0) : ScalarIdentityPiece A where
  region := P.region
  region_fiber_open := P.region_fiber_open
  region_definable := P.region_definable
  coordinate := fun x => (Real.rpow (P.coordinate x).1 (c : ℝ), (P.coordinate x).2)
  coordinate_analytic := by
    intro p z hz
    have h := P.coordinate_analytic p z hz
    have hpos : 0 < (P.coordinate (Fin.append p (planeCoordinates z))).1 :=
      P.positive_clock _ hz
    exact (analyticAt_rpow_of_pos (analyticAt_fst.comp h) hpos _).prod (analyticAt_snd.comp h)
  coordinate_definable := by
    intro j
    fin_cases j
    · have h := P.coordinate_definable 0
      simp only [Fin.isValue, ite_true] at h
      have h' := Hilbert16.Preparation.GloballySubanalyticOn.rpow_rat_of_pos h
        P.region_definable (fun x hx => P.positive_clock x hx) c
      simpa using h'
    · have h := P.coordinate_definable 1
      simp only [Fin.isValue, one_ne_zero, ite_false] at h
      simpa using h
  chart_regular := by
    intro p z hz
    rw [(powClock_hasFDerivAt hc p z hz).fderiv]
    have hpos : 0 < (P.coordinate (Fin.append p (planeCoordinates z))).1 :=
      P.positive_clock _ hz
    have hα : (c : ℝ) * Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1
        ((c : ℝ) - 1) ≠ 0 :=
      mul_ne_zero (Rat.cast_ne_zero.mpr hc) (Real.rpow_pos_of_pos hpos _).ne'
    exact (firstScaleL_bijective hα).comp (P.chart_regular p z hz)
  chart_injective := by
    intro p z hz z' hz' h
    apply P.chart_injective p hz hz'
    simp only [Prod.mk.injEq] at h
    have h1 := Real.rpow_left_injOn (Rat.cast_ne_zero.mpr hc)
      (le_of_lt (P.positive_clock _ hz)) (le_of_lt (P.positive_clock _ hz')) h.1
    exact Prod.ext h1 h.2
  positive_clock := fun x hx => Real.rpow_pos_of_pos (P.positive_clock x hx) _
  scalar := powClockScalar P c
  clockVelocity := powClockVelocity P c
  clock_velocity := by
    intro p z hx
    have e : (fun w : Plane =>
        (Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (c : ℝ),
          (P.coordinate (Fin.append p (planeCoordinates w))).2).1) =
        (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (fun w : Plane =>
        (Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (c : ℝ),
          (P.coordinate (Fin.append p (planeCoordinates w))).2)) := rfl
    have hD : HasFDerivAt (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w)))
        (fderiv ℝ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) z) z :=
      (P.coordinate_analytic p z hx).differentiableAt.hasFDerivAt
    have hD1 : fderiv ℝ (fun w : Plane => (P.coordinate (Fin.append p (planeCoordinates w))).1) z =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (fderiv ℝ (fun w : Plane => P.coordinate (Fin.append p (planeCoordinates w))) z) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z hD).fderiv
    show powClockVelocity P c (Fin.append p (planeCoordinates z)) =
      fderiv ℝ (fun w : Plane =>
        (Real.rpow (P.coordinate (Fin.append p (planeCoordinates w))).1 (c : ℝ),
          (P.coordinate (Fin.append p (planeCoordinates w))).2).1) z ((A.field p).toFun z)
    rw [e, ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z
      (powClock_hasFDerivAt hc p z hx)).fderiv]
    unfold powClockVelocity
    rw [P.clock_velocity p z hx, hD1]
    simp [firstScaleL, mul_assoc]
  clock_nonzero := by
    intro x hx
    unfold powClockVelocity
    exact mul_ne_zero (mul_ne_zero (Rat.cast_ne_zero.mpr hc)
      (Real.rpow_pos_of_pos (P.positive_clock x hx) _).ne') (P.clock_nonzero x hx)
  field_identity := by
    intro p z hx
    simp only
    have hfi := P.field_identity p z hx
    simp only at hfi
    unfold powClockVelocity powClockScalar
    have hτ := P.positive_clock _ hx
    have hcr : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    have hinv : Real.rpow (Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1
        (c : ℝ)) ((c : ℝ)⁻¹) = (P.coordinate (Fin.append p (planeCoordinates z))).1 :=
      Real.rpow_rpow_inv hτ.le hcr
    have hsub : Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1 ((c : ℝ) - 1) =
        Real.rpow (P.coordinate (Fin.append p (planeCoordinates z))).1 (c : ℝ) /
          (P.coordinate (Fin.append p (planeCoordinates z))).1 :=
      Real.rpow_sub_one hτ.ne' _
    rw [hinv, Prod.mk.eta, hsub]
    generalize (P.coordinate (Fin.append p (planeCoordinates z))).1 = τ at hτ hfi ⊢
    field_simp
    linear_combination (Real.rpow τ (c : ℝ)) * hfi

theorem powClockPiece_region (hc : c ≠ 0) : (powClockPiece (P := P) hc).region = P.region := rfl

end Piece

section Data

variable {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Profiles with time powers divided by `c`. -/
def powClockProfiles (X : ScalarProfiles a) (c : ℚ) (hc : c ≠ 0) : ScalarProfiles a where
  count := X.count
  coefficient := X.coefficient
  clockPower := fun j => X.clockPower j / c
  statePower := X.statePower
  nonconstant := fun j => by
    rcases X.nonconstant j with h | h
    · exact Or.inl (div_ne_zero h hc)
    · exact Or.inr h

theorem powClockProfiles_value (X : ScalarProfiles a) {c : ℚ} (hc : c ≠ 0) (p : Space a)
    {τ : ℝ} (hτ : 0 < τ) (u : ℝ) :
    (powClockProfiles X c hc).value p (Real.rpow τ (c : ℝ)) u = X.value p τ u := by
  have key : ∀ e : ℚ, Real.rpow (Real.rpow τ (c : ℝ)) (((e / c : ℚ)) : ℝ) =
      Real.rpow τ (e : ℝ) := by
    intro e
    rw [Real.rpow_eq_pow, Real.rpow_eq_pow, Real.rpow_eq_pow, ← Real.rpow_mul hτ.le]
    congr 1
    have hcr : (c : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    push_cast
    field_simp
  funext j
  simp only [ScalarProfiles.value, powClockProfiles, key]

/-- Annulus data in the normalized clock `T = τ^λ`, `λ` the time power: time
power one, amplitude divided by `λ`, same factor. -/
def clockNormData (N : AnnulusData P ε) (hc : N.clockPower ≠ 0) :
    AnnulusData (powClockPiece (P := P) hc) ε where
  profiles := powClockProfiles N.profiles N.clockPower hc
  factor := N.factor
  amplitude := fun p => N.amplitude p / (N.clockPower : ℝ)
  clockPower := 1
  statePower := N.statePower
  amplitude_nonzero := fun x hx =>
    div_ne_zero (N.amplitude_nonzero x hx) (Rat.cast_ne_zero.mpr hc)
  positive_state := N.positive_state
  normalized := N.normalized
  room := N.room
  ordinary_bound := N.ordinary_bound
  bounds := by
    intro x hx
    have hval : (powClockProfiles N.profiles N.clockPower hc).value
        (fun j => x (Fin.castAdd 2 j))
        ((powClockPiece (P := P) hc).coordinate x).1
        ((powClockPiece (P := P) hc).coordinate x).2 =
        N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2 :=
      powClockProfiles_value N.profiles hc _ (P.positive_clock x hx) _
    simp only
    rw [hval]
    exact N.bounds x hx
  identity := by
    intro x hx
    have hval : (powClockProfiles N.profiles N.clockPower hc).value
        (fun j => x (Fin.castAdd 2 j))
        ((powClockPiece (P := P) hc).coordinate x).1
        ((powClockPiece (P := P) hc).coordinate x).2 =
        N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1
          (P.coordinate x).2 :=
      powClockProfiles_value N.profiles hc _ (P.positive_clock x hx) _
    simp only
    rw [hval]
    show powClockScalar P N.clockPower (fun j => x (Fin.castAdd 2 j))
        (Real.rpow (P.coordinate x).1 (N.clockPower : ℝ), (P.coordinate x).2) = _
    unfold powClockScalar
    have hτ := P.positive_clock x hx
    have hcr : (N.clockPower : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hc
    have hinv : Real.rpow (Real.rpow (P.coordinate x).1 (N.clockPower : ℝ))
        ((N.clockPower : ℝ)⁻¹) = (P.coordinate x).1 :=
      Real.rpow_rpow_inv hτ.le hcr
    simp only [hinv, Prod.mk.eta]
    have hid := N.identity x hx
    simp only at hid
    rw [Prod.mk.eta] at hid
    rw [hid]
    rw [show (powClockPiece (P := P) hc).coordinate x =
      (Real.rpow (P.coordinate x).1 (N.clockPower : ℝ), (P.coordinate x).2) from rfl]
    simp only [Rat.cast_one, Real.rpow_eq_pow, Real.rpow_one]
    field_simp
    rfl

/-- The frame of clock-normalized data. -/
def clockNormFrame (F : TerminalAnalyticFrame) : TerminalAnalyticFrame where
  clockPowers := {1}
  statePowers := F.statePowers
  profilePowers := (F.profilePowers ×ˢ F.clockPowers).image (fun y => (y.1.1 / y.2, y.1.2))
  profileCountBound := F.profileCountBound
  argumentCountBound := F.argumentCountBound
  analyticBound := F.analyticBound
  analyticBound_positive := F.analyticBound_positive
  room := F.room
  room_positive := F.room_positive
  regularMargin := F.regularMargin
  regularMargin_positive := F.regularMargin_positive
  rateMargin := F.rateMargin
  rateMargin_positive := F.rateMargin_positive

theorem clockNormData_fits (N : AnnulusData P ε) (hc : N.clockPower ≠ 0)
    (F : TerminalAnalyticFrame) (hfit : N.FitsFrame F) :
    (clockNormData N hc).FitsFrame (clockNormFrame F) := by
  obtain ⟨⟨h1a, h1b⟩, h2, h3, h4⟩ := hfit
  refine ⟨⟨h1a, fun j => ?_⟩, h2, Finset.mem_singleton_self _, h4⟩
  exact Finset.mem_image.mpr ⟨((N.profiles.clockPower j, N.profiles.statePower j),
    N.clockPower), Finset.mem_product.mpr ⟨h1b j, h3⟩, rfl⟩

end Data

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.powClockPiece
#print axioms Hilbert16.PowerAnnuli.clockNormData
#print axioms Hilbert16.PowerAnnuli.clockNormData_fits
