import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Readings
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Damped mixed passages along actual paths of a linearized box

Between two times of an actual subarc, in the orientation `κ` of the clock
`θ` and the damped direction `κ b̄ < 0`, the damped mixed point with clocks
`L = κ Δθ`, `W = B |b̄| L`, the profiles at their decaying ends, the actual
initial linear state and the ordinary block is transferred by every damped
room of the spec to the actual final linear state.
Source: 10-terminal.tex:220–252.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

theorem argOrd_boxArg (p : Space a) (y : Plane) :
    argOrd (boxArg N p y) = N.factor.ordinary p := by
  funext i; simp [argOrd, boxArg, ScalarFactor.arguments]

theorem argProf_boxArg (p : Space a) (y : Plane) :
    argProf (boxArg N p y) = N.profiles.value p y.1 1 := by
  funext j; simp [argProf, boxArg, ScalarFactor.arguments]

theorem fieldComap_realValue {m n : ℕ} (F : BoundedAnalyticField n)
    (T : ComplexSpace m →L[ℂ] ComplexSpace n)
    (hT : ∀ x : Space m, ∀ j, (T (complexify x) j).im = 0) (c : ℝ) (x : Space m) :
    (fieldComap F T hT c).realValue x =
      c * F.realValue (fun j => (T (complexify x) j).re) := by
  have hreal : T (fun j => (x j : ℂ)) = fun j => (((T (complexify x) j).re : ℝ) : ℂ) := by
    funext j
    apply Complex.ext
    · rfl
    · simp only [Complex.ofReal_im]; exact hT x j
  simp only [BoundedAnalyticField.realValue, fieldComap]
  rw [hreal, Complex.re_ofReal_mul]

/-- The amplitudes decaying from the start of an orientation `κ`. -/
def leftAmpK (N : TerminalBoxForm P ε) (κ : ℝ) (Y : Space N.profiles.count) :
    Space N.profiles.count := fun j =>
  if κ * (N.profiles.clockPower j : ℝ) < 0 then Y j else 0

/-- The amplitudes decaying from the end of an orientation `κ`. -/
def rightAmpK (N : TerminalBoxForm P ε) (κ : ℝ) (Y : Space N.profiles.count) :
    Space N.profiles.count := fun j =>
  if κ * (N.profiles.clockPower j : ℝ) < 0 then 0 else Y j

/-- The damped mixed point of a passage. -/
def zeroMixedPoint (N : TerminalBoxForm P ε) (κ L W : ℝ) (Yin Yout : Space N.profiles.count)
    (vin : ℝ) (ω : Space N.factor.ordinaryCount) :
    Space (1 + (1 + (N.profiles.count + (N.profiles.count + (1 + N.factor.ordinaryCount))))) :=
  (mixedEquiv N.profiles.count N.profiles.count N.factor.ordinaryCount).symm
    (L, W, leftAmpK N κ Yin, rightAmpK N κ Yout, vin, ω)

section Proj

variable (N) (κ L W : ℝ) (Yin Yout : Space N.profiles.count) (vin : ℝ)
  (ω : Space N.factor.ordinaryCount)

theorem zeroMixedPoint_apply :
    mixedEquiv _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) =
      (L, W, leftAmpK N κ Yin, rightAmpK N κ Yout, vin, ω) :=
  (mixedEquiv _ _ _).apply_symm_apply _

@[simp] theorem zeroMixedPoint_length :
    mixedLength _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = L :=
  congrArg (fun w => w.1) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

@[simp] theorem zeroMixedPoint_slope :
    mixedSlope _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = W :=
  congrArg (fun w => w.2.1) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

@[simp] theorem zeroMixedPoint_left :
    mixedLeft _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = leftAmpK N κ Yin :=
  congrArg (fun w => w.2.2.1) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

@[simp] theorem zeroMixedPoint_right :
    mixedRight _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = rightAmpK N κ Yout :=
  congrArg (fun w => w.2.2.2.1) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

@[simp] theorem zeroMixedPoint_input :
    mixedInput _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = vin :=
  congrArg (fun w => w.2.2.2.2.1) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

@[simp] theorem zeroMixedPoint_param :
    mixedParam _ _ _ (zeroMixedPoint N κ L W Yin Yout vin ω) = ω :=
  congrArg (fun w => w.2.2.2.2.2) (zeroMixedPoint_apply N κ L W Yin Yout vin ω)

end Proj

/-- Exponential profiles along the clock split into their decaying ends. -/
theorem profile_split {κ L θ₁ θ₂ θs u c ρ : ℝ} (hκ : κ * κ = 1) (hρ : ρ ≠ 0)
    (hL : θ₂ - θ₁ = κ * L) (hs : θs = θ₁ + u * (θ₂ - θ₁)) :
    (if κ * ρ < 0 then c * Real.exp (ρ * θ₁) else 0) * Real.exp (-|ρ| * L * u) +
      (if κ * ρ < 0 then 0 else c * Real.exp (ρ * θ₂)) * Real.exp (-|ρ| * L * (1 - u)) =
      c * Real.exp (ρ * θs) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have hk1 : |κ| = 1 := by
    have h2 : |κ| * |κ| = 1 := by rw [← abs_mul, hκ, abs_one]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact h
    · exfalso; linarith [abs_nonneg κ]
  have hkr : |κ * ρ| = |ρ| := by rw [abs_mul, hk1, one_mul]
  split_ifs with h
  · have habs : |ρ| = -(κ * ρ) := by rw [← hkr, abs_of_neg h]
    rw [zero_mul, add_zero, mul_assoc, ← Real.exp_add, hs, hL, habs]
    congr 2
    ring
  · have hpos : 0 < κ * ρ := lt_of_le_of_ne (not_lt.mp h) (mul_ne_zero hκ0 hρ).symm
    have habs : |ρ| = κ * ρ := by rw [← hkr, abs_of_pos hpos]
    have hθ₂ : θ₂ = θ₁ + κ * L := by linarith
    rw [zero_mul, zero_add, mul_assoc, ← Real.exp_add, hs, hL, habs, hθ₂]
    congr 2
    ring

/-- Real remix of a real mixed field argument. -/
theorem remix_re_append (k r : ℕ) (E H : Space r) (z : ℝ) (η : Space k) :
    (fun j => (remix k r (complexify (Fin.append (Fin.append (Fin.append E H)
      (fun _ : Fin 1 => z)) η)) j).re) = mkArg η (E + H) z := by
  have hc : complexify (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η) =
      Fin.append (Fin.append (Fin.append (complexify E) (complexify H))
        (fun _ : Fin 1 => (z : ℂ))) (complexify η) := by
    funext i
    refine Fin.addCases (fun m => ?_) (fun m => ?_) i
    · refine Fin.addCases (fun m => ?_) (fun m => ?_) m
      · refine Fin.addCases (fun m => ?_) (fun m => ?_) m <;>
          simp only [complexify, Fin.append_left, Fin.append_right]
      · simp only [complexify, Fin.append_left, Fin.append_right]
    · simp only [complexify, Fin.append_left, Fin.append_right]
  rw [hc, remix_append]
  funext i
  refine Fin.addCases (fun m => ?_) (fun m => ?_) i
  · refine Fin.addCases (fun l => ?_) (fun j => ?_) m
    · simp [mkArg, complexify]
    · simp [mkArg, complexify]
  · simp [mkArg]

/-- The damped room transfers the actual linear state between two times of an
actual subarc, in the damped orientation. -/
theorem simple_zero_mixed_transfer (Fm : SimpleZeroForm N) (κ : ℝ) (hκ : κ * κ = 1)
    (ω0 : Space N.factor.ordinaryCount)
    (hω0 : ∃ x ∈ Fm.supp,
      ‖ω0 - N.factor.ordinary (fun i => x (Fin.castAdd 2 i))‖ < Fm.radius / 4)
    (M : DampedRoom (simpleZeroSpec Fm κ ω0 hω0))
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (start finish : ℝ)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ Fm.supp)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc start finish) (h₂ : t₂ ∈ Icc start finish) (hne : t₁ ≠ t₂)
    (hdamp : κ * Fm.bbar (boxArg N (A.parameter V) (chartAlong P V γ t₁)) < 0)
    (hx : zeroMixedPoint N κ (κ * (Fm.clockAt V γ t₂ - Fm.clockAt V γ t₁))
        (Fm.rateAt V γ t₁ * (κ * (Fm.clockAt V γ t₂ - Fm.clockAt V γ t₁)))
        (Fm.profAt V γ t₁) (Fm.profAt V γ t₂) (Fm.linAt V γ t₁)
        (N.factor.ordinary (A.parameter V)) ∈ M.domain) :
    M.solution (zeroMixedPoint N κ (κ * (Fm.clockAt V γ t₂ - Fm.clockAt V γ t₁))
        (Fm.rateAt V γ t₁ * (κ * (Fm.clockAt V γ t₂ - Fm.clockAt V γ t₁)))
        (Fm.profAt V γ t₁) (Fm.profAt V γ t₂) (Fm.linAt V γ t₁)
        (N.factor.ordinary (A.parameter V))) 1 = Fm.linAt V γ t₂ := by
  set p := A.parameter V with hp
  set θ : ℝ → ℝ := Fm.clockAt V γ with hθ
  set v : ℝ → ℝ := Fm.linAt V γ with hv
  set x := zeroMixedPoint N κ (κ * (θ t₂ - θ t₁)) (Fm.rateAt V γ t₁ * (κ * (θ t₂ - θ t₁)))
    (Fm.profAt V γ t₁) (Fm.profAt V γ t₂) (v t₁) (N.factor.ordinary p) with hxdef
  have hsub : uIcc t₁ t₂ ⊆ Icc start finish := uIcc_subset_Icc h₁ h₂
  set b0 := Fm.bbar (boxArg N p (chartAlong P V γ t₁)) with hb0
  have hbconst : ∀ s ∈ Icc start finish, Fm.bbar (boxArg N p (chartAlong P V γ s)) = b0 :=
    fun s hs => by
      rw [hb0, Fm.bbar_path V hV γ start finish hγ hreg s hs,
        Fm.bbar_path V hV γ start finish hγ hreg t₁ h₁]
  set G : ℝ → ℝ := fun s => N.amplitude p * b0 * v s +
    Fm.rem.realValue (mkArg (N.factor.ordinary p) (Fm.profAt V γ s) (v s)) with hG
  have hdyn : ∀ s ∈ uIcc t₁ t₂, HasDerivAt θ (deriv θ s) s ∧ deriv θ s ≠ 0 ∧
      HasDerivAt v (G s * deriv θ s) s := by
    intro s hs
    obtain ⟨θ', hθd, hθ'0, hvd⟩ := Fm.dynamics V hV γ start finish hγ hreg s (hsub hs)
    have hθd' : HasDerivAt θ θ' s := hθd
    have hder : deriv θ s = θ' := hθd'.deriv
    refine ⟨by rw [hder]; exact hθd', by rw [hder]; exact hθ'0, ?_⟩
    rw [hder]
    have hvd' : HasDerivAt v (θ' * (N.amplitude p * Fm.bbar (boxArg N p (chartAlong P V γ s)) *
        v s + Fm.rem.realValue (mkArg (N.factor.ordinary p)
          (fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) * θ s))
          (v s)))) s := hvd
    convert hvd' using 1
    rw [hbconst s (hsub hs)]
    have hpr : Fm.profAt V γ s =
        fun j => N.profiles.coefficient j p * Real.exp ((N.profiles.clockPower j : ℝ) * θ s) := rfl
    simp only [hG, hpr]
    ring
  obtain ⟨hθne, W, hW0, hW1, hWd⟩ := normalized_clock hne (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hΔ : θ t₂ - θ t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθne)
  set L := κ * (θ t₂ - θ t₁) with hL
  have hLκ : θ t₂ - θ t₁ = κ * L := by rw [hL, ← mul_assoc, hκ, one_mul]
  have hκb : κ * b0 = -|b0| := by
    have hk1 : |κ| = 1 := by
      have h2 : |κ| * |κ| = 1 := by rw [← abs_mul, hκ, abs_one]
      rcases mul_self_eq_one_iff.mp h2 with h | h
      · exact h
      · exfalso; linarith [abs_nonneg κ]
    have : |κ * b0| = |b0| := by rw [abs_mul, hk1, one_mul]
    rw [← this, abs_of_neg hdamp, neg_neg]
  have hrate : Fm.rateAt V γ t₁ = N.amplitude p * |b0| := rfl
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (dampedField (simpleZeroSpec Fm κ ω0 hω0) x u (W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    have hθs : θ s = θ t₁ + u * (θ t₂ - θ t₁) := by
      field_simp at hsu; linarith
    set E : Space N.profiles.count := mixedProfiles (simpleZeroSpec Fm κ ω0 hω0).left
      (mixedLength _ _ _ x) (mixedSlope _ _ _ x) u (mixedLeft _ _ _ x) with hE
    set H : Space N.profiles.count := mixedProfiles (simpleZeroSpec Fm κ ω0 hω0).right
      (mixedLength _ _ _ x) (mixedSlope _ _ _ x) (1 - u) (mixedRight _ _ _ x) with hH
    have hsum : E + H = Fm.profAt V γ s := by
      funext j
      simp only [hE, hH, Pi.add_apply, mixedProfiles, hxdef, zeroMixedPoint_length,
        zeroMixedPoint_left, zeroMixedPoint_right, leftAmpK, rightAmpK, boxRates_rate]
      unfold SimpleZeroForm.profAt
      exact profile_split (c := N.profiles.coefficient j p) hκ (simple_profileRate_ne j) hLκ hθs
    have hval : (simpleZeroSpec Fm κ ω0 hω0).field.realValue
        (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => W u))
          (mixedParam _ _ _ x)) =
        κ * Fm.rem.realValue (mkArg (N.factor.ordinary p) (Fm.profAt V γ s) (v s)) := by
      show (fieldComap Fm.rem (remix _ _) (remix_real _ _) κ).realValue _ = _
      rw [fieldComap_realValue, remix_re_append, hsum, hxdef, zeroMixedPoint_param, hWs]
    simp only [dampedField, mixedField]
    rw [hval, hxdef, zeroMixedPoint_slope, zeroMixedPoint_length, hrate, hWs]
    simp only [hG, hL]
    linear_combination (-(θ t₂ - θ t₁) * N.amplitude p * v s * κ) * hκb +
      ((θ t₂ - θ t₁) * N.amplitude p * v s * b0 +
        (θ t₂ - θ t₁) * Fm.rem.realValue (mkArg (N.factor.ordinary p) (Fm.profAt V γ s) (v s))) * hκ
  have h0 : W 0 = mixedInput _ _ _ x := by rw [hW0, hxdef, zeroMixedPoint_input]
  have hu := M.actual_unique x hx W h0 hfield
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

end Hilbert16.BoxKernels
