import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointFactorPiAnalytic
import Hilbert16.BoxKernels.PowerFactorSlice
/-!
# Joint derivative in the state direction is the slice derivative

Along the line through an endpoint point in the final clock slot, the
profile slots are frozen and the clock slot moves at unit speed. The chain
rule therefore identifies the joint-map derivative in the state direction
with the ordinary derivative of the state slice. This feeds the joint
moving-root linearizer.
Source: 09-subdivision.tex:148–158; 10-terminal.tex:199–218.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The joint derivative in the state direction equals the slice derivative. -/
theorem jointFderiv_state_eq_slice_deriv
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε) (p : Space a)
    (w₀ : Space (N.profiles.count + 1))
    (hmem : ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) ∈
      powerFactorSlice N p) :
    fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc) (w (Fin.last N.profiles.count))) w₀
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)) =
    deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
      (w₀ (Fin.last N.profiles.count)) := by
  have hfan : AnalyticAt ℝ (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc) (w (Fin.last N.profiles.count))) w₀ :=
    jointFactor_pi_analytic N p w₀ hmem
  have hv0 : ∀ j : Fin N.profiles.count,
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)) j.castSucc = 0 := by
    intro j
    have hne : j.castSucc ≠ Fin.last N.profiles.count := Fin.castSucc_ne_last j
    simp [hne]
  have hv1 : (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
      Space (N.profiles.count + 1)) (Fin.last N.profiles.count) = 1 := by
    simp
  have hprofγ : ∀ t : ℝ, (fun j : Fin N.profiles.count => (w₀ + t •
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1))) j.castSucc)
      = (fun j : Fin N.profiles.count => w₀ j.castSucc) := by
    intro t
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, hv0 j, smul_zero, add_zero]
  have hstγ : ∀ t : ℝ, ((w₀ + t •
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1))) (Fin.last N.profiles.count))
      = w₀ (Fin.last N.profiles.count) + t := by
    intro t
    simp only [Pi.add_apply, Pi.smul_apply, hv1, smul_eq_mul, mul_one]
  have hγ : HasDerivAt (fun t : ℝ => w₀ + t •
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)))
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1)) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => w₀) 0 (0 : ℝ) := hasDerivAt_const _ _
    have h2 : HasDerivAt (fun t : ℝ => t •
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)))
        ((1 : ℝ) • (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) (0 : ℝ) :=
      (hasDerivAt_id _).smul_const _
    have h3 := h1.add h2
    have hfun : ((fun _ : ℝ => w₀) + (fun t : ℝ => t •
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))))
        = (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) := by
      funext t
      simp [Pi.add_apply]
    have hder : (0 : Space (N.profiles.count + 1)) + (1 : ℝ) •
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))
        = (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)) := by
      simp
    rw [hfun, hder] at h3
    exact h3
  have hγ0 : (fun t : ℝ => w₀ + t •
      (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
        Space (N.profiles.count + 1))) 0 = w₀ := by
    simp
  have hF : HasFDerivAt (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc) (w (Fin.last N.profiles.count)))
      (fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) w₀) w₀ :=
    (hfan.differentiableAt).hasFDerivAt
  have hF0 : HasFDerivAt (fun w : Space (N.profiles.count + 1) =>
      N.factor.value p (fun j => w j.castSucc) (w (Fin.last N.profiles.count)))
      (fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) w₀)
      ((fun t : ℝ => w₀ + t •
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) 0) := by
    rw [hγ0]
    exact hF
  have hcomp : HasDerivAt ((fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))))
      ((fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count))) w₀)
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) 0 :=
    hF0.comp_hasDerivAt 0 hγ
  have E1 : deriv ((fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1)))) 0
      = fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) w₀
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1)) :=
    hcomp.deriv
  have hFprod : DifferentiableAt ℝ (fun Y : Space N.profiles.count × ℝ =>
      N.factor.value p Y.1 Y.2)
      ((fun j => w₀ j.castSucc), w₀ (Fin.last N.profiles.count)) :=
    ((powerFactorSlice_analytic N p) _ hmem).differentiableAt
  have hmk : DifferentiableAt ℝ
      (fun z : ℝ => ((fun j : Fin N.profiles.count => w₀ j.castSucc), z))
      (w₀ (Fin.last N.profiles.count)) :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hSdiff : DifferentiableAt ℝ
      (fun z : ℝ => N.factor.value p (fun j => w₀ j.castSucc) z)
      (w₀ (Fin.last N.profiles.count)) :=
    hFprod.comp _ hmk
  have hS1d : HasDerivAt (fun z : ℝ =>
      N.factor.value p (fun j => w₀ j.castSucc) z)
      (deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
        (w₀ (Fin.last N.profiles.count)))
      (w₀ (Fin.last N.profiles.count)) :=
    hSdiff.hasDerivAt
  have hshiftS : HasDerivAt (fun t : ℝ => w₀ (Fin.last N.profiles.count) + t) 1 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => w₀ (Fin.last N.profiles.count)) 0 (0 : ℝ) :=
      hasDerivAt_const _ _
    have h2 : HasDerivAt (id : ℝ → ℝ) 1 (0 : ℝ) := hasDerivAt_id _
    have h3 := h1.add h2
    have hfunS : ((fun _ : ℝ => w₀ (Fin.last N.profiles.count)) + (id : ℝ → ℝ))
        = (fun t : ℝ => w₀ (Fin.last N.profiles.count) + t) := by
      funext t
      simp [Pi.add_apply]
    have hderS : (0 : ℝ) + (1 : ℝ) = 1 := by simp
    rw [hfunS, hderS] at h3
    exact h3
  have hsh0 : (fun t : ℝ => w₀ (Fin.last N.profiles.count) + t) 0
      = w₀ (Fin.last N.profiles.count) := by
    simp
  have hS1dshift : HasDerivAt (fun z : ℝ =>
      N.factor.value p (fun j => w₀ j.castSucc) z)
      (deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
        (w₀ (Fin.last N.profiles.count)))
      ((fun t : ℝ => w₀ (Fin.last N.profiles.count) + t) 0) := by
    rw [hsh0]
    exact hS1d
  have hcompS : HasDerivAt ((fun z : ℝ =>
        N.factor.value p (fun j => w₀ j.castSucc) z) ∘
        (fun t : ℝ => w₀ (Fin.last N.profiles.count) + t))
      ((deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
        (w₀ (Fin.last N.profiles.count))) * 1) 0 :=
    hS1dshift.comp 0 hshiftS
  have efg : ((fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))))
      = ((fun z : ℝ => N.factor.value p (fun j => w₀ j.castSucc) z) ∘
        (fun t : ℝ => w₀ (Fin.last N.profiles.count) + t)) := by
    funext t
    simp only [Function.comp_apply]
    rw [hprofγ t, hstγ t]
  have E2 : deriv ((fun w : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => w j.castSucc)
          (w (Fin.last N.profiles.count))) ∘
        (fun t : ℝ => w₀ + t •
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1)))) 0
      = deriv (fun z => N.factor.value p (fun j => w₀ j.castSucc) z)
        (w₀ (Fin.last N.profiles.count)) := by
    rw [efg]
    have h := hcompS.deriv
    simpa using h
  exact E1.symm.trans E2

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.jointFderiv_state_eq_slice_deriv
