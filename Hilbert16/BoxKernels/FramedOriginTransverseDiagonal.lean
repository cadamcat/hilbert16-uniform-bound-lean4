import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.JointMovingRoot
import Hilbert16.BoxKernels.JointTransverseDerivNe
import Hilbert16.BoxKernels.PowerFactorSlice
import Hilbert16.BoxKernels.ProfileRootOfJoint
import Hilbert16.BoxKernels.TransverseCompAnalytic
import Hilbert16.BoxKernels.TransverseDerivAnalytic
import Hilbert16.BoxKernels.TransverseDiagonalRatio
import Hilbert16.TerminalModels.CoordinateEuler
import Hilbert16.TerminalModels.StateEuler
/-!
# Transverse diagonal at the profile origin

At a profile-origin joint point where the factor vanishes with nonvanishing
state-slice derivative, the joint moving-root linearizer, the descended
profile root, and the joint transverse-derivative map assemble into the
composed transverse function. The box-rate diagonal fires at the origin,
where the rate-weighted coordinates vanish, identifying the diagonal
center value with the pinned transverse constant. Factor-ball membership
at the origin stays an explicit hypothesis.
Source: 10-terminal.tex:199–218; 10-terminal.tex:266–280.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The transverse diagonal package at the profile origin. -/
theorem framed_origin_transverse_diagonal
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (N : TerminalBoxForm P ε)
    (p : Space a) (z₀ : ℝ)
    (hmem : ((0 : Space N.profiles.count), z₀) ∈ powerFactorSlice N p)
    (hzero : N.factor.value p 0 z₀ = 0)
    (hne : deriv (fun z => N.factor.value p 0 z) z₀ ≠ 0)
    (hlam : N.clockPower ≠ 0) :
    ∃ R H S : Space N.profiles.count → ℝ,
      AnalyticAt ℝ R 0 ∧
      AnalyticAt ℝ H 0 ∧
      AnalyticAt ℝ S 0 ∧
      AnalyticAt ℝ (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ∧
      (∀ᶠ x in 𝓝 (0 : Space N.profiles.count),
        (fun Y : Space N.profiles.count =>
          fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
            N.factor.value p (fun j => w j.castSucc)
              (w (Fin.last N.profiles.count)))
            ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
            (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
              Space (N.profiles.count + 1))) x =
            (N.clockPower : ℝ) * H x +
          fderiv ℝ H x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) +
          S x ∧
        fderiv ℝ S x
            (eulerDirection (fun j => (N.profiles.clockPower j : ℝ)) x) =
          -(N.clockPower : ℝ) * S x) ∧
      (N.clockPower = 0 → H 0 = 0) ∧
      S 0 = 0 ∧
      (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 =
          (N.clockPower : ℝ) * H 0 ∧
      H 0 = (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 /
          (N.clockPower : ℝ) ∧
      (fun Y : Space N.profiles.count =>
        fderiv ℝ (fun w : Space (N.profiles.count + 1) =>
          N.factor.value p (fun j => w j.castSucc)
            (w (Fin.last N.profiles.count)))
          ((Fin.snoc Y (R Y) : Space (N.profiles.count + 1)))
          (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
            Space (N.profiles.count + 1))) 0 ≠ 0 := by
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
    exact hmem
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
  have hDne : (fun w : Space (N.profiles.count + 1) =>
      fderiv ℝ (fun u : Space (N.profiles.count + 1) =>
        N.factor.value p (fun j => u j.castSucc)
          (u (Fin.last N.profiles.count))) w
        (Pi.single (Fin.last N.profiles.count) (1 : ℝ) :
          Space (N.profiles.count + 1))) w₀ ≠ 0 :=
    joint_transverse_deriv_ne_zero N p w₀ hmemW hneW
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
  obtain ⟨H, S, hH, hS, hid, hHz, hSc, hfc, hHc, hbne⟩ :=
    transverse_diagonal_center_ratio N _ w₀ hD _ 0 hR hptR hDne hc hlam
  exact ⟨_, H, S, hR, hH, hS, hbA, hid, hHz, hSc, hfc, hHc, hbne⟩

end Hilbert16.BoxKernels

#print axioms Hilbert16.BoxKernels.framed_origin_transverse_diagonal
