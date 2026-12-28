import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Cut
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/- Proof sketch. Take the compact `K ⊆ Fm.dom` of `Fm.phys_dom`. The function
`w ↦ |Fm.base w| * Fm.shift w ^ λ` is continuous and positive on `K` (`Fm.base_ne`,
`Fm.shift_pos`, analytic hence continuous on `Fm.dom`), so it has a positive lower bound `c` on `K`
(`IsCompact.exists_isMinOn` if `K` is nonempty, `c = 1` otherwise). At a point of the branch,
`actionAt = B |H₀| (τ h)^λ = (B τ^λ) (|H₀| h^λ) = boxCutValue · (|H₀| h^λ)` (`Real.mul_rpow`,
`τ > 0`, `h > 0`; unfold `boxCutValue`, `append_castAdd_param`), and `boxCutValue > 0`
(`B > 0`), so `c · boxCutValue ≤ actionAt`. -/
/-- The action of a branch is bounded below by a fixed multiple of `B τ^λ`. -/
theorem SimpleNonzeroForm.exists_action_lower (Fm : SimpleNonzeroForm N) :
    ∃ c > 0, ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (s : ℝ),
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp →
        c * boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve s))) ≤
          Fm.actionAt V curve s := by
  obtain ⟨K, hKcompact, hKdom, hKphys⟩ := Fm.phys_dom
  let weight : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ :=
    fun w => |Fm.base w| * Fm.shift w ^ (N.clockPower : ℝ)
  have hweight_cont : ContinuousOn weight K := by
    have hb : ContinuousOn Fm.base K := Fm.base_analytic.continuousOn.mono hKdom
    have hh : ContinuousOn Fm.shift K := Fm.shift_analytic.continuousOn.mono hKdom
    have hhpow : ContinuousOn (fun w => Fm.shift w ^ (N.clockPower : ℝ)) K :=
      hh.rpow_const fun w hw => Or.inl (ne_of_gt (Fm.shift_pos w (hKdom hw)))
    exact hb.abs.mul hhpow
  have hweight_pos : ∀ w ∈ K, 0 < weight w := by
    intro w hw
    exact mul_pos (abs_pos.mpr (Fm.base_ne w (hKdom hw)))
      (Real.rpow_pos_of_pos (Fm.shift_pos w (hKdom hw)) _)
  by_cases hKne : K.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hKcompact.exists_isMinOn hKne hweight_cont
    refine ⟨weight w₀, hweight_pos w₀ hw₀, ?_⟩
    intro V curve s hs
    let x : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve s))
    let w := boxArg N (A.parameter V) (chartAlong P V curve s)
    have hxreg : x ∈ P.region := Fm.supp_sub hs
    have hwK : w ∈ K := by
      have h := hKphys x hs
      dsimp only [x] at h
      rw [append_castAdd_param] at h
      exact h
    have hwdom : w ∈ Fm.dom := hKdom hwK
    have htau : 0 < (chartAlong P V curve s).1 := P.positive_clock x hxreg
    have hshift : 0 < Fm.shift w := Fm.shift_pos w hwdom
    have hweight_min : weight w₀ ≤ weight w := hmin hwK
    have hfactor : Fm.actionAt V curve s =
        boxCutValue N x * weight w := by
      unfold SimpleNonzeroForm.actionAt boxCutValue weight
      simp only [x, w, append_castAdd_param]
      rw [show (P.coordinate (Fin.append (A.parameter V) (planeCoordinates (curve s)))).1 =
        (chartAlong P V curve s).1 from rfl]
      rw [Real.mul_rpow htau.le hshift.le]
      simp only [w, Real.rpow_eq_pow]
      ring
    have hcutpos : 0 < boxCutValue N x := boxCutValue_pos N hxreg
    calc
      weight w₀ * boxCutValue N x = boxCutValue N x * weight w₀ := mul_comm _ _
      _ ≤ boxCutValue N x * weight w := mul_le_mul_of_nonneg_left hweight_min hcutpos.le
      _ = Fm.actionAt V curve s := hfactor.symm
  · refine ⟨1, zero_lt_one, ?_⟩
    intro V curve s hs
    let x : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve s))
    have h := hKphys x hs
    exact (hKne ⟨_, by simpa only [x] using h⟩).elim

end Hilbert16.BoxKernels
