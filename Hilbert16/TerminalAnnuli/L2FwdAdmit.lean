import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Bridge
import Hilbert16.TerminalAnnuli.L2FwdAmp
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimCancel
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Forward trim admission via the bridge

A forward trim passage is admitted: outer amplitudes from actual profiles,
cancelled amplitudes from short-displacement cancellation, rates/signs from
center separation, parameters from grids. Length arithmetic is normalized
once, at the cancellation step.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Forward trim passages are admitted. -/
theorem fwd_admit (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hε : 0 ≤ ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (hA0c : A0c ≠ 0)
    (hksign : (kap : ℝ) = 1 ∨ (kap : ℝ) = -1)
    (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDκ : D.κ = kap)
    (hDlower : D.lower = m)
    (M1 : MixedRoom D.spec)
    (xL : Space (a + 2)) (hxL : xL ∈ P.region)
    (θL vL : ℝ)
    (hθL : θL = (C.sign : ℝ) * Real.log (P.coordinate xL).1)
    (hvL : vL = Real.log (P.coordinate xL).2)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (W : ℝ → ℝ)
    (hEnds : ∀ ϑ ∈ Set.Icc θL (θL + Δ), ∀ j,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N (fun i => xL (Fin.castAdd 2 i))) W ϑ j| < ε)
    (Z : ℝ) (hZ : |W (θL + Δ) - vL -
      signedAmp C N (fun i => xL (Fin.castAdd 2 i)) * Δ| ≤ Z)
    (Cmax : ℝ)
    (hCmax : |signedAmp C N (fun i => xL (Fin.castAdd 2 i))| ≤ Cmax)
    (hcapE : ε ≤ M1.amp)
    (hcapH : ε * Real.exp (βmax * Z) < M1.amp)
    (hnear : |signedAmp C N (fun i => xL (Fin.castAdd 2 i)) - A0c| < |A0c|)
    (hδ : |signedAmp C N (fun i => xL (Fin.castAdd 2 i)) - A0c| <
      m / (2 * βmax))
    (hslope : |signedAmp C N (fun i => xL (Fin.castAdd 2 i))| < M1.maxSlope)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ)
      (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i))) :
      Space (N.factor.ordinaryCount + 1)) - D.parameterCenter‖ < M1.pSlack) :
    argsFrom D (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
      (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL vL (θL + Δ) ∈
      M1.domain := by
  have hL : θL < θL + Δ := by linarith
  have hEbound : ∀ i, |annulusChi N (fun i => xL (Fin.castAdd 2 i))
      (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * θL +
        (D.β (D.σ (.inl i)) : ℝ) * vL)| < M1.amp := fun i =>
    l2_fwd_amp_lt C N D hDa hDβ xL hxL θL vL hθL hvL M1.amp hcapE i
  have hHbound : ∀ i, |annulusChi N (fun i => xL (Fin.castAdd 2 i))
      (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * (θL + Δ) +
        (D.β (D.σ (.inr i)) : ℝ) * vL +
        (D.β (D.σ (.inr i)) : ℝ) *
          (signedAmp C N (fun i => xL (Fin.castAdd 2 i)) *
            ((θL + Δ) - θL)))| < M1.amp := by
    intro i
    have hlen : (θL + Δ) - θL = Δ := by ring
    rw [hlen]
    have eA : ((D.a (D.σ (.inr i)) : ℚ):ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (.inr i)) : ℚ):ℝ) := by
      rw [hDa]
    have eB : ((D.β (D.σ (.inr i)) : ℚ):ℝ) =
        ((N.profiles.statePower (D.σ (.inr i)) : ℚ):ℝ) := by
      rw [hDβ]
    rw [eA, eB]
    have hprof : |annulusChi N (fun i => xL (Fin.castAdd 2 i))
        (D.σ (.inr i)) *
        Real.exp (((C.sign * N.profiles.clockPower (D.σ (.inr i)) : ℚ) : ℝ) *
            (θL + Δ) +
          (((N.profiles.statePower (D.σ (.inr i)) : ℚ)) : ℝ) *
            W (θL + Δ))| ≤ ε := by
      have hmem : θL + Δ ∈ Set.Icc θL (θL + Δ) :=
        ⟨le_add_of_nonneg_right hΔ.le, le_refl _⟩
      have h := (hEnds (θL + Δ) hmem (D.σ (.inr i))).le
      exact h
    exact trim_cancelled_lt _ _ _ _ _ _ _ _ _ _ _ _ rfl hZ (hβ _)
      hβmax.le hε hprof hcapH
  exact l2_args_mem_domain C N kap A0c hkap hA0c hksign m hm hsep βmax hβmax
    hβ D hDσ hDa hDβ hDκ hDlower M1 _ _ _ _ _ _ hL hnear hδ hslope hEbound
    hHbound hη

#print axioms fwd_admit

end Hilbert16.TerminalAnnuli
