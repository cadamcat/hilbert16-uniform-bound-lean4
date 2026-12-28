import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2Bridge
import Hilbert16.TerminalAnnuli.L2MainRight
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimDecay
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.Passages
/-!
# Main-kernel admission via decayed amplitudes

The main kernel runs on the trimmed interval with the forward-trim state.
Left amplitudes are decayed outer profiles and right amplitudes are
cancelled decayed profiles; both fit under strict room caps. Exactness of
the forward trim identifies its state with the path state.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Main-kernel passages are admitted. -/
theorem main_admit (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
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
    (M1 : MixedRoom D.spec) (M : MixedRoom D.spec)
    (xL : Space (a + 2)) (hxL : xL ∈ P.region)
    (θL θR Δ : ℝ) (hΔ : 0 < Δ) (hlenMain : θL + Δ < θR - Δ)
    (W Fv : ℝ → ℝ) (ε₀ : ℝ)
    (hW : ∀ ϑ ∈ Set.Icc θL θR, HasDerivAt W
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i)) * Fv ϑ) ϑ)
    (hF : ∀ ϑ ∈ Set.Icc θL θR, |Fv ϑ - 1| ≤ ε₀)
    (hsmall : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ) *
      signedAmp C N (fun i => xL (Fin.castAdd 2 i))| * ε₀ ≤ (m / 2) / 2)
    (hEnds : ∀ ϑ ∈ Set.Icc θL θR, ∀ j,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N (fun i => xL (Fin.castAdd 2 i))) W ϑ j| < ε)
    (hcv1 : fwdPass D M1 Δ (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
      (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL
      (W θL) = W (θL + Δ))
    (Z : ℝ)
    (hZ : |W (θR - Δ) - fwdPass D M1 Δ
      (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
      (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL (W θL) -
      signedAmp C N (fun i => xL (Fin.castAdd 2 i)) *
        ((θR - Δ) - (θL + Δ))| ≤ Z)
    (hcapE : ε * Real.exp (-(m / 4) * Δ) < M.amp)
    (hcapH : ε * Real.exp (-(m / 4) * Δ) * Real.exp (βmax * Z) < M.amp)
    (hnear : |signedAmp C N (fun i => xL (Fin.castAdd 2 i)) - A0c| < |A0c|)
    (hδ : |signedAmp C N (fun i => xL (Fin.castAdd 2 i)) - A0c| <
      m / (2 * βmax))
    (hslope : |signedAmp C N (fun i => xL (Fin.castAdd 2 i))| < M.maxSlope)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ)
      (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i))) :
      Space (N.factor.ordinaryCount + 1)) - D.parameterCenter‖ < M.pSlack) :
    argsFrom D (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
      (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
      (annulusChi N (fun i => xL (Fin.castAdd 2 i))) (θL + Δ)
      (fwdPass D M1 Δ (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
        (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
        (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL (W θL))
      (θR - Δ) ∈ M.domain := by
  have hLR : θL < θR := by linarith
  have hmemL : θL ∈ Set.Icc θL θR := ⟨le_refl _, hLR.le⟩
  have hmemR : θR ∈ Set.Icc θL θR := ⟨hLR.le, le_refl _⟩
  have hlenD : θL + Δ ≤ θR := by linarith
  have hlenM : θL ≤ θR - Δ := by linarith
  have hEbound : ∀ i, |annulusChi N (fun i => xL (Fin.castAdd 2 i))
      (D.σ (.inl i)) *
      Real.exp ((D.a (D.σ (.inl i)) : ℝ) * (θL + Δ) +
        (D.β (D.σ (.inl i)) : ℝ) *
          (fwdPass D M1 Δ (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
            (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
            (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL
            (W θL)))| < M.amp := by
    intro i
    rw [hcv1]
    have eA : ((D.a (D.σ (.inl i)) : ℚ):ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (.inl i)) : ℚ):ℝ) := by
      rw [hDa]
    have eB : ((D.β (D.σ (.inl i)) : ℚ):ℝ) =
        ((N.profiles.statePower (D.σ (.inl i)) : ℚ):ℝ) := by
      rw [hDβ]
    rw [eA, eB]
    have hmem : D.σ (.inl i) ∈ l2LeftSet C N A0c := by
      rw [hDσ]
      exact partitionEquiv_inl _ i
    have hdec := l2_trimmed_left_le C N A0c m hm hsep βmax hβmax hβ _ hδ _
      W Fv ε₀ ε θL θR Δ hW hF hsmall
      (fun j hj => ((hEnds θL hmemL j).le)) hΔ hlenD (D.σ (.inl i)) hmem
    exact lt_of_le_of_lt hdec hcapE
  have hZ' : |W (θR - Δ) - W (θL + Δ) -
      signedAmp C N (fun i => xL (Fin.castAdd 2 i)) *
        ((θR - Δ) - (θL + Δ))| ≤ Z := by
    rw [← hcv1]
    exact hZ
  have hHbound : ∀ i, |annulusChi N (fun i => xL (Fin.castAdd 2 i))
      (D.σ (.inr i)) *
      Real.exp ((D.a (D.σ (.inr i)) : ℝ) * (θR - Δ) +
        (D.β (D.σ (.inr i)) : ℝ) *
          (fwdPass D M1 Δ (N.factor.ordinary (fun i => xL (Fin.castAdd 2 i)))
            (signedAmp C N (fun i => xL (Fin.castAdd 2 i)))
            (annulusChi N (fun i => xL (Fin.castAdd 2 i))) θL
            (W θL)) +
        (D.β (D.σ (.inr i)) : ℝ) *
          (signedAmp C N (fun i => xL (Fin.castAdd 2 i)) *
            ((θR - Δ) - (θL + Δ))))| < M.amp := by
    intro i
    rw [hcv1]
    have eA : ((D.a (D.σ (.inr i)) : ℚ):ℝ) =
        ((C.sign * N.profiles.clockPower (D.σ (.inr i)) : ℚ):ℝ) := by
      rw [hDa]
    have eB : ((D.β (D.σ (.inr i)) : ℚ):ℝ) =
        ((N.profiles.statePower (D.σ (.inr i)) : ℚ):ℝ) := by
      rw [hDβ]
    rw [eA, eB]
    have hmem : D.σ (.inr i) ∉ l2LeftSet C N A0c := by
      rw [hDσ]
      exact partitionEquiv_inr _ i
    have hendR : ∀ j ∉ l2LeftSet C N A0c,
        |clockProfiles
          (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
          (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
          (annulusChi N (fun i => xL (Fin.castAdd 2 i))) W θR j| ≤ ε :=
      fun j _ => ((hEnds θR hmemR j).le)
    have hmain := l2_main_right_le C N A0c m hm hsep βmax hβmax hβ _ hδ _
      W Fv ε₀ ε hε θL θR Δ (W (θL + Δ)) ((θR - Δ) - (θL + Δ))
      (W (θR - Δ) - W (θL + Δ) -
        signedAmp C N (fun i => xL (Fin.castAdd 2 i)) *
          ((θR - Δ) - (θL + Δ))) Z hW hF hsmall hendR rfl hZ' hΔ hlenM
      (D.σ (.inr i)) hmem
    exact lt_of_le_of_lt hmain hcapH
  exact l2_args_mem_domain C N kap A0c hkap hA0c hksign m hm hsep βmax hβmax
    hβ D hDσ hDa hDβ hDκ hDlower M _ _ _ _ _ _ hlenMain hnear hδ hslope
    hEbound hHbound hη

#print axioms main_admit

end Hilbert16.TerminalAnnuli
