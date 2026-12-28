import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsAdmit
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2RevOuter
import Hilbert16.TerminalAnnuli.L2ReverseFields
import Hilbert16.TerminalAnnuli.L2ReverseRates
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.L2TrimCancel
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Backward trim admission via the reversed spec

The backward trim runs in the reversed clock at slope `-A₀`. Rates come
from the transfer, the sign from the forward sign, outer amplitudes mirror
forward profiles, and cancelled amplitudes use short-displacement
cancellation with interior path profiles (no reversed path theory needed).
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Backward trim passages are admitted. -/
theorem bwd_admit (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hε : 0 ≤ ε)
    (A0c : ℝ) (m : ℝ) (hm : 0 < m) (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (βmax : ℝ) (hβmax : 0 < βmax)
    (hβ : ∀ j, |(((N.profiles.statePower j : ℚ)) : ℝ)| ≤ βmax)
    (D : LogSpecData (leftCount (l2LeftSet C N A0c))
      (rightCount (l2LeftSet C N A0c)) N.profiles.count N.factor.ordinaryCount)
    (hDσ : D.σ = partitionEquiv (l2LeftSet C N A0c))
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower)
    (hDlower : D.lower = m)
    (M2 : MixedRoom D.reverse.spec)
    (xR : Space (a + 2)) (hxR : xR ∈ P.region)
    (θR vR : ℝ)
    (hθR : θR = (C.sign : ℝ) * Real.log (P.coordinate xR).1)
    (hvR : vR = Real.log (P.coordinate xR).2)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (W : ℝ → ℝ)
    (hEnds : ∀ ϑ ∈ Set.Icc (θR - Δ) θR, ∀ j,
      |clockProfiles
        (fun j => (((C.sign * N.profiles.clockPower j : ℚ)) : ℝ))
        (fun j => (((N.profiles.statePower j : ℚ)) : ℝ))
        (annulusChi N (fun i => xR (Fin.castAdd 2 i))) W ϑ j| < ε)
    (Z : ℝ)
    (hZ : |W (θR - Δ) - vR -
      (-signedAmp C N (fun i => xR (Fin.castAdd 2 i))) * Δ| ≤ Z)
    (hcapE : ε ≤ M2.amp)
    (hcapH : ε * Real.exp (βmax * Z) < M2.amp)
    (hδ : |signedAmp C N (fun i => xR (Fin.castAdd 2 i)) - A0c| <
      m / (2 * βmax))
    (hκf : (D.κ : ℝ) * signedAmp C N (fun i => xR (Fin.castAdd 2 i)) =
      |signedAmp C N (fun i => xR (Fin.castAdd 2 i))|)
    (hA0f : signedAmp C N (fun i => xR (Fin.castAdd 2 i)) ≠ 0)
    (hslope : |-signedAmp C N (fun i => xR (Fin.castAdd 2 i))| < M2.maxSlope)
    (hη : ‖(Fin.snoc (α := fun _ => ℝ)
      (N.factor.ordinary (fun i => xR (Fin.castAdd 2 i)))
      (-signedAmp C N (fun i => xR (Fin.castAdd 2 i))) :
      Space (N.factor.ordinaryCount + 1)) - D.reverse.parameterCenter‖ <
      M2.pSlack) :
    argsFrom D.reverse (N.factor.ordinary (fun i => xR (Fin.castAdd 2 i)))
      (-signedAmp C N (fun i => xR (Fin.castAdd 2 i)))
      (annulusChi N (fun i => xR (Fin.castAdd 2 i))) (-θR) vR (-θR + Δ) ∈
      M2.domain := by
  have hLr : -θR < -θR + Δ := by linarith
  have hκr : ((D.reverse.κ : ℚ) : ℝ) *
      (-signedAmp C N (fun i => xR (Fin.castAdd 2 i))) =
      |-signedAmp C N (fun i => xR (Fin.castAdd 2 i))| :=
    reverse_sign D _ hκf
  have hAr : -signedAmp C N (fun i => xR (Fin.castAdd 2 i)) ≠ 0 :=
    neg_ne_zero.mpr hA0f
  have hleft : ∀ i, D.reverse.lower / 2 <
      -(((D.reverse.a (D.reverse.σ (.inl i)) : ℚ) : ℝ) +
        (((D.reverse.β (D.reverse.σ (.inl i)) : ℚ)) : ℝ) *
          (-signedAmp C N (fun i => xR (Fin.castAdd 2 i)))) :=
    fun i => l2_rev_left_side C N A0c m hm hsep βmax hβmax hβ _ hδ D hDσ hDa
      hDβ hDlower i
  have hright : ∀ i, D.reverse.lower / 2 <
      (((D.reverse.a (D.reverse.σ (.inr i)) : ℚ) : ℝ) +
        (((D.reverse.β (D.reverse.σ (.inr i)) : ℚ)) : ℝ) *
          (-signedAmp C N (fun i => xR (Fin.castAdd 2 i)))) :=
    fun i => l2_rev_right_side C N A0c m hm hsep βmax hβmax hβ _ hδ D hDσ hDa
      hDβ hDlower i
  have hEbound : ∀ i, |annulusChi N (fun i => xR (Fin.castAdd 2 i))
      (D.reverse.σ (.inl i)) *
      Real.exp (((D.reverse.a (D.reverse.σ (.inl i)) : ℚ) : ℝ) * (-θR) +
        (((D.reverse.β (D.reverse.σ (.inl i)) : ℚ)) : ℝ) * vR)| <
      M2.amp := by
    intro i
    have hmemL : θR - Δ ∈ Set.Icc (θR - Δ) θR :=
      ⟨le_refl _, by linarith⟩
    exact lt_of_lt_of_le
      (l2_rev_outer_amp_lt C N A0c D hDσ hDa hDβ xR hxR θR vR hθR hvR i)
      hcapE
  have hHbound : ∀ i, |annulusChi N (fun i => xR (Fin.castAdd 2 i))
      (D.reverse.σ (.inr i)) *
      Real.exp (((D.reverse.a (D.reverse.σ (.inr i)) : ℚ) : ℝ) * (-θR + Δ) +
        (((D.reverse.β (D.reverse.σ (.inr i)) : ℚ)) : ℝ) * vR +
        (((D.reverse.β (D.reverse.σ (.inr i)) : ℚ)) : ℝ) *
          ((-signedAmp C N (fun i => xR (Fin.castAdd 2 i))) *
            ((-θR + Δ) - (-θR))))| < M2.amp := by
    intro i
    have hlen : (-θR + Δ) - (-θR) = Δ := by ring
    rw [hlen]
    have eidx : D.reverse.σ (.inr i) = D.σ (Sum.inl i) := by
      rw [reverse_σ, hDσ]
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
    rw [eidx]
    have eA : ((D.reverse.a (D.σ (Sum.inl i)) : ℚ) : ℝ) * (-θR + Δ) =
        (((C.sign * N.profiles.clockPower (D.σ (Sum.inl i)) : ℚ)) : ℝ) *
          (θR - Δ) := by
      have f1 : ((D.reverse.a (D.σ (Sum.inl i)) : ℚ) : ℝ) =
          -(((D.a (D.σ (Sum.inl i)) : ℚ)) : ℝ) := by
        rw [reverse_a]
        push_cast
        ring
      rw [f1]
      have f2 : ((D.a (D.σ (Sum.inl i)) : ℚ) : ℝ) =
          ((C.sign * N.profiles.clockPower (D.σ (Sum.inl i)) : ℚ) : ℝ) := by
        rw [hDa]
      rw [f2]
      ring
    have eB : ((D.reverse.β (D.σ (Sum.inl i)) : ℚ) : ℝ) =
        ((N.profiles.statePower (D.σ (Sum.inl i)) : ℚ) : ℝ) := by
      have g1 : ((D.reverse.β (D.σ (Sum.inl i)) : ℚ) : ℝ) =
          ((D.β (D.σ (Sum.inl i)) : ℚ) : ℝ) := by
        rw [reverse_β]
      rw [g1]
      have g2 : ((D.β (D.σ (Sum.inl i)) : ℚ) : ℝ) =
          ((N.profiles.statePower (D.σ (Sum.inl i)) : ℚ) : ℝ) := by
        rw [hDβ]
      rw [g2]
    rw [eA, eB]
    have hmem : θR - Δ ∈ Set.Icc (θR - Δ) θR :=
      ⟨le_refl _, by linarith⟩
    have hprof : |annulusChi N (fun i => xR (Fin.castAdd 2 i))
        (D.σ (Sum.inl i)) *
        Real.exp (((C.sign * N.profiles.clockPower (D.σ (Sum.inl i)) : ℚ) : ℝ) *
            (θR - Δ) +
          (((N.profiles.statePower (D.σ (Sum.inl i)) : ℚ)) : ℝ) *
            W (θR - Δ))| ≤ ε :=
      ((hEnds (θR - Δ) hmem (D.σ (Sum.inl i))).le)
    exact trim_cancelled_lt _ _ _ _ _ _ _ _ _ _ _ _ rfl hZ (hβ _)
      hβmax.le hε hprof hcapH
  exact argsFrom_mem_domain D.reverse M2 _ _ _ _ _ _ hLr hκr hAr hslope hleft
    hright hEbound hHbound hη

#print axioms bwd_admit

end Hilbert16.TerminalAnnuli
