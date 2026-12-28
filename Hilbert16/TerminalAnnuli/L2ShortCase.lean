import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.L2FwdAdmit
import Hilbert16.TerminalAnnuli.L2KSign
import Hilbert16.TerminalAnnuli.L2LongCover
import Hilbert16.TerminalAnnuli.L2PathPack
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.L2ShortClose
import Hilbert16.TerminalAnnuli.L2Sign
import Hilbert16.TerminalAnnuli.L2SpecData
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.PathClock
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Short increasing subarcs are represented by short letters

For an actual subarc of a bounded-slope logarithmic annulus whose signed
clock increases by less than the short-letter length, the single passage
over the whole clock interval is admitted by the large room, and the short
letter of the cell represents the whole subarc.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Short increasing subarcs are represented by the short letters. -/
theorem l2_short_cover (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (hm1 : N.statePower = 1) (hc0 : N.clockPower = 0)
    (hε : 0 ≤ ε) (hεR : ε < N.factor.radius / 2)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (hA0c : A0c ≠ 0)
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
    (hDF : D.factor = N.factor.field)
    (M1 : MixedRoom D.spec) (Lmax : ℝ)
    (sys : ∀ i j, TerminalLetterSystem (shortPresentation C i j D M1 Lmax))
    (Cmax Z : ℝ)
    (hZ : Cmax * (4 * N.factor.field.bound / N.factor.radius) *
      (2 * N.profiles.count * ε) * (2 / (m / 2)) ≤ Z)
    (hsmallC : βmax * Cmax * ε ≤ (m / 2) / 2)
    (hcap1E : ε ≤ M1.amp) (hcap1H : ε * Real.exp (βmax * Z) < M1.amp)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hCmax : |signedAmp C N (A.parameter V)| ≤ Cmax)
    (hnear : |signedAmp C N (A.parameter V) - A0c| < |A0c|)
    (hδ : |signedAmp C N (A.parameter V) - A0c| < m / (2 * βmax))
    (hslope1 : |signedAmp C N (A.parameter V)| < M1.maxSlope)
    (hη1 : ‖(Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) : Space (N.factor.ordinaryCount + 1)) -
        D.parameterCenter‖ < M1.pSlack)
    (hinc : (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish)
    (hshort : (C.sign : ℝ) * logClockAlong P V curve finish -
      (C.sign : ℝ) * logClockAlong P V curve start < Lmax) :
    ∃ i j, Nonempty (TerminalSubarc
      (shortLetter C i j D M1 Lmax (sys i j) N.factor.ordinary (signedAmp C N)
        (annulusChi N)) V curve start finish) := by
  have hksign := ksign_eq kap A0c hA0c hkap
  set θL := (C.sign : ℝ) * logClockAlong P V curve start with hθLdef
  set θR := (C.sign : ℝ) * logClockAlong P V curve finish with hθRdef
  set vL := logStateAlong P V curve start with hvLdef
  obtain ⟨W, hWL, _, hfacts⟩ := l2_path_pack C N hm1 hc0 hεR V hV curve start finish h hinc
  set xL : Space (a + 2) := Fin.append (A.parameter V) (planeCoordinates (curve start))
    with hxLdef
  have hxL : xL ∈ P.region := h.admissible start (left_mem_Icc.mpr h.ordered.le)
  have hpL : (fun i => xL (Fin.castAdd 2 i)) = A.parameter V := append_castAdd_param _ _
  obtain ⟨hκ', hκ, _⟩ := sign_preserved (kap : ℝ) hksign A0c
    (signedAmp C N (A.parameter V)) hA0c hkap hnear
  rw [← hDκ] at hκ hκ'
  have hdisp : ∀ s t, θL ≤ s → s ≤ t → t ≤ θR →
      |W t - W s - signedAmp C N (A.parameter V) * (t - s)| ≤ Z :=
    fun s t hs hst ht => l2_path_disp C N hε A0c m hm hsep βmax hβmax hβ (A.parameter V)
      W θL θR hfacts Cmax Z hCmax hZ hsmallC hδ hs hst ht
  have hlen : θL + (θR - θL) = θR := by ring
  have hdom : argsFrom D (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)) (annulusChi N (A.parameter V))
      θL vL θR ∈ M1.domain := by
    have hZf : |W (θL + (θR - θL)) - vL - signedAmp C N (A.parameter V) * (θR - θL)| ≤ Z := by
      have := hdisp θL θR le_rfl hinc.le le_rfl
      rw [hWL] at this
      rw [hlen]
      exact this
    have h1 := fwd_admit C N hε kap A0c hkap hA0c hksign m hm hsep βmax hβmax hβ D hDσ hDa
      hDβ hDκ hDlower M1 xL hxL θL vL rfl rfl (θR - θL) (by linarith) W
      (by rw [hpL, hlen]; exact fun ϑ hϑ => (hfacts ϑ hϑ).2.1)
      Z (by rw [hpL]; exact hZf) Cmax (by rw [hpL]; exact hCmax) hcap1E hcap1H
      (by rw [hpL]; exact hnear) (by rw [hpL]; exact hδ) (by rw [hpL]; exact hslope1)
      (by rw [hpL]; exact hη1)
    rw [hpL, hlen] at h1
    exact h1
  exact short_case_closed C N hm1 hc0 D M1 Lmax hDa hDβ hDF sys V curve start finish h
    θL vL θR rfl rfl rfl hinc hshort hκ hκ' hdom

#print axioms l2_short_cover

end Hilbert16.TerminalAnnuli
