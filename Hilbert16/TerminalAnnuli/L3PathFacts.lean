import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ClockBounds
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.L2PathPack
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# The straightened law along actual subarcs of a straightening cell

For an increasing subarc of a logarithmic annulus whose ordinary block lies
in a straightening cell built from the real-symmetric factor, with small
original profiles, the logarithmic state as a function of the oriented clock
has a straightened state solving the straightened logarithmic equation with
the single slope `A / b_L`; along the path the straightened factor and its
flat version agree.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Clock-interval facts of an increasing subarc in a straightening cell. -/
theorem l3_path_facts (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    {S0 : Finset (Fin N.profiles.count)} (T : L3Setup N.factor.ordinaryCount N.profiles.count S0)
    (hTF : T.F = symmField N.factor.field)
    (hβ : ∀ j, ((N.profiles.statePower j : ℚ) : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, C.sign * N.profiles.clockPower j = 0)
    (hs : T.PathSmall ε)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) {start finish : ℝ} (hsf : start < finish)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hreg : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V curve start <
      (C.sign : ℝ) * logClockAlong P V curve finish)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball T.o0 (T.δ / 2)) :
    ∃ W : ℝ → ℝ,
      W ((C.sign : ℝ) * logClockAlong P V curve start) = logStateAlong P V curve start ∧
      W ((C.sign : ℝ) * logClockAlong P V curve finish) = logStateAlong P V curve finish ∧
      ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
          ((C.sign : ℝ) * logClockAlong P V curve finish),
        (∀ j, |logTrajProfiles (fun j => C.sign * N.profiles.clockPower j)
          N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ (W ϑ) j| < ε) ∧
        HasDerivAt W (signedAmpD C N (A.parameter V) * T.F.realValue (Fin.append (Fin.append
          (N.factor.ordinary (A.parameter V))
          (logTrajProfiles (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower
            (annulusChiD N (A.parameter V)) ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ ∧
        HasDerivAt (fun θ => T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W θ))
          ((signedAmpD C N (A.parameter V) / T.bAt (N.factor.ordinary (A.parameter V))
              (annulusChiD N (A.parameter V)) (W ((C.sign : ℝ) * logClockAlong P V curve start))) *
            T.field.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
              (logTrajProfiles (fun j => C.sign * N.profiles.clockPower j)
                N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
                (T.straightState (N.factor.ordinary (A.parameter V))
                  (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ ∧
        T.flatField.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
              (logTrajProfiles (fun j => C.sign * N.profiles.clockPower j)
                N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
                (T.straightState (N.factor.ordinary (A.parameter V))
                  (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ))) =
          T.field.realValue (Fin.append (Fin.append (N.factor.ordinary (A.parameter V))
              (logTrajProfiles (fun j => C.sign * N.profiles.clockPower j)
                N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ
                (T.straightState (N.factor.ordinary (A.parameter V))
                  (annulusChiD N (A.parameter V)) (W ϑ)))) (fun _ : Fin 1 => (0 : ℝ))) := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  set aq : Fin N.profiles.count → ℚ := fun j => C.sign * N.profiles.clockPower j with haq
  set βq := N.profiles.statePower with hβq
  obtain ⟨W, _, hleft, hder⟩ := path_log_clock_signedD P N hm hc V hV curve hsf hγ hreg
    C.sign C.sign_cases
  have hfacts0 := path_clock_factsD P N hm hc V hV curve hsf hγ hreg C.sign C.sign_cases hε W
    hleft hder
  have hWs := hleft start (left_mem_Icc.mpr hsf.le)
  have hWf := hleft finish (right_mem_Icc.mpr hsf.le)
  have hfacts : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
      ((C.sign : ℝ) * logClockAlong P V curve finish), _ := fun ϑ hϑ =>
    hfacts0 ϑ (by rw [uIcc_of_le hinc.le]; exact hϑ)
  have hX : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
      ((C.sign : ℝ) * logClockAlong P V curve finish),
      ∀ j, |logTrajProfiles aq βq χ ϑ (W ϑ) j| < ε := by
    intro ϑ hϑ j
    have := (hfacts ϑ hϑ).2.1 j
    rw [clockProfiles_eq_trajD] at this
    exact this
  have hconv : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
      ((C.sign : ℝ) * logClockAlong P V curve finish),
      clockFactorD N p C.sign W ϑ = T.F.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq βq χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ))) := by
    intro ϑ hϑ
    have hmem := L3Setup.args_mem hs ord hord _ (hX ϑ hϑ)
    have hmem' : complexify (Fin.append (Fin.append ord (logTrajProfiles aq βq χ ϑ (W ϑ)))
        (fun _ : Fin 1 => (0 : ℝ))) ∈ N.factor.field.domain := by
      rw [hTF] at hmem; exact hmem.1
    rw [hTF, symmField_realValue _ _ hmem']
    unfold clockFactorD
    rw [clockProfiles_eq_trajD]
  have hv : ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V curve start)
      ((C.sign : ℝ) * logClockAlong P V curve finish),
      HasDerivAt W (signedAmpD C N p * T.F.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq βq χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    rw [← hconv ϑ hϑ]
    exact (hfacts ϑ hϑ).1
  have hlaw := T.straight_path_law aq βq hβ ha0 ord hord χ (signedAmpD C N p) W hv
    (fun ϑ hϑ => L3Setup.args_mem hs ord hord _ (hX ϑ hϑ))
    (fun ϑ hϑ => L3Setup.slow_half hs _ (hX ϑ hϑ))
    (fun ϑ hϑ => L3Setup.straighten_slow_small hs ord hord _ (hX ϑ hϑ))
  refine ⟨W, hWs, hWf, fun ϑ hϑ => ⟨hX ϑ hϑ, hv ϑ hϑ, hlaw ϑ hϑ, ?_⟩⟩
  exact T.flat_realValue_eq _
    (L3Setup.straight_args_mem hs aq βq hβ ha0 ord hord χ ϑ (W ϑ) (hX ϑ hϑ))

#print axioms l3_path_facts

end Hilbert16.TerminalAnnuli
