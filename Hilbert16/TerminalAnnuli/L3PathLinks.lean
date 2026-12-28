import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.ConjAnalytic
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3LayerZero
import Hilbert16.TerminalAnnuli.L3Links
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathFacts
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3ShiftDeriv
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Letter values along actual paths over the straightened atlas

For an actual path of an annulus field whose proposed ends lie where the
straightened slope is analytic, the letter values over the straightened
atlas are the oriented logarithmic clocks and the straightened states of the
path, the letter slope is the straightened slope `A / b_L`, and the path
facts of the straightening cell hold on the clock interval.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Letter values and path facts along an actual path. -/
theorem l3_path_links (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusData P ε)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    {S0 : Finset (Fin N.profiles.count)} (T : L3Setup N.factor.ordinaryCount N.profiles.count S0)
    (hTF : T.F = symmField N.factor.field)
    (hβ : ∀ j, ((N.profiles.statePower j : ℚ) : ℝ) = T.β j)
    (ha0 : ∀ j ∈ S0, C.sign * N.profiles.clockPower j = 0)
    (hs : T.PathSmall ε) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2)
    (i j : Fin C.count) {nL nR : ℕ}
    (L : LogLayerData nL nR S0.card N.profiles.count N.factor.ordinaryCount)
    (hτs : ∀ s, L.I.τ (.inr (.inr s)) = (S0.orderIsoOfFin rfl s).1)
    (hLβ : L.I.β = N.profiles.statePower)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball T.o0 (T.δ / 2))
    (hy : Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall)
        N.factor.ordinary (signedAmpD C N) (annulusChiD N) V) (endpointPair (γ α) (γ β)) ∈
      gUBase (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i j T L
        (fun j => C.sign * N.profiles.clockPower j)) :
    ∃ W : ℝ → ℝ,
      gΘL (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i
          (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
            hsmall) N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
            (endpointPair (γ α) (γ β))) = (C.sign : ℝ) * logClockAlong P V γ α ∧
      gΥL (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i
          (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
            hsmall) N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
            (endpointPair (γ α) (γ β))) =
        T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
          (W ((C.sign : ℝ) * logClockAlong P V γ α)) ∧
      gΘR (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) j
          (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
            hsmall) N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
            (endpointPair (γ α) (γ β))) = (C.sign : ℝ) * logClockAlong P V γ β ∧
      gΥR (G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) j
          (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
            hsmall) N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
            (endpointPair (γ α) (γ β))) =
        T.straightState (N.factor.ordinary (A.parameter V)) (annulusChiD N (A.parameter V))
          (W ((C.sign : ℝ) * logClockAlong P V γ β)) ∧
      gPhat (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall) i T L
          (fun j => C.sign * N.profiles.clockPower j)
          (Fin.append (genLayerParam (l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀
            hsmall) N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
            (endpointPair (γ α) (γ β))) =
        signedAmpD C N (A.parameter V) / T.bAt (N.factor.ordinary (A.parameter V))
          (annulusChiD N (A.parameter V)) (W ((C.sign : ℝ) * logClockAlong P V γ α)) ∧
      ∀ ϑ ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α) ((C.sign : ℝ) * logClockAlong P V γ β),
        (∀ j, |logTrajProfiles (fun j => C.sign * N.profiles.clockPower j)
          N.profiles.statePower (annulusChiD N (A.parameter V)) ϑ (W ϑ) j| < ε) ∧
        HasDerivAt W (signedAmpD C N (A.parameter V) * T.F.realValue (Fin.append (Fin.append
          (N.factor.ordinary (A.parameter V))
          (logTrajProfiles (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower
            (annulusChiD N (A.parameter V)) ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ ∧
        HasDerivAt (fun θ => T.straightState (N.factor.ordinary (A.parameter V))
            (annulusChiD N (A.parameter V)) (W θ))
          ((signedAmpD C N (A.parameter V) / T.bAt (N.factor.ordinary (A.parameter V))
              (annulusChiD N (A.parameter V)) (W ((C.sign : ℝ) * logClockAlong P V γ α))) *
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
  set G := l3GenAtlas C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall with hG
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  set aq : Fin N.profiles.count → ℚ := fun j => C.sign * N.profiles.clockPower j with haq
  set y := Fin.append (genLayerParam G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V)
    (endpointPair (γ α) (γ β)) with hydef
  obtain ⟨W, hWs, hWf, hfacts⟩ := l3_path_facts C N hm hc hε T hTF hβ ha0 hs V hV γ hαβ hγ hreg
    hinc hord
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  -- chart memberships of the ends
  have hch := hy.1.1
  have hdomL : Fin.append (C.param V) (planeCoordinates (γ α)) ∈ C.domain i := by
    have h1 := hch.1
    rw [gleftPt_letter_pt G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V (γ α) (γ β)] at h1
    have h2 : cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
        (planeCoordinates (γ α))) ∈ C.domain i := h1.1
    rw [cpt_param] at h2
    exact h2
  have hdomR : Fin.append (C.param V) (planeCoordinates (γ β)) ∈ C.domain j := by
    have h1 := hch.2
    rw [grightPt_letter_pt G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V (γ α) (γ β)] at h1
    have h2 : cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
        (planeCoordinates (γ β))) ∈ C.domain j := h1.1
    rw [cpt_param] at h2
    exact h2
  have hidL := C.identity V hV i (γ α) (hreg α hαI) hdomL
  have hidR := C.identity V hV j (γ β) (hreg β hβI) hdomR
  obtain ⟨hΘL0, hΥL0⟩ := l3_left_values C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall i
    (signedAmpD C N) V (γ α) (γ β)
  obtain ⟨hΘR0, hΥR0⟩ := l3_right_values C N.factor.ordinary (annulusChiD N) T ε₀ hε₀ hsmall j
    (signedAmpD C N) V (γ α) (γ β)
  have hΘL : gΘL (G := G) i y = (C.sign : ℝ) * logClockAlong P V γ α := by
    rw [hΘL0, hidL.1]; rfl
  have hΘR : gΘR (G := G) j y = (C.sign : ℝ) * logClockAlong P V γ β := by
    rw [hΘR0, hidR.1]; rfl
  have hvL : C.state i (Fin.append (C.param V) (planeCoordinates (γ α))) =
      W ((C.sign : ℝ) * logClockAlong P V γ α) := by rw [hidL.2, hWs]; rfl
  have hvR : C.state j (Fin.append (C.param V) (planeCoordinates (γ β))) =
      W ((C.sign : ℝ) * logClockAlong P V γ β) := by rw [hidR.2, hWf]; rfl
  have hΥL : gΥL (G := G) i y = T.straightState ord χ (W ((C.sign : ℝ) * logClockAlong P V γ α)) := by
    rw [hΥL0, hvL]
  have hΥR : gΥR (G := G) j y = T.straightState ord χ (W ((C.sign : ℝ) * logClockAlong P V γ β)) := by
    rw [hΥR0, hvR]
  -- the slope
  have hθαI : (C.sign : ℝ) * logClockAlong P V γ α ∈ Icc ((C.sign : ℝ) * logClockAlong P V γ α)
      ((C.sign : ℝ) * logClockAlong P V γ β) := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts _ hθαI).1
  have hLβ' : ∀ j, ((L.I.β j : ℚ) : ℝ) = T.β j := fun j => by rw [hLβ]; exact hβ j
  have hXα' : ∀ j, |logTrajProfiles aq L.I.β χ ((C.sign : ℝ) * logClockAlong P V γ α)
      (W ((C.sign : ℝ) * logClockAlong P V γ α)) j| < ε := by rw [hLβ]; exact hXα
  have hb := gBhat_link G i T L aq hτs hLβ' ha0 y ord χ _ _
    (gord_letter G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    (gchi_letter G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _) hΘL hΥL hord
    (L3Setup.slow_half hs _ hXα') (L3Setup.straighten_slow_small hs ord hord _ hXα')
  have hphat : gPhat G i T L aq y = signedAmpD C N p /
      T.bAt ord χ (W ((C.sign : ℝ) * logClockAlong P V γ α)) := by
    unfold gPhat gA
    rw [hb, geta_letter, Fin.snoc_last]
  exact ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩

#print axioms l3_path_links

end Hilbert16.TerminalAnnuli
