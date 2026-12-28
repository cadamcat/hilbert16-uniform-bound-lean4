import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.AnnulusDataDyn
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3InverseUse
import Hilbert16.TerminalAnnuli.L3LayerZero
import Hilbert16.TerminalAnnuli.L3Links
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathFacts
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Recover
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Actual subarcs lie in the analytic-slope base

For an increasing piece of an actual path of a cell with chart-admitted
ends, small profiles and the ordinary block near the cell center, the letter
point lies in the chart set of the straightened atlas (the shift points lie
in the half ball with slow profiles below the slow cut), the straightened
slow amplitudes lie in the inverse ball and the un-straightened ones in the
average ball.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Straightened shift points of small profiles. -/
theorem l3_shift_mem {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) (ord : Space N.factor.ordinaryCount)
    (hord : complexify ord ∈ ball Z.T.o0 (Z.T.δ / 2)) (χ : Space N.profiles.count) (θ v : ℝ)
    (hX : ∀ j, |logTrajProfiles (l3aq C N) N.profiles.statePower χ θ v j| < ε) :
    slowCurve ord (L3Setup.slowRestrictR (S0 := Z.S0) χ) Z.T.D Z.T.Ws v ∈
      ball (Fin.append Z.T.o0 0) (Z.T.δ / 2) ∩ slowSmall Z.ε₀ := by
  have hδ := Z.T.δ_pos
  rw [Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θ v]
  refine ⟨(append_mem_ball_iff _ _ _ _ (by linarith)).mpr ⟨hord, ?_⟩, ?_⟩
  · rw [mem_ball, dist_zero_right, pi_norm_lt_iff (by linarith)]
    intro s
    simp only [slowRestrict, complexify, Complex.norm_real, Real.norm_eq_abs]
    linarith [hX ((Z.S0.orderIsoOfFin rfl s).1), hs.half]
  · intro s
    simp only [Fin.append_right, slowRestrict, complexify, Complex.norm_real, Real.norm_eq_abs]
    linarith [hX ((Z.S0.orderIsoOfFin rfl s).1)]

/-- Increasing pieces of actual paths lie in the analytic-slope base. -/
theorem l3_ubase {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) (hε0 : ε ≤ Z.ε₀) (i j : Fin C.count)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β)
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2))
    (hord4 : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 4))
    (hdomL : Fin.append (C.param V) (planeCoordinates (γ α)) ∈ C.domain i)
    (hdomR : Fin.append (C.param V) (planeCoordinates (γ β)) ∈ C.domain j) :
    Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈ gUBase Z.G i j Z.T Z.L (l3aq C N) := by
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  set y := Fin.append (Z.par V) (endpointPair (γ α) (γ β)) with hy
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  obtain ⟨W, hWs, hWf, hfacts⟩ := l3_path_facts C N hm hc hε Z.T Z.hTF Z.hβ Z.ha0 hs V hV γ hαβ
    hγ hreg hinc hord
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  set θβ := (C.sign : ℝ) * logClockAlong P V γ β with hθβ
  have hXα := (hfacts θα (left_mem_Icc.mpr hinc.le)).1
  have hXβ := (hfacts θβ (right_mem_Icc.mpr hinc.le)).1
  have hidL := C.identity V hV i (γ α) (hreg α hαI) hdomL
  have hidR := C.identity V hV j (γ β) (hreg β hβI) hdomR
  have hvL : C.state i (Fin.append (C.param V) (planeCoordinates (γ α))) = W θα := by
    rw [hidL.2, hWs]; rfl
  have hvR : C.state j (Fin.append (C.param V) (planeCoordinates (γ β))) = W θβ := by
    rw [hidR.2, hWf]; rfl
  have hΘL : gΘL (G := Z.G) i y = θα := by
    rw [(l3_left_values C N.factor.ordinary (annulusChiD N) Z.T Z.ε₀ Z.hε₀ Z.hsmall i
      (signedAmpD C N) V (γ α) (γ β)).1, hidL.1]; rfl
  have hΥL : gΥL (G := Z.G) i y = Z.T.straightState ord χ (W θα) := by
    rw [(l3_left_values C N.factor.ordinary (annulusChiD N) Z.T Z.ε₀ Z.hε₀ Z.hsmall i
      (signedAmpD C N) V (γ α) (γ β)).2, hvL]
  have hLβ' : ∀ j, ((Z.L.I.β j : ℚ) : ℝ) = Z.T.β j := fun j => by rw [Z.hLβ]; exact Z.hβ j
  have hXα' : ∀ j, |logTrajProfiles (l3aq C N) Z.L.I.β χ θα (W θα) j| < ε := by
    rw [Z.hLβ]; exact hXα
  have hchart : y ∈ genChartSet (G := Z.G) i j := by
    constructor
    · rw [hy, gleftPt_letter_pt Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V
        (γ α) (γ β)]
      refine ⟨?_, ?_⟩
      · show cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
          (planeCoordinates (γ α))) ∈ C.domain i
        rw [cpt_param]; exact hdomL
      · show shiftpt Z.T i (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
          (planeCoordinates (γ α))) ∈
          ball (Fin.append Z.T.o0 0) (Z.T.δ / 2) ∩ slowSmall Z.ε₀
        rw [shiftpt_param, hvL]
        exact l3_shift_mem Z hs hε0 ord hord χ θα (W θα) hXα
    · rw [hy, grightPt_letter_pt Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V
        (γ α) (γ β)]
      refine ⟨?_, ?_⟩
      · show cpt (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
          (planeCoordinates (γ β))) ∈ C.domain j
        rw [cpt_param]; exact hdomR
      · show shiftpt Z.T j (Fin.append (l3param C N.factor.ordinary (annulusChiD N) V)
          (planeCoordinates (γ β))) ∈
          ball (Fin.append Z.T.o0 0) (Z.T.δ / 2) ∩ slowSmall Z.ε₀
        rw [shiftpt_param, hvR]
        exact l3_shift_mem Z hs hε0 ord hord χ θβ (W θβ) hXβ
  have hord' : gord y = ord := gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hchi : gchi y = χ := gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _
  have hXs := L3Setup.slow_half hs _ hXα'
  refine ⟨⟨hchart, ?_⟩, ?_⟩
  · show (complexifyLinear _ (gord y), complexifyLinear _ (gYsL Z.G i Z.L (l3aq C N) y)) ∈
      ball Z.T.o0 (Z.T.δ / 4) ×ˢ ball (0 : ComplexSpace Z.S0.card) (Z.T.r0 / 2)
    rw [gYsL_complex Z.G i Z.T Z.L (l3aq C N) Z.hτs hLβ' Z.ha0 y ord χ θα (W θα) hchi hΘL hΥL
      hord hXs, hord', complexifyLinear_apply]
    refine ⟨hord4, ?_⟩
    rw [mem_ball, dist_zero_right]
    exact L3Setup.straighten_slow_half hs ord hord _ hXα'
  · show Fin.append (complexifyLinear _ (gord y)) (gXsL Z.G i Z.T Z.L (l3aq C N) y) ∈
      ball (Fin.append Z.T.o0 (0 : ComplexSpace Z.S0.card)) Z.T.δ
    rw [gXsL_link Z.G i Z.T Z.L (l3aq C N) Z.hτs hLβ' Z.ha0 y ord χ θα (W θα) hord' hchi hΘL
      hΥL hord hXs (L3Setup.straighten_slow_small hs ord hord _ hXα'), hord',
      complexifyLinear_apply]
    exact L3Setup.curve_mem hs ord hord _ hXα'

#print axioms l3_ubase

end Hilbert16.TerminalAnnuli
