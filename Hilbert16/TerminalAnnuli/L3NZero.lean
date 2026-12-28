import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3FactorDef
import Hilbert16.TerminalAnnuli.L3FactorField
import Hilbert16.TerminalAnnuli.L3Flat
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3PathBounds
import Hilbert16.TerminalAnnuli.L3PathCalc
import Hilbert16.TerminalAnnuli.L3PathLinks
import Hilbert16.TerminalAnnuli.L3PathODE
import Hilbert16.TerminalAnnuli.L3PathPack
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.L3ZeroCommon
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Chained mixed letters of a cell vanish along actual paths

Along an actual path of a straightening cell with admitted ends, every
passage of a chained mixed letter is exact: the mixed trims and the middle
mixed passage for the cell field, the two one-rate passages for the flat
straightened field, which agrees with the cell field along the path.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Set Metric Hilbert16.Blueprint
open scoped Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- Chained mixed letters of a cell vanish along actual paths. -/
theorem l3_n_zero {C : LogChartAtlas P} {ε : ℝ} {N : AnnulusData P ε} (Z : L3CellData C N)
    (hm : N.statePower = 1) (hc : N.clockPower = 0) (hε : ε < N.factor.radius / 2)
    (hs : Z.T.PathSmall ε) {mL mR uL uR oL oR : ℕ}
    (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
    (hDa : D.a = l3aq C N) (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = Z.T.field)
    (hκ1 : D.κ = 1 ∨ D.κ = -1) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (LU : LogLayerData uL uR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MU : LayerRoom LU.spec) (hFU : LayerFit LU (l3aq C N)) (hLUF : LU.factor = Z.T.flatField)
    (hLUβ : LU.I.β = N.profiles.statePower) (hLUκ : LU.I.κ = D.κ)
    (M : MixedRoom D.spec)
    (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
    (MO : LayerRoom LO.spec) (hFO : LayerFit LO (l3aq C N)) (hLOF : LO.factor = Z.T.flatField)
    (hLOβ : LO.I.β = N.profiles.statePower) (hLOκ : LO.I.κ = D.κ)
    (ΔW κr : ℝ) (hΔW : 0 < ΔW)
    (i j : Fin C.count) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hsgn : 0 < (D.κ : ℝ) * signedAmpD C N (A.parameter V))
    (hord : complexify (N.factor.ordinary (A.parameter V)) ∈ ball Z.T.o0 (Z.T.δ / 2)) :
    ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) →
      Fin.append (Z.par V) (endpointPair (γ α) (γ β)) ∈
        gNBase Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW κr →
      gNMismatch Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW κr
        (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) = 0 := by
  intro γ α β hαβ hγ hreg hb
  set p := A.parameter V with hp
  set ord := N.factor.ordinary p with hordd
  set χ := annulusChiD N p with hχ
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  obtain ⟨hcl, hcr⟩ := l3_clock_links C N Z.T Z.ε₀ Z.hε₀ Z.hsmall i j (signedAmpD C N) V hV
    (γ α) (γ β) (hreg α hαI) (hreg β hβI) hb.1.1.1.1.1.1.1
  have hinc : (C.sign : ℝ) * logClockAlong P V γ α < (C.sign : ℝ) * logClockAlong P V γ β := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hb.1.2).1
    simp only [gNMArgs, argsFrom_length] at h
    rw [hcl, hcr] at h
    have hΔt : 0 < gTrim Z.G i Z.T Z.L (l3aq C N) ΔW κr
        (Fin.append (Z.par V) (endpointPair (γ α) (γ β))) := div_pos hΔW hb.1.1.1.1.2
    show (C.sign : ℝ) * Real.log (P.coordinate _).1 < (C.sign : ℝ) * Real.log (P.coordinate _).1
    linarith
  obtain ⟨W, hΘL, hΥL, hΘR, hΥR, hphat, hfacts⟩ := l3_path_links C N hm hc hε Z.T Z.hTF Z.hβ
    Z.ha0 hs Z.ε₀ Z.hε₀ Z.hsmall i j Z.L Z.hτs Z.hLβ V hV γ hαβ hγ hreg hinc hord hb.1.1.1.1.1
  set θα := (C.sign : ℝ) * logClockAlong P V γ α with hθα
  have hθαI : θα ∈ Icc θα ((C.sign : ℝ) * logClockAlong P V γ β) := left_mem_Icc.mpr hinc.le
  have hXα := (hfacts θα hθαI).1
  have hbpos : 0 < Z.T.bAt ord χ (W θα) := by
    have hcurve := Z.T.slowCurve_eq (l3aq C N) N.profiles.statePower Z.hβ Z.ha0 ord χ θα (W θα)
    have hw := L3Setup.curve_mem hs ord hord _ hXα
    rw [← hcurve] at hw
    linarith [Z.T.bAt_ge ord χ (W θα) hw]
  have hκp : 0 < (D.κ : ℝ) * (signedAmpD C N p / Z.T.bAt ord χ (W θα)) := by
    rw [← mul_div_assoc]; exact div_pos hsgn hbpos
  obtain ⟨hκ, hκ'⟩ := kappa_facts D.κ hκ1 _ hκp
  have hκU : (LU.I.κ : ℝ) * |signedAmpD C N p / Z.T.bAt ord χ (W θα)| =
      signedAmpD C N p / Z.T.bAt ord χ (W θα) := by rw [hLUκ]; exact hκ
  have hκO : (LO.I.κ : ℝ) * |signedAmpD C N p / Z.T.bAt ord χ (W θα)| =
      signedAmpD C N p / Z.T.bAt ord χ (W θα) := by rw [hLOκ]; exact hκ
  refine gN_zero_on_path Z.G i j Z.T Z.L (l3aq C N) D M1 M2 Δ LU MU M LO MO ΔW κr hΔ hΔW hFU hFO
    _ ord χ _ _ _ _ _
    (gord_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    (gchi_letter Z.G N.factor.ordinary (signedAmpD C N) (annulusChiD N) V _)
    hΘL hΥL hΘR hΥR hphat hκ hκ' hκU hκO (by rw [hDF]; exact Z.T.field_zero_one ord hord)
    (fun θ => Z.T.straightState ord χ (W θ)) rfl rfl ?_ ?_ ?_ hb
  · intro θ hθ
    rw [hDF, hDa, hDβ]
    exact (hfacts θ hθ).2.2.1
  · intro θ hθ
    rw [hLUF, hLUβ]
    show HasDerivAt _ (_ * Z.T.flatField.realValue _) θ
    rw [(hfacts θ hθ).2.2.2]
    exact (hfacts θ hθ).2.2.1
  · intro θ hθ
    rw [hLOF, hLOβ]
    show HasDerivAt _ (_ * Z.T.flatField.realValue _) θ
    rw [(hfacts θ hθ).2.2.2]
    exact (hfacts θ hθ).2.2.1

#print axioms l3_n_zero

end Hilbert16.TerminalAnnuli
