import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Logarithmic letters vanish along actual paths

For an actual solution path inside the annulus whose clock-ordered ends give
admitted arguments, the letter mismatch at those ends is zero: the mixed
transfer equals the normalized logarithmic displacement of the path.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {C : LogChartAtlas P} {nL nR r k : ℕ}

section Extraction

variable (C) (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
  (V : PolynomialVectorField) (e : Space 4)

@[simp] theorem latl_letter :
    latl (Fin.append (logLetterParam C ord A₀ χ V) e) = C.param V := by
  simp [latl, logLetterParam]

@[simp] theorem leta_letter :
    leta (Fin.append (logLetterParam C ord A₀ χ V) e) =
      Fin.snoc (α := fun _ => ℝ) (ord (A.parameter V)) (A₀ (A.parameter V)) := by
  simp [leta, logLetterParam]

@[simp] theorem lchi_letter :
    lchi (Fin.append (logLetterParam C ord A₀ χ V) e) = χ (A.parameter V) := by
  simp [lchi, logLetterParam]

@[simp] theorem lend_letter :
    lend (Fin.append (logLetterParam C ord A₀ χ V) e) = e := by
  simp [lend]

theorem leftPt_letter :
    leftPt (Fin.append (logLetterParam C ord A₀ χ V) e) =
      Fin.append (C.param V) (planeCoordinates (leftEndpoint e)) := by
  simp [leftPt, leftPlaneL_apply]

theorem rightPt_letter :
    rightPt (Fin.append (logLetterParam C ord A₀ χ V) e) =
      Fin.append (C.param V) (planeCoordinates (rightEndpoint e)) := by
  simp [rightPt, rightPlaneL_apply]

@[simp] theorem lA0_letter :
    lA0 (Fin.append (logLetterParam C ord A₀ χ V) e) = A₀ (A.parameter V) := by
  simp [lA0]

end Extraction

/-- The profile coefficients of an annulus as a vector. -/
def annulusChi {ε : ℝ} (N : AnnulusForm P ε) (p : Space a) : Space N.profiles.count :=
  fun j => N.profiles.coefficient j p

/-- The amplitude in the oriented logarithmic clock. -/
def signedAmp (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (p : Space a) : ℝ :=
  (C.sign : ℝ) * N.amplitude p

/-- Logarithmic letters vanish along actual paths. -/
theorem log_mismatch_zero_on_path (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ}
    (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| = signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) = |signedAmp C N (A.parameter V)|)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (γ α) (γ β)) ∈ logBase i j D M) :
    logMismatch C i j D M (Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N)
      (annulusChi N) V) (endpointPair (γ α) (γ β))) = 0 := by
  set p := A.parameter V with hp
  set y := Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
    (endpointPair (γ α) (γ β)) with hy
  set θ := fun t => (C.sign : ℝ) * logClockAlong P V γ t with hθ
  set v := logStateAlong P V γ with hv
  obtain ⟨⟨hli, hrj⟩, hdom⟩ := hbase
  have hlpt : leftPt y = Fin.append (C.param V) (planeCoordinates (γ α)) := by
    rw [hy, leftPt_letter, leftEndpoint_endpointPair]
  have hrpt : rightPt y = Fin.append (C.param V) (planeCoordinates (γ β)) := by
    rw [hy, rightPt_letter, rightEndpoint_endpointPair]
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hidL := C.identity V hV i (γ α) (hreg α hαI) (by rw [← hlpt]; exact hli)
  have hidR := C.identity V hV j (γ β) (hreg β hβI) (by rw [← hrpt]; exact hrj)
  have hΘL : lΘL i y = θ α := by rw [lΘL, hlpt, hidL.1]; rfl
  have hΥL : lΥL i y = v α := by rw [lΥL, hlpt, hidL.2]; rfl
  have hΘR : lΘR j y = θ β := by rw [lΘR, hrpt, hidR.1]; rfl
  have hΥR : lΥR j y = v β := by rw [lΥR, hrpt, hidR.2]; rfl
  have hA0 : lA0 y = signedAmp C N p := by rw [hy, lA0_letter]
  have hchi : lchi y = annulusChi N p := by rw [hy, lchi_letter]
  set L := lLen i j y with hL
  have hLpos : 0 < L := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hdom).1
    rwa [mixedLength_logArgs] at h
  have hLeq : L = θ β - θ α := by rw [hL, lLen, hΘR, hΘL]
  -- the logarithmic clock path
  obtain ⟨W, hmono, hleft, hder⟩ :=
    path_log_clock_signed P N hm hc V hV γ hαβ hγ hreg C.sign C.sign_cases
  have hθc : ContinuousOn θ (Icc α β) := fun s hs =>
    (((annulus_log_dynamics P N hm hc V hV γ s (hγ s hs) (hreg s hs)).1).const_mul
      (C.sign : ℝ)).continuousAt.continuousWithinAt
  have hθβ : θ α + L = θ β := by rw [hLeq]; ring
  have hv' : ∀ ϑ ∈ Icc (θ α) (θ α + L), HasDerivAt W
      (signedAmp C N p * D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p)
        (logTrajProfiles D.a D.β (annulusChi N p) ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    rw [hθβ] at hϑ
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hαβ.le hθc hϑ
    have h := hder s hs
    rw [hDa, hDβ, hDF]
    exact h
  have hnorm : D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p) (0 : Space _))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
    rw [hDF]; exact N.normalized p
  have htr := log_transfer_eq D M (N.factor.ordinary p) (signedAmp C N p) hκ (annulusChi N p)
    W (θ α) L hLpos hv' hnorm (logArgsOf C i j D y) hdom
    (by rw [mixedLength_logArgs])
    (by rw [mixedSlope_logArgs, hA0, hκ'])
    (by
      rw [mixedLeft_logArgs]
      funext l
      simp only [lE, logTrajProfiles, hΘL, hΥL, hchi]
      rw [show W (θ α) = v α from hleft α hαI])
    (by
      rw [mixedRight_logArgs]
      funext l
      simp only [lH, logTrajProfiles, hchi, hΘR, hΥL, hA0, ← hL, hθβ]
      rw [show W (θ α) = v α from hleft α hαI, show W (θ β) = v β from hleft β hβI,
        mul_assoc, ← Real.exp_add]
      congr 2
      ring)
    (by rw [mixedParam_logArgs, hy, leta_letter])
    (by rw [mixedInput_logArgs])
  show logOutput C i j y - M.solution (logArgsOf C i j D y) 1 = 0
  rw [htr, logOutput, hΥR, hΥL, hA0, hθβ, show W (θ α) = v α from hleft α hαI,
    show W (θ β) = v β from hleft β hβI]
  ring

#print axioms log_mismatch_zero_on_path

end Hilbert16.TerminalAnnuli
