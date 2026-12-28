import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogTransfer
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.SubarcClock
/-!
# Trimmed logarithmic letters

The presentation pairs the library kernel on the trimmed interval with the
output displacement between the two bounded passages. Along an actual path
with admitted arguments all three passages are exact, so the mismatch
vanishes.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) (i j : Fin C.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
  (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (M : MixedRoom D.spec)

/-- The mismatch of a trimmed letter. -/
def compMismatch (y : Space (logParamCount C (k := k) (r := r) + 4)) : ℝ :=
  compOutput C i j D M1 M2 Δ y - M.kernel.transfer (compArgs C i j D M1 Δ y)

/-- The presentation of a trimmed letter. -/
def compPresentation :
    TerminalPresentation (logParamCount C (k := k) (r := r) + 4)
      (1 + (1 + (nL + (nR + (1 + (k + 1)))))) where
  kernel := M.kernel
  arguments := explicitGraph (compBase C i j D M1 M2 Δ M) (compBase_open C i j D M1 M2 Δ M)
    (compArgs C i j D M1 Δ) (fun y hy => compArgs_analytic hy.1)
  argument_admissible := fun y hy => hy.2.1
  outputCoordinate := compOutput C i j D M1 M2 Δ
  output_analytic := fun y hy => compOutput_analytic hy.1
  physicalMismatch := compMismatch C i j D M1 M2 Δ M
  mismatch_analytic := fun y hy =>
    (compOutput_analytic hy.1).sub ((M.transfer_analytic _ hy.2.1).comp (compArgs_analytic hy.1))
  tied_identity := fun _ _ => rfl

/-- A trimmed letter, given its library and finite expression system. -/
def compLetter (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M))
    (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := logParamCount C (k := k) (r := r)
  argumentCount := 1 + (1 + (nL + (nR + (1 + (k + 1)))))
  parameter := logLetterParam C ord A₀ χ
  presentation := compPresentation C i j D M1 M2 Δ M
  certificate := .primitive (.mixed D.spec (M.certificate rfl)) lib M.stateRoom
  expressionSystem := sys

theorem lord_letter (ord : Space a → Space k) (A₀ : Space a → ℝ) (χ : Space a → Space r)
    (V : PolynomialVectorField) (e : Space 4) :
    lord (Fin.append (logLetterParam C ord A₀ χ V) e) = ord (A.parameter V) := by
  funext l; simp [lord]

/-- Trimmed letters vanish along actual paths. -/
theorem comp_mismatch_zero_on_path {ε : ℝ} (N : AnnulusForm P ε) (hm : N.statePower = 1)
    (hc : N.clockPower = 0)
    (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (hΔ : 0 < Δ) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| = signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) = |signedAmp C N (A.parameter V)|)
    (γ : ℝ → Plane) {α β : ℝ} (hαβ : α < β)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (γ α) (γ β)) ∈ compBase C i j D M1 M2 Δ M) :
    compMismatch C i j D M1 M2 Δ M (Fin.append (logLetterParam C N.factor.ordinary
      (signedAmp C N) (annulusChi N) V) (endpointPair (γ α) (γ β))) = 0 := by
  set p := A.parameter V with hp
  set y := Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
    (endpointPair (γ α) (γ β)) with hy
  set θ := fun t => (C.sign : ℝ) * logClockAlong P V γ t with hθ
  set v := logStateAlong P V γ with hv
  obtain ⟨⟨⟨hli, hrj⟩, hf, hb⟩, hdom, hchk⟩ := hbase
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
  have hord : lord y = N.factor.ordinary p := by rw [hy, lord_letter]
  -- the trimmed interval is nonempty
  have hmid : θ α + Δ < θ β - Δ := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hdom).1
    simp only [compArgs, argsFrom_length] at h
    rw [hΘL, hΘR] at h
    linarith
  obtain ⟨W, hmono, hleft, hder⟩ :=
    path_log_clock_signed P N hm hc V hV γ hαβ hγ hreg C.sign C.sign_cases
  have hθc : ContinuousOn θ (Icc α β) := fun s hs =>
    (((annulus_log_dynamics P N hm hc V hV γ s (hγ s hs) (hreg s hs)).1).const_mul
      (C.sign : ℝ)).continuousAt.continuousWithinAt
  have hWv : ∀ s ∈ Icc α β, W (θ s) = v s := hleft
  have hv' : ∀ ϑ ∈ Icc (θ α) (θ β), HasDerivAt W
      (signedAmp C N p * D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p)
        (logTrajProfiles D.a D.β (annulusChi N p) ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hαβ.le hθc hϑ
    have h := hder s hs
    rw [hDa, hDβ, hDF]
    exact h
  have hnorm : D.factor.realValue (Fin.append (Fin.append (N.factor.ordinary p) (0 : Space _))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
    rw [hDF]; exact N.normalized p
  have hsub : ∀ {a b : ℝ}, θ α ≤ a → b ≤ θ β → ∀ ϑ ∈ Icc a b, ϑ ∈ Icc (θ α) (θ β) :=
    fun ha hb ϑ hϑ => ⟨ha.trans hϑ.1, hϑ.2.trans hb⟩
  -- the forward trim
  have hcv1 : cv1 C i D M1 Δ y = W (θ α + Δ) := by
    have hx : argsFrom D (N.factor.ordinary p) (signedAmp C N p) (annulusChi N p) (θ α)
        (W (θ α)) (θ α + Δ) ∈ M1.domain := by
      have := hf
      simp only [mem_preimage, fwdArgsAt, hord, hA0, hchi, hΘL, hΥL] at this
      rwa [show W (θ α) = v α from hWv α hαI]
    have h := fwdPass_exact D M1 Δ hΔ (N.factor.ordinary p) (signedAmp C N p) hκ hκ'
      (annulusChi N p) hnorm W (θ α)
      (fun ϑ hϑ => hv' ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hx
    simp only [cv1, hord, hA0, hchi, hΘL, hΥL]
    rw [← show W (θ α) = v α from hWv α hαI]
    exact h
  -- the backward trim
  have hcv2 : cv2 C j D M2 Δ y = W (θ β - Δ) := by
    have hx : argsFrom D.reverse (N.factor.ordinary p) (-signedAmp C N p) (annulusChi N p)
        (-θ β) (W (θ β)) (-θ β + Δ) ∈ M2.domain := by
      have := hb
      simp only [mem_preimage, bwdArgsAt, hord, hA0, hchi, hΘR, hΥR] at this
      rwa [show W (θ β) = v β from hWv β hβI]
    have h := bwdPass_exact D M2 Δ hΔ (N.factor.ordinary p) (signedAmp C N p) hκ hκ'
      (annulusChi N p) hnorm W (θ β)
      (fun ϑ hϑ => hv' ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hx
    simp only [cv2, hord, hA0, hchi, hΘR, hΥR]
    rw [← show W (θ β) = v β from hWv β hβI]
    exact h
  -- the library kernel on the trimmed interval
  have hmain : M.solution (compArgs C i j D M1 Δ y) 1 =
      W (θ β - Δ) - W (θ α + Δ) - signedAmp C N p * ((θ β - Δ) - (θ α + Δ)) := by
    have hx : argsFrom D (N.factor.ordinary p) (signedAmp C N p) (annulusChi N p) (θ α + Δ)
        (W (θ α + Δ)) (θ β - Δ) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, compArgs, hord, hA0, hchi, hΘL, hΘR, hcv1] at this
      exact this
    have h := argsFrom_transfer D M (N.factor.ordinary p) (signedAmp C N p) hκ hκ'
      (annulusChi N p) W (θ α + Δ) (θ β - Δ) hmid
      (fun ϑ hϑ => hv' ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hnorm hx
    simp only [compArgs, hord, hA0, hchi, hΘL, hΘR, hcv1]
    exact h
  show compOutput C i j D M1 M2 Δ y - M.solution (compArgs C i j D M1 Δ y) 1 = 0
  rw [hmain, compOutput, hcv1, hcv2, hA0, hΘL, hΘR]
  ring

#print axioms compPresentation
#print axioms comp_mismatch_zero_on_path

end Hilbert16.TerminalAnnuli
