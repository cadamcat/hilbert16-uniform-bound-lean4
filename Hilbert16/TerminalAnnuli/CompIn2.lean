import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Trimmed logarithmic letters: admitted sets

The further admitted system points of a trimmed letter: both trim towers and
the exponential balls of the trimmed amplitudes. The kernel admission set:
the library-room margins of the argument coordinates.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

section Idx

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {r k : ℕ} (nb na : ℕ)

theorem lbTie_ne_B (t : Fin 4) (q : Fin nb) :
    lbTie L0 hu i j nb na (k := k) (r := r) t ≠ lbB L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h; simp [lbTie, lbB] at this; omega

theorem lbTie_ne_S2 (t : Fin 4) (q : Fin (na + 1)) :
    lbTie L0 hu i j nb na (k := k) (r := r) t ≠ lbS2 L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h; simp [lbTie, lbS2] at this; omega

theorem lbB_ne_S2 (t : Fin nb) (q : Fin (na + 1)) :
    lbB L0 hu i j nb na (k := k) (r := r) t ≠ lbS2 L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h; simp [lbB, lbS2] at this; omega

theorem lbA0_ne_B (q : Fin nb) : lbA0 L0 hu i j nb na (k := k) (r := r) ≠ lbB L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbA0, lbB, shortPDim, logParamCount] at this; omega

theorem lbA0_ne_S2 (q : Fin (na + 1)) :
    lbA0 L0 hu i j nb na (k := k) (r := r) ≠ lbS2 L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbA0, lbS2, shortPDim, logParamCount] at this; omega

theorem lbChi_ne_B (c : Fin r) (q : Fin nb) :
    lbChi L0 hu i j nb na (k := k) (r := r) c ≠ lbB L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbChi, lbB, shortPDim, logParamCount] at this; omega

theorem lbChi_ne_S2 (c : Fin r) (q : Fin (na + 1)) :
    lbChi L0 hu i j nb na (k := k) (r := r) c ≠ lbS2 L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbChi, lbS2, shortPDim, logParamCount] at this; omega

theorem lbOrd_ne_B (t : Fin k) (q : Fin nb) :
    lbOrd L0 hu i j nb na (k := k) (r := r) t ≠ lbB L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbOrd, lbB, shortPDim, logParamCount] at this; omega

theorem lbOrd_ne_S2 (t : Fin k) (q : Fin (na + 1)) :
    lbOrd L0 hu i j nb na (k := k) (r := r) t ≠ lbS2 L0 hu i j nb na q := by
  intro h; have := congrArg Fin.val h
  simp [lbOrd, lbS2, shortPDim, logParamCount] at this; omega

end Idx

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => cCall L0 hu i j D M lib

theorem cXf_avoids (s : Fin (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (h1 : ∀ t, lbTie L0 hu i j 1 (cNa nL nR k) t ≠ s) (h2 : lbA0 L0 hu i j 1 (cNa nL nR k) ≠ s)
    (h3 : ∀ c, lbChi L0 hu i j 1 (cNa nL nR k) c ≠ s) (h4 : ∀ t, lbOrd L0 hu i j 1 (cNa nL nR k) t ≠ s) :
    (cXf L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s :=
  ⟨h1 0, h1 0, h1 1, h2, h3, h4⟩

theorem cXb_avoids (s : Fin (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (h1 : ∀ t, lbTie L0 hu i j 1 (cNa nL nR k) t ≠ s) (h2 : lbA0 L0 hu i j 1 (cNa nL nR k) ≠ s)
    (h3 : ∀ c, lbChi L0 hu i j 1 (cNa nL nR k) c ≠ s) (h4 : ∀ t, lbOrd L0 hu i j 1 (cNa nL nR k) t ≠ s) :
    (cXb L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s :=
  ⟨h1 2, h1 2, h1 3, h2, h3, h4⟩

/-- The exponential-ball margins of the trimmed amplitudes. -/
def cBall : (Fin nL ⊕ Fin nR) × Bool → TerminalExpression Q
  | (l, true) => negOne (.mul (.mul (.constant (D.β (D.σ l) : ℝ))
      (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf)) (.constant R'⁻¹))
  | (l, false) => posOne (.mul (.mul (.constant (D.β (D.σ l) : ℝ))
      (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf)) (.constant R'⁻¹))

/-- The further admitted set. -/
def cExt : Set (Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) :=
  {z | z ∈ gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf ∧
    z ∈ gV (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb Nb ∧
    ∀ ι, 0 < (cBall L0 hu i j D M lib Δ Bf Nf Rf hRf R' ι).eval z}

theorem cIF_reg (hNf : 0 < Nf) (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf) :
    (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).RegularAt z :=
  (gV_reg (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf hNf Nf le_rfl).2 z hz

theorem cIB_reg (hNb : 0 < Nb) (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ gV (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb Nb) :
    (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb).RegularAt z :=
  (gV_reg (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb hNb Nb le_rfl).2 z hz

theorem cIF_contAt (hNf : 0 < Nf) (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf) :
    ContinuousAt (fun z => (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).eval z) z :=
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (cIF_reg L0 hu i j D M lib Δ Bf Nf Rf hRf hNf z hz)).continuousAt

theorem cBall_contAt (hNf : 0 < Nf) (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf) (ι) :
    ContinuousAt (fun z => (cBall L0 hu i j D M lib Δ Bf Nf Rf hRf R' ι).eval z) z := by
  have h := cIF_contAt L0 hu i j D M lib Δ Bf Nf Rf hRf hNf z hz
  rcases ι with ⟨l, _ | _⟩
  · simp only [cBall, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [cBall, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

theorem cExt_open (hNf : 0 < Nf) (hNb : 0 < Nb) :
    IsOpen (cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') := by
  set Vf := gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf
  have hVf : IsOpen Vf := (gV_reg (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf hNf Nf le_rfl).1
  have hVb := (gV_reg (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb hNb Nb le_rfl).1
  have hball : ∀ ι, IsOpen (Vf ∩ (fun z => (cBall L0 hu i j D M lib Δ Bf Nf Rf hRf R' ι).eval z) ⁻¹'
      Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (cBall_contAt L0 hu i j D M lib Δ Bf Nf Rf hRf R' hNf z hz ι).continuousWithinAt) hVf isOpen_Ioi
  have e : cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' =
      Vf ∩ (gV (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb Nb ∩
        ⋂ ι, (Vf ∩ (fun z => (cBall L0 hu i j D M lib Δ Bf Nf Rf hRf R' ι).eval z) ⁻¹' Ioi 0)) := by
    ext z
    simp only [cExt, mem_setOf_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun ι => ⟨h1, h3 ι⟩⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun ι => (h3 ι).2⟩
  rw [e]
  exact hVf.inter (hVb.inter (isOpen_iInter_of_finite hball))

end Hilbert16.TerminalAnnuli
