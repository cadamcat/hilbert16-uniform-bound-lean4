import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn2
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# Trimmed logarithmic letters: margins and invariance of the admitted sets
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {nL nR r k : ℕ} (D : LogSpecData nL nR r k)
variable (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => cCall L0 hu i j D M lib

/-- The margin index of the further admitted set. -/
abbrev cExtIdx (nL nR k Nf Nb : ℕ) : Type :=
  (UIdx nL nR (k + 1) Nf ⊕ Fin Nf ⊕ Fin Nf) ⊕ (UIdx nR nL (k + 1) Nb ⊕ Fin Nb ⊕ Fin Nb) ⊕
    ((Fin nL ⊕ Fin nR) × Bool)

/-- The margins of the further admitted set. -/
def cExtM : cExtIdx nL nR k Nf Nb → TerminalExpression Q
  | .inl (.inl ι) => uM (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf ι
  | .inl (.inr (.inl m)) => inNeg (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf m
  | .inl (.inr (.inr m)) => inPos (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf m
  | .inr (.inl (.inl ι)) => uM (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb ι
  | .inr (.inl (.inr (.inl m))) => inNeg (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb m
  | .inr (.inl (.inr (.inr m))) => inPos (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb m
  | .inr (.inr ι) => cBall L0 hu i j D M lib Δ Bf Nf Rf hRf R' ι

theorem cExtM_pos (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    0 < (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  obtain ⟨hf, hb, hball⟩ := hz
  rcases ι with (ι | m | m) | (ι | m | m) | ι
  · exact hf.1 ι
  · exact (hf.2 m m.isLt).1
  · exact (hf.2 m m.isLt).2
  · exact hb.1 ι
  · exact (hb.2 m m.isLt).1
  · exact (hb.2 m m.isLt).2
  · exact hball ι

theorem cExtM_reg (hNf : 0 < Nf) (hNb : 0 < Nb)
    (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).RegularAt z := by
  obtain ⟨hf, hb, -⟩ := hz
  rcases ι with (ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩
  · exact uM_regular _ Bf Nf z hf.1 ι
  · exact (inputs_regular _ Bf Nf hNf z hf m).1
  · exact (inputs_regular _ Bf Nf hNf z hf m).2
  · exact uM_regular _ Bb Nb z hb.1 ι
  · exact (inputs_regular _ Bb Nb hNb z hb m).1
  · exact (inputs_regular _ Bb Nb hNb z hb m).2
  · exact posOne_reg ⟨⟨trivial, cIF_reg L0 hu i j D M lib Δ Bf Nf Rf hRf hNf z hf⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, cIF_reg L0 hu i j D M lib Δ Bf Nf Rf hRf hNf z hf⟩, trivial⟩

theorem cExt_complete (hNf : 0 < Nf) (hNb : 0 < Nb)
    (zs : ℕ → Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) (b)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval (zs n)) :
    b ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have hf : b ∈ gV (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf Nf :=
    gV_complete _ Bf Nf hNf zs b hlim (fun ι => hm (.inl (.inl ι)))
      (fun m => hm (.inl (.inr (.inl m)))) (fun m => hm (.inl (.inr (.inr m))))
  have hb : b ∈ gV (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb Nb :=
    gV_complete _ Bb Nb hNb zs b hlim (fun ι => hm (.inr (.inl (.inl ι))))
      (fun m => hm (.inr (.inl (.inr (.inl m))))) (fun m => hm (.inr (.inl (.inr (.inr m)))))
  exact ⟨hf, hb, fun ι => pos_of_limit
    (cBall_contAt L0 hu i j D M lib Δ Bf Nf Rf hRf R' hNf b hf ι) hlim (hm (.inr (.inr ι)))⟩

/-- The fixed coordinates of the trim towers avoid the explicit tie blocks. -/
theorem cX_avoid_blocks :
    (∀ q, (cXf L0 hu i j (nL := nL) (nR := nR) Δ).Avoids (lbB L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) ∧
    (∀ q, (cXf L0 hu i j (nL := nL) (nR := nR) Δ).Avoids (lbS2 L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) ∧
    (∀ q, (cXb L0 hu i j (nL := nL) (nR := nR) Δ).Avoids (lbB L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) ∧
    (∀ q, (cXb L0 hu i j (nL := nL) (nR := nR) Δ).Avoids (lbS2 L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact cXf_avoids L0 hu i j Δ _ (fun t => lbTie_ne_B L0 hu i j _ _ t q) (lbA0_ne_B L0 hu i j _ _ q)
      (fun c => lbChi_ne_B L0 hu i j _ _ c q) (fun t => lbOrd_ne_B L0 hu i j _ _ t q)
  · exact cXf_avoids L0 hu i j Δ _ (fun t => lbTie_ne_S2 L0 hu i j _ _ t q) (lbA0_ne_S2 L0 hu i j _ _ q)
      (fun c => lbChi_ne_S2 L0 hu i j _ _ c q) (fun t => lbOrd_ne_S2 L0 hu i j _ _ t q)
  · exact cXb_avoids L0 hu i j Δ _ (fun t => lbTie_ne_B L0 hu i j _ _ t q) (lbA0_ne_B L0 hu i j _ _ q)
      (fun c => lbChi_ne_B L0 hu i j _ _ c q) (fun t => lbOrd_ne_B L0 hu i j _ _ t q)
  · exact cXb_avoids L0 hu i j Δ _ (fun t => lbTie_ne_S2 L0 hu i j _ _ t q) (lbA0_ne_S2 L0 hu i j _ _ q)
      (fun c => lbChi_ne_S2 L0 hu i j _ _ c q) (fun t => lbOrd_ne_S2 L0 hu i j _ _ t q)

theorem cExtM_avoid (hNf : 0 < Nf) (hNb : 0 < Nb) (ι) :
    (∀ q, AvoidsCoord (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι)
      (lbB L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) ∧
    (∀ q, AvoidsCoord (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι)
      (lbS2 L0 hu i j 1 (cNa nL nR k) (k := k) (r := r) q)) := by
  obtain ⟨fB, fS, bB, bS⟩ := cX_avoid_blocks L0 hu i j (k := k) (r := r) Δ
  have hNfr : (Nf : ℝ) ≠ 0 := by exact_mod_cast hNf.ne'
  have gen : ∀ s, (cXf L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s →
      (cXb L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s →
      AvoidsCoord (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι) s := by
    intro s hf hb
    have gF := ArgsData.bundle_avoid (Qc := Q) D Rf hRf hf
    have gB := ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb hb
    have dF : ∀ l, AvoidsCoord ((cXf L0 hu i j (nL := nL) (nR := nR) Δ).driftE (Qc := Q) D l) s :=
      fun l => ArgsData.driftE_avoid D hf l
    have dB : ∀ l, AvoidsCoord ((cXb L0 hu i j (nL := nL) (nR := nR) Δ).driftE (Qc := Q) D.reverse l) s :=
      fun l => ArgsData.driftE_avoid D.reverse hb l
    have iF := iterExprX_avoid Bf gF Rf hRf Nf hNfr Nf
    rcases ι with (ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩
    · exact uM_avoid (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf hNf gF dF ι
    · exact (inputs_avoid (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf hNf gF m).1
    · exact (inputs_avoid (cTf L0 hu i j D M lib Δ Rf hRf) Bf Nf hNf gF m).2
    · exact uM_avoid (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb hNb gB dB ι
    · exact (inputs_avoid (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb hNb gB m).1
    · exact (inputs_avoid (cTb L0 hu i j D M lib Δ Rb hRb) Bb Nb hNb gB m).2
    · exact avoidsCoord_add (avoidsCoord_constant _ _)
        (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) iF) (avoidsCoord_constant _ _))
    · exact avoidsCoord_add (avoidsCoord_constant _ _) (avoidsCoord_mul (avoidsCoord_constant _ _)
        (avoidsCoord_mul (avoidsCoord_mul (avoidsCoord_constant _ _) iF) (avoidsCoord_constant _ _)))
  exact ⟨fun q => gen _ (fB q) (bB q), fun q => gen _ (fS q) (bS q)⟩

end Hilbert16.TerminalAnnuli
