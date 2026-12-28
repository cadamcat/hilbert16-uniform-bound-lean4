import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.CompIn2
import Hilbert16.TerminalAnnuli.CompIn3
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.LBAvoid
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.RoomMargins
import Hilbert16.TerminalAnnuli.ShortAvoid
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Trimmed logarithmic letters: tie regularity, invariance and the kernel row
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

theorem cBall_lt (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (l : Fin nL ⊕ Fin nR) :
    (fun _ : Fin 1 => (D.β (D.σ l) : ℝ) * (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).eval z) ∈
      Metric.ball (expOp R' hR').center (expOp R' hR').radius := by
  have h0 := hz.2.2 (l, true)
  have h1 := hz.2.2 (l, false)
  simp only [cBall, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR', ← div_eq_mul_inv, div_lt_one hR'] at habs
  rw [expOp_mem]
  exact habs

theorem cLen_reg (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) :
    (cLen L0 hu i j D M lib Δ).RegularAt z := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem cψB_reg (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) (q : Fin 1) :
    (cψB L0 hu i j D M lib Δ q).RegularAt z := ⟨trivial, cLen_reg L0 hu i j D M lib Δ z⟩

theorem cψE_reg (hNf : 0 < Nf) (hNb : 0 < Nb)
    (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (q : Fin (cNa nL nR k + 1)) :
    (cψE L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).RegularAt z := by
  have hF := cIF_reg L0 hu i j D M lib Δ Bf Nf Rf hRf hNf z hz.1
  have hB := cIB_reg L0 hu i j D M lib Δ Bb Nb Rb hRb hNb z hz.2.1
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [cψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun s => ?_))))) q1
    · simp only [cArgs, Fin.addCases_left]
      exact cLen_reg L0 hu i j D M lib Δ z
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right]
      exact ⟨trivial, trivial⟩
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, hF⟩,
        cBall_lt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' z hz (.inl l)⟩⟩⟩
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right]
      exact ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, hF⟩,
        cBall_lt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' z hz (.inr l)⟩⟩⟩
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right]
      trivial
    · simp only [cArgs, Fin.addCases_right]
      induction s using Fin.lastCases with
      | last => simp only [Fin.lastCases_last]; trivial
      | cast t => simp only [Fin.lastCases_castSucc]; trivial
  · simp only [cψE, Fin.append_right]
    exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, hB⟩⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, hF⟩⟩⟩,
      ⟨trivial, trivial⟩⟩⟩

theorem cExt_iff (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) :
    z ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ↔
      ∀ ι, 0 < (cExtM L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  refine ⟨fun hz ι => cExtM_pos L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' z hz ι, fun h => ?_⟩
  exact ⟨⟨fun ι => h (.inl (.inl ι)), fun m _ => ⟨h (.inl (.inr (.inl m))), h (.inl (.inr (.inr m)))⟩⟩,
    ⟨fun ι => h (.inr (.inl (.inl ι))),
      fun m _ => ⟨h (.inr (.inl (.inr (.inl m)))), h (.inr (.inl (.inr (.inr m))))⟩⟩,
    fun ι => h (.inr (.inr ι))⟩

theorem cExt_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (xp : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space 1)
    (w w' : Space (cNa nL nR k + 1))
    (hz : lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') :
    lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v' w' ∈ cExt L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  rw [cExt_iff] at hz ⊢
  intro ι
  obtain ⟨hB, hS⟩ := cExtM_avoid L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hNf hNb ι
  rw [← eval_blocks_irrel L0 hu i j 1 (cNa nL nR k) _ hB hS xp e bi bj lg v v' w w']
  exact hz ι

theorem cIF_avoid (hNf : 0 < Nf) (s : Fin (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (h : (cXf L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s) :
    AvoidsCoord (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf) s := by
  have hNfr : (Nf : ℝ) ≠ 0 := by exact_mod_cast hNf.ne'
  exact iterExprX_avoid Bf (ArgsData.bundle_avoid (Qc := Q) D Rf hRf h) Rf hRf Nf hNfr Nf

theorem cIB_avoid (hNb : 0 < Nb) (s : Fin (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (h : (cXb L0 hu i j (nL := nL) (nR := nR) Δ).Avoids s) :
    AvoidsCoord (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb) s := by
  have hNbr : (Nb : ℝ) ≠ 0 := by exact_mod_cast hNb.ne'
  exact iterExprX_avoid Bb (ArgsData.bundle_avoid (Qc := Q) D.reverse Rb hRb h) Rb hRb Nb hNbr Nb

theorem cψB_inv (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v v' : Space 1)
    (w w' : Space (cNa nL nR k + 1)) (q : Fin 1) :
    (cψB L0 hu i j D M lib Δ q).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w) =
      (cψB L0 hu i j D M lib Δ q).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v' w') := by
  simp [cψB, cLen, TerminalExpression.eval]

theorem cψE_inv (hNf : 0 < Nf) (hNb : 0 < Nb) (xp : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 1)
    (w w' : Space (cNa nL nR k + 1)) (q : Fin (cNa nL nR k + 1)) :
    (cψE L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
        (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w) =
      (cψE L0 hu i j D M lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).eval
        (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w') := by
  obtain ⟨-, fS, -, bS⟩ := cX_avoid_blocks L0 hu i j (k := k) (r := r) Δ
  have eF : (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w) =
      (cIF L0 hu i j D M lib Δ Bf Nf Rf hRf).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w') :=
    eval_s2_irrel L0 hu i j 1 (cNa nL nR k) _
      (fun q => cIF_avoid L0 hu i j D M lib Δ Bf Nf Rf hRf hNf _ (fS q)) xp e bi bj lg v w w'
  have eB : (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w) =
      (cIB L0 hu i j D M lib Δ Bb Nb Rb hRb).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w') :=
    eval_s2_irrel L0 hu i j 1 (cNa nL nR k) _
      (fun q => cIB_avoid L0 hu i j D M lib Δ Bb Nb Rb hRb hNb _ (bS q)) xp e bi bj lg v w w'
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [cψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun l => ?_) (Fin.addCases (fun _ => ?_) (fun s => ?_))))) q1
    · simp [cArgs, cLen, TerminalExpression.eval]
    · simp [cArgs, TerminalExpression.eval]
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval, eF,
        Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum, lbPt_tie, lbPt_a0, lbPt_b, lbPt_chi]
    · simp only [cArgs, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval, eF,
        Pi.add_apply, add_mul, Finset.sum_add_distrib, supp1_sum, lbPt_tie, lbPt_a0, lbPt_b, lbPt_chi]
    · simp [cArgs, TerminalExpression.eval]
    · simp only [cArgs, Fin.addCases_right]
      induction s using Fin.lastCases with
      | last => simp [TerminalExpression.eval]
      | cast t => simp [TerminalExpression.eval]
  · simp only [cψE, Fin.append_right, cOut, cV1, cV2, TerminalExpression.eval, eF, eB]
    simp

/-- The argument coordinates. -/
def cArgIdx (q : Fin (1 + (1 + (D.spec.left.count + (D.spec.right.count + (1 + D.spec.ordinaryDimension)))))) :
    Fin (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)) :=
  lbS2 L0 hu i j 1 (cNa nL nR k) (Fin.castAdd 1 q)

/-- The kernel admission set. -/
def cAdm : Set (Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r))) :=
  {z | ∀ ι, 0 < (roomM (Qc := Q) (cArgIdx L0 hu i j D) M ι).eval z}

theorem cAdm_open : IsOpen (cAdm L0 hu i j D M lib) := by
  have e : cAdm L0 hu i j D M lib = ⋂ ι, {z | 0 < (roomM (Qc := Q) (cArgIdx L0 hu i j D) M ι).eval z} := by
    ext z; simp [cAdm]
  rw [e]
  exact isOpen_iInter_of_finite fun ι => isOpen_lt continuous_const (roomM_cont _ M ι)

theorem cAdm_args (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cAdm L0 hu i j D M lib) :
    (fun q => z (cArgIdx L0 hu i j D q)) ∈ M.domain :=
  (roomM_iff (Qc := Q) (cArgIdx L0 hu i j D) M z).mp hz

theorem cT0_reg (z : Space (cDim L0 hu i j (nL := nL) (nR := nR) (k := k) (r := r)))
    (hz : z ∈ cAdm L0 hu i j D M lib) : (cT0 L0 hu i j D M lib).RegularAt z :=
  ⟨trivial, ⟨trivial, cAdm_args L0 hu i j D M lib z hz⟩⟩

theorem cT0_eval (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space 1)
    (w : Space (cNa nL nR k + 1)) :
    (cT0 L0 hu i j D M lib).eval (lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w) =
      w (Fin.natAdd (cNa nL nR k) 0) - M.kernel.transfer (fun q => w (Fin.castAdd 1 q)) := by
  simp only [cT0, TerminalExpression.eval, lbPt_s2, independentJet]
  show _ + -1 * M.kernel.transfer (fun q => lbPt L0 hu i j 1 (cNa nL nR k) xp e bi bj lg v w
    (lbS2 L0 hu i j 1 (cNa nL nR k) (Fin.castAdd 1 q))) = _
  simp only [lbPt_s2]
  ring

end Hilbert16.TerminalAnnuli
