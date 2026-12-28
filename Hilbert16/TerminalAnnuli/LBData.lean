import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LBGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortAct
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Letter systems with explicit argument and output ties

Given the letter-specific data — the second-stage tie expressions, a kernel
row, an open set of further admitted system points cut out by finitely many
complete margins, and the facts at graph points over the admitted base — the
letter graph carries a finite terminal expression system.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {r k : ℕ} (nb na : ℕ)

section Read

/-- The coordinates read by the left chart. -/
def lbFI : Fin ((L0.paramCount + 2) + L0.aux i) → Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.addCases (Fin.addCases (fun p => Fin.castAdd _ (Fin.castAdd ((k + 1) + r) p))
    (fun q => Fin.natAdd (shortPDim L0 hu (k := k) (r := r)) (Fin.castAdd _ (Fin.castLE (by omega) q))))
    (lbCL L0 hu i j nb na)

/-- The coordinates read by the right chart. -/
def lbFJ : Fin ((L0.paramCount + 2) + L0.aux j) → Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.addCases (Fin.addCases (fun p => Fin.castAdd _ (Fin.castAdd ((k + 1) + r) p))
    (fun q => Fin.natAdd (shortPDim L0 hu (k := k) (r := r)) (Fin.castAdd _ (Fin.natAdd 2 q))))
    (lbCR L0 hu i j nb na)

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

theorem lbFI_read :
    (fun c => lbPt L0 hu i j nb na xp e bi bj lg v w (lbFI L0 hu i j nb na c)) =
      Fin.append (piL L0 hu (Fin.append xp e)) bi := by
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun p => ?_) (fun q => ?_) c1
    · simp only [lbFI, Fin.addCases_left]
      erw [Fin.append_left]
      simp only [piL, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_left]
      simp [lbPt, blk1]
    · simp only [lbFI, Fin.addCases_left, Fin.addCases_right]
      erw [Fin.append_left]
      simp only [piL, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_right]
      simp [lbPt, leftPlaneL, blk2]
  · simp only [lbFI, Fin.addCases_right]
    erw [Fin.append_right]
    simp

theorem lbFJ_read :
    (fun c => lbPt L0 hu i j nb na xp e bi bj lg v w (lbFJ L0 hu i j nb na c)) =
      Fin.append (piR L0 hu (Fin.append xp e)) bj := by
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun p => ?_) (fun q => ?_) c1
    · simp only [lbFJ, Fin.addCases_left]
      erw [Fin.append_left]
      simp only [piR, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_left]
      simp [lbPt, blk1]
    · simp only [lbFJ, Fin.addCases_left, Fin.addCases_right]
      erw [Fin.append_left]
      simp only [piR, pairL_apply, ContinuousLinearMap.comp_apply]
      erw [Fin.append_right]
      simp [lbPt, rightPlaneL, blk2]
  · simp only [lbFJ, Fin.addCases_right]
    erw [Fin.append_right]
    simp

end Read

/-- The letter-specific data of a letter system with explicit ties. -/
structure LBInput (L : TerminalPresentation (shortPDim L0 hu (k := k) (r := r) + 4) na) where
  cc : ℕ
  Qc : Fin cc → PrimitiveCall (lbDim L0 hu i j nb na (k := k) (r := r))
  Ext : Set (Space (lbDim L0 hu i j nb na (k := k) (r := r)))
  Ext_open : IsOpen Ext
  ψB : Fin nb → TerminalExpression Qc
  ψE : Fin (na + 1) → TerminalExpression Qc
  ψB_reg : ∀ z ∈ Ext, ∀ q, (ψB q).RegularAt z
  ψ_reg : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z
  ψB_inv : ∀ xp e bi bj lg v w v' w' q, (ψB q).eval (lbPt L0 hu i j nb na xp e bi bj lg v w) =
    (ψB q).eval (lbPt L0 hu i j nb na xp e bi bj lg v' w')
  ψ_inv : ∀ xp e bi bj lg v w w' q, (ψE q).eval (lbPt L0 hu i j nb na xp e bi bj lg v w) =
    (ψE q).eval (lbPt L0 hu i j nb na xp e bi bj lg v w')
  Ext_inv : ∀ xp e bi bj lg v w v' w', lbPt L0 hu i j nb na xp e bi bj lg v w ∈ Ext →
    lbPt L0 hu i j nb na xp e bi bj lg v' w' ∈ Ext
  Adm : Set (Space (lbDim L0 hu i j nb na (k := k) (r := r)))
  Adm_open : IsOpen Adm
  T0 : TerminalExpression Qc
  T0_reg : ∀ z ∈ Ext, z ∈ Adm → T0.RegularAt z
  T0_eval : ∀ xp e bi bj lg v w, lbPt L0 hu i j nb na xp e bi bj lg v w ∈ Ext →
    lbPt L0 hu i j nb na xp e bi bj lg v w ∈ Adm →
    T0.eval (lbPt L0 hu i j nb na xp e bi bj lg v w) =
      w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))
  kernel_adm : ∀ xp e bi bj lg v w, lbPt L0 hu i j nb na xp e bi bj lg v w ∈ Adm →
    (fun q => w (Fin.castAdd 1 q)) ∈ L.kernel.domain
  mCount : ℕ
  m : Fin mCount → TerminalExpression Qc
  m_reg : ∀ z ∈ Ext, ∀ q, (m q).RegularAt z
  m_pos : ∀ z ∈ Ext, ∀ q, 0 < (m q).eval z
  complete : ∀ (zs : ℕ → Space (lbDim L0 hu i j nb na (k := k) (r := r))) b,
    (∀ n, zs n ∈ Ext) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (m q).eval (zs n)) → b ∈ Ext
  aCount : ℕ
  am : Fin aCount → TerminalExpression Qc
  am_reg : ∀ z ∈ Adm, ∀ q, (am q).RegularAt z
  am_pos : ∀ z ∈ Adm, ∀ q, 0 < (am q).eval z
  am_complete : ∀ (zs : ℕ → Space (lbDim L0 hu i j nb na (k := k) (r := r))) b,
    (∀ n, zs n ∈ Adm) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (am q).eval (zs n)) → b ∈ Adm
  base_charts : ∀ x ∈ L.arguments.base,
    piL L0 hu x ∈ L0.posDomain i ∧ piR L0 hu x ∈ L0.posDomain j
  act_ext : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
      (lgv L0 hu i j (Fin.append xp e)) 0 0 ∈ Ext
  act_adm : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e)) (bJ L0 hu j (Fin.append xp e))
      (lgv L0 hu i j (Fin.append xp e))
      (fun q => (ψB q).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
        (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e)) 0 0))
      (fun q => (ψE q).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
        (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e))
        (fun q => (ψB q).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
          (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e)) 0 0)) 0)) ∈ Adm
  arg_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base → ∀ q,
    (ψE (Fin.castAdd 1 q)).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
      (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e))
      (fun q => (ψB q).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
        (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e)) 0 0)) 0) =
      L.arguments.branch (Fin.append xp e) q
  out_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    (ψE (Fin.natAdd na 0)).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
      (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e))
      (fun q => (ψB q).eval (lbPt L0 hu i j nb na xp e (bI L0 hu i (Fin.append xp e))
        (bJ L0 hu j (Fin.append xp e)) (lgv L0 hu i j (Fin.append xp e)) 0 0)) 0) =
      L.outputCoordinate (Fin.append xp e)

end Hilbert16.TerminalAnnuli
