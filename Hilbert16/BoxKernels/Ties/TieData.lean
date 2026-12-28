import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Letter-specific data of letter systems over a general letter base

The data of a letter system with explicit ties over a general letter base:
the auxiliary tie expressions (regular on an open set not reading the later
blocks), the argument and output tie expressions (regular on an open set not
reading the last block), a kernel row, an admission set, finitely many
complete margins, and the facts at graph points over the admitted base.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
variable (i j : Fin L0.count) (T : TieSpec L0 i j) {p : ℕ} (nb na : ℕ) (ι : Fin L0.paramCount → Fin p)

section Read

/-- The coordinates read by the left chart. -/
def tgFI : Fin ((L0.paramCount + 2) + L0.aux i) → Fin (tgDim L0 i j p nb na) :=
  Fin.addCases (Fin.addCases (fun s => tgP L0 i j p nb na (ι s))
    (fun q => tgE L0 i j p nb na (Fin.castLE (by omega) q)))
    (tgCL L0 i j p nb na)

/-- The coordinates read by the right chart. -/
def tgFJ : Fin ((L0.paramCount + 2) + L0.aux j) → Fin (tgDim L0 i j p nb na) :=
  Fin.addCases (Fin.addCases (fun s => tgP L0 i j p nb na (ι s))
    (fun q => tgE L0 i j p nb na (Fin.natAdd 2 q)))
    (tgCR L0 i j p nb na)

variable (xp : Space p) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

theorem tgChL_append : tgChL L0 ι (Fin.append xp e) =
    Fin.append (fun s => xp (ι s)) (leftPlaneL e) := by
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · simp [tgChL, tgParam]
  · simp [tgChL]

theorem tgChR_append : tgChR L0 ι (Fin.append xp e) =
    Fin.append (fun s => xp (ι s)) (rightPlaneL e) := by
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · simp [tgChR, tgParam]
  · simp [tgChR]

theorem tgFI_read :
    (fun c => tgPt L0 i j p nb na xp e bi bj lg v w (tgFI L0 i j nb na ι c)) =
      Fin.append (tgChL L0 ι (Fin.append xp e)) bi := by
  rw [tgChL_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [tgFI, Fin.addCases_left, Fin.append_left, tgPt_p]
    · simp only [tgFI, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, tgPt_e]
      simp [leftPlaneL]
  · simp only [tgFI, Fin.addCases_right, Fin.append_right, tgPt_cL]

theorem tgFJ_read :
    (fun c => tgPt L0 i j p nb na xp e bi bj lg v w (tgFJ L0 i j nb na ι c)) =
      Fin.append (tgChR L0 ι (Fin.append xp e)) bj := by
  rw [tgChR_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [tgFJ, Fin.addCases_left, Fin.append_left, tgPt_p]
    · simp only [tgFJ, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, tgPt_e]
      simp [rightPlaneL]
  · simp only [tgFJ, Fin.addCases_right, Fin.append_right, tgPt_cR]

end Read

/-- The letter-specific data of a letter system with explicit ties over a
general letter base. -/
structure TGInput (L : TerminalPresentation (p + 4) na) where
  cc : ℕ
  Qc : Fin cc → PrimitiveCall (tgDim L0 i j p nb na)
  ExtB : Set (Space (tgDim L0 i j p nb na))
  ExtB_open : IsOpen ExtB
  Ext : Set (Space (tgDim L0 i j p nb na))
  Ext_open : IsOpen Ext
  Ext_sub : Ext ⊆ ExtB
  ψB : Fin nb → TerminalExpression Qc
  ψE : Fin (na + 1) → TerminalExpression Qc
  ψB_reg : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z
  ψ_reg : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z
  ψB_inv : ∀ xp e bi bj lg v w v' w' q, (ψB q).eval (tgPt L0 i j p nb na xp e bi bj lg v w) =
    (ψB q).eval (tgPt L0 i j p nb na xp e bi bj lg v' w')
  ψ_inv : ∀ xp e bi bj lg v w w' q, (ψE q).eval (tgPt L0 i j p nb na xp e bi bj lg v w) =
    (ψE q).eval (tgPt L0 i j p nb na xp e bi bj lg v w')
  ExtB_inv : ∀ xp e bi bj lg v w v' w', tgPt L0 i j p nb na xp e bi bj lg v w ∈ ExtB →
    tgPt L0 i j p nb na xp e bi bj lg v' w' ∈ ExtB
  Ext_inv : ∀ xp e bi bj lg v w w', tgPt L0 i j p nb na xp e bi bj lg v w ∈ Ext →
    tgPt L0 i j p nb na xp e bi bj lg v w' ∈ Ext
  Adm : Set (Space (tgDim L0 i j p nb na))
  Adm_open : IsOpen Adm
  T0 : TerminalExpression Qc
  T0_reg : ∀ z ∈ Ext, z ∈ Adm → T0.RegularAt z
  T0_eval : ∀ xp e bi bj lg v w, tgPt L0 i j p nb na xp e bi bj lg v w ∈ Ext →
    tgPt L0 i j p nb na xp e bi bj lg v w ∈ Adm →
    T0.eval (tgPt L0 i j p nb na xp e bi bj lg v w) =
      w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))
  kernel_adm : ∀ xp e bi bj lg v w, tgPt L0 i j p nb na xp e bi bj lg v w ∈ Adm →
    (fun q => w (Fin.castAdd 1 q)) ∈ L.kernel.domain
  mCount : ℕ
  m : Fin mCount → TerminalExpression Qc
  m_reg : ∀ z ∈ Ext, ∀ q, (m q).RegularAt z
  m_pos : ∀ z ∈ Ext, ∀ q, 0 < (m q).eval z
  complete : ∀ (zs : ℕ → Space (tgDim L0 i j p nb na)) b,
    (∀ n, zs n ∈ Ext) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (m q).eval (zs n)) → b ∈ Ext
  aCount : ℕ
  am : Fin aCount → TerminalExpression Qc
  am_reg : ∀ z ∈ Adm, ∀ q, (am q).RegularAt z
  am_pos : ∀ z ∈ Adm, ∀ q, 0 < (am q).eval z
  am_complete : ∀ (zs : ℕ → Space (tgDim L0 i j p nb na)) b,
    (∀ n, zs n ∈ Adm) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (am q).eval (zs n)) → b ∈ Adm
  base_charts : ∀ x ∈ L.arguments.base,
    tgChL L0 ι x ∈ (L0.chart i).graph.base ∧ tgChR L0 ι x ∈ (L0.chart j).graph.base ∧
      ∀ t, tgTie L0 i j T t (Fin.append x (Fin.append (tgBI L0 i ι x) (tgBJ L0 j ι x))) ∈
        stageRange (T.kind t)
  act_ext : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e)) (tgBJ L0 j ι (Fin.append xp e))
      (tgLgv L0 i j T ι (Fin.append xp e))
      (fun q => (ψB q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
        (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e)) 0 0)) 0 ∈ Ext
  act_adm : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e)) (tgBJ L0 j ι (Fin.append xp e))
      (tgLgv L0 i j T ι (Fin.append xp e))
      (fun q => (ψB q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
        (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e)) 0 0))
      (fun q => (ψE q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
        (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e))
        (fun q => (ψB q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
          (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e)) 0 0)) 0)) ∈ Adm
  arg_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base → ∀ q,
    (ψE (Fin.castAdd 1 q)).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
      (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e))
      (fun q => (ψB q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
        (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e)) 0 0)) 0) =
      L.arguments.branch (Fin.append xp e) q
  out_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    (ψE (Fin.natAdd na 0)).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
      (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e))
      (fun q => (ψB q).eval (tgPt L0 i j p nb na xp e (tgBI L0 i ι (Fin.append xp e))
        (tgBJ L0 j ι (Fin.append xp e)) (tgLgv L0 i j T ι (Fin.append xp e)) 0 0)) 0) =
      L.outputCoordinate (Fin.append xp e)

end Hilbert16.BoxKernels
