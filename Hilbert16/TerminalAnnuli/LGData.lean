import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LiteralCharts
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

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {p : ℕ} (nb na : ℕ) (ι : Fin L0.paramCount → Fin p)

section Read

/-- The coordinates read by the left chart. -/
def lgFI : Fin ((L0.paramCount + 2) + L0.aux i) → Fin (lgDim L0 i j p nb na) :=
  Fin.addCases (Fin.addCases (fun s => lgP L0 i j p nb na (ι s))
    (fun q => lgE L0 i j p nb na (Fin.castLE (by omega) q)))
    (lgCL L0 i j p nb na)

/-- The coordinates read by the right chart. -/
def lgFJ : Fin ((L0.paramCount + 2) + L0.aux j) → Fin (lgDim L0 i j p nb na) :=
  Fin.addCases (Fin.addCases (fun s => lgP L0 i j p nb na (ι s))
    (fun q => lgE L0 i j p nb na (Fin.natAdd 2 q)))
    (lgCR L0 i j p nb na)

variable (xp : Space p) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

theorem lgChL_append : lgChL L0 ι (Fin.append xp e) =
    Fin.append (fun s => xp (ι s)) (leftPlaneL e) := by
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · simp [lgChL, lgParam]
  · simp [lgChL]

theorem lgChR_append : lgChR L0 ι (Fin.append xp e) =
    Fin.append (fun s => xp (ι s)) (rightPlaneL e) := by
  funext c
  refine Fin.addCases (fun s => ?_) (fun q => ?_) c
  · simp [lgChR, lgParam]
  · simp [lgChR]

theorem lgFI_read :
    (fun c => lgPt L0 i j p nb na xp e bi bj lg v w (lgFI L0 i j nb na ι c)) =
      Fin.append (lgChL L0 ι (Fin.append xp e)) bi := by
  rw [lgChL_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [lgFI, Fin.addCases_left, Fin.append_left, lgPt_p]
    · simp only [lgFI, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, lgPt_e]
      simp [leftPlaneL]
  · simp only [lgFI, Fin.addCases_right, Fin.append_right, lgPt_cL]

theorem lgFJ_read :
    (fun c => lgPt L0 i j p nb na xp e bi bj lg v w (lgFJ L0 i j nb na ι c)) =
      Fin.append (lgChR L0 ι (Fin.append xp e)) bj := by
  rw [lgChR_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [lgFJ, Fin.addCases_left, Fin.append_left, lgPt_p]
    · simp only [lgFJ, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, lgPt_e]
      simp [rightPlaneL]
  · simp only [lgFJ, Fin.addCases_right, Fin.append_right, lgPt_cR]

end Read

/-- The letter-specific data of a letter system with explicit ties over a
general letter base. -/
structure LGInput (L : TerminalPresentation (p + 4) na) where
  cc : ℕ
  Qc : Fin cc → PrimitiveCall (lgDim L0 i j p nb na)
  ExtB : Set (Space (lgDim L0 i j p nb na))
  ExtB_open : IsOpen ExtB
  Ext : Set (Space (lgDim L0 i j p nb na))
  Ext_open : IsOpen Ext
  Ext_sub : Ext ⊆ ExtB
  ψB : Fin nb → TerminalExpression Qc
  ψE : Fin (na + 1) → TerminalExpression Qc
  ψB_reg : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z
  ψ_reg : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z
  ψB_inv : ∀ xp e bi bj lg v w v' w' q, (ψB q).eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
    (ψB q).eval (lgPt L0 i j p nb na xp e bi bj lg v' w')
  ψ_inv : ∀ xp e bi bj lg v w w' q, (ψE q).eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
    (ψE q).eval (lgPt L0 i j p nb na xp e bi bj lg v w')
  ExtB_inv : ∀ xp e bi bj lg v w v' w', lgPt L0 i j p nb na xp e bi bj lg v w ∈ ExtB →
    lgPt L0 i j p nb na xp e bi bj lg v' w' ∈ ExtB
  Ext_inv : ∀ xp e bi bj lg v w w', lgPt L0 i j p nb na xp e bi bj lg v w ∈ Ext →
    lgPt L0 i j p nb na xp e bi bj lg v w' ∈ Ext
  Adm : Set (Space (lgDim L0 i j p nb na))
  Adm_open : IsOpen Adm
  T0 : TerminalExpression Qc
  T0_reg : ∀ z ∈ Ext, z ∈ Adm → T0.RegularAt z
  T0_eval : ∀ xp e bi bj lg v w, lgPt L0 i j p nb na xp e bi bj lg v w ∈ Ext →
    lgPt L0 i j p nb na xp e bi bj lg v w ∈ Adm →
    T0.eval (lgPt L0 i j p nb na xp e bi bj lg v w) =
      w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))
  kernel_adm : ∀ xp e bi bj lg v w, lgPt L0 i j p nb na xp e bi bj lg v w ∈ Adm →
    (fun q => w (Fin.castAdd 1 q)) ∈ L.kernel.domain
  mCount : ℕ
  m : Fin mCount → TerminalExpression Qc
  m_reg : ∀ z ∈ Ext, ∀ q, (m q).RegularAt z
  m_pos : ∀ z ∈ Ext, ∀ q, 0 < (m q).eval z
  complete : ∀ (zs : ℕ → Space (lgDim L0 i j p nb na)) b,
    (∀ n, zs n ∈ Ext) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (m q).eval (zs n)) → b ∈ Ext
  aCount : ℕ
  am : Fin aCount → TerminalExpression Qc
  am_reg : ∀ z ∈ Adm, ∀ q, (am q).RegularAt z
  am_pos : ∀ z ∈ Adm, ∀ q, 0 < (am q).eval z
  am_complete : ∀ (zs : ℕ → Space (lgDim L0 i j p nb na)) b,
    (∀ n, zs n ∈ Adm) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (am q).eval (zs n)) → b ∈ Adm
  base_charts : ∀ x ∈ L.arguments.base,
    lgChL L0 ι x ∈ L0.posDomain i ∧ lgChR L0 ι x ∈ L0.posDomain j
  act_ext : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
      (lgLgv L0 hu i j ι (Fin.append xp e))
      (fun q => (ψB q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
        (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0)) 0 ∈ Ext
  act_adm : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e)) (lgBJ L0 j ι (Fin.append xp e))
      (lgLgv L0 hu i j ι (Fin.append xp e))
      (fun q => (ψB q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
        (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0))
      (fun q => (ψE q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
        (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e))
        (fun q => (ψB q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
          (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0)) 0)) ∈ Adm
  arg_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base → ∀ q,
    (ψE (Fin.castAdd 1 q)).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
      (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e))
      (fun q => (ψB q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
        (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0)) 0) =
      L.arguments.branch (Fin.append xp e) q
  out_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    (ψE (Fin.natAdd na 0)).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
      (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e))
      (fun q => (ψB q).eval (lgPt L0 i j p nb na xp e (lgBI L0 i ι (Fin.append xp e))
        (lgBJ L0 j ι (Fin.append xp e)) (lgLgv L0 hu i j ι (Fin.append xp e)) 0 0)) 0) =
      L.outputCoordinate (Fin.append xp e)

end Hilbert16.TerminalAnnuli
