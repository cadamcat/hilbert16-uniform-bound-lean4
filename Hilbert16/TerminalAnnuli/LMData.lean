import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LGData
import Hilbert16.TerminalAnnuli.LMGraph
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Letter-specific data of letter systems with three auxiliary stages

The data of a letter system with three successive stages of explicit
auxiliary ties over a general letter base: the tie expressions of each stage
(regular on an open set and not reading its own or later blocks), the
argument and output tie expressions, a kernel row, an admission set,
finitely many complete margins, and the facts at graph points over the
admitted base.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {p : ℕ} (nb nc nd na : ℕ) (ι : Fin L0.paramCount → Fin p)

section Read

/-- The coordinates read by the left chart. -/
def lmFI : Fin ((L0.paramCount + 2) + L0.aux i) → Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.addCases (Fin.addCases (fun s => lmP L0 i j p nb nc nd na (ι s))
    (fun q => lmE L0 i j p nb nc nd na (Fin.castLE (by omega) q)))
    (lmCL L0 i j p nb nc nd na)

/-- The coordinates read by the right chart. -/
def lmFJ : Fin ((L0.paramCount + 2) + L0.aux j) → Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.addCases (Fin.addCases (fun s => lmP L0 i j p nb nc nd na (ι s))
    (fun q => lmE L0 i j p nb nc nd na (Fin.natAdd 2 q)))
    (lmCR L0 i j p nb nc nd na)

variable (xp : Space p) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb) (vc : Space nc) (vd : Space nd) (w : Space (na + 1))

theorem lmFI_read :
    (fun c => lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmFI L0 i j nb nc nd na ι c)) =
      Fin.append (lgChL L0 ι (Fin.append xp e)) bi := by
  rw [lgChL_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [lmFI, Fin.addCases_left, Fin.append_left, lmPt_p]
    · simp only [lmFI, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, lmPt_e]
      simp [leftPlaneL]
  · simp only [lmFI, Fin.addCases_right, Fin.append_right, lmPt_cL]

theorem lmFJ_read :
    (fun c => lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmFJ L0 i j nb nc nd na ι c)) =
      Fin.append (lgChR L0 ι (Fin.append xp e)) bj := by
  rw [lgChR_append]
  funext c
  refine Fin.addCases (fun c1 => ?_) (fun c2 => ?_) c
  · refine Fin.addCases (fun s => ?_) (fun q => ?_) c1
    · simp only [lmFJ, Fin.addCases_left, Fin.append_left, lmPt_p]
    · simp only [lmFJ, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, lmPt_e]
      simp [rightPlaneL]
  · simp only [lmFJ, Fin.addCases_right, Fin.append_right, lmPt_cR]

end Read

/-- The letter-specific data of a letter system with three auxiliary
stages over a general letter base. -/
structure LMInput (L : TerminalPresentation (p + 4) na) where
  cc : ℕ
  Qc : Fin cc → PrimitiveCall (lmDim L0 i j p nb nc nd na)
  ExtB : Set (Space (lmDim L0 i j p nb nc nd na))
  ExtB_open : IsOpen ExtB
  ExtC : Set (Space (lmDim L0 i j p nb nc nd na))
  ExtC_open : IsOpen ExtC
  ExtD : Set (Space (lmDim L0 i j p nb nc nd na))
  ExtD_open : IsOpen ExtD
  Ext : Set (Space (lmDim L0 i j p nb nc nd na))
  Ext_open : IsOpen Ext
  subC : ExtC ⊆ ExtB
  subD : ExtD ⊆ ExtC
  subE : Ext ⊆ ExtD
  ψB : Fin nb → TerminalExpression Qc
  ψC : Fin nc → TerminalExpression Qc
  ψD : Fin nd → TerminalExpression Qc
  ψE : Fin (na + 1) → TerminalExpression Qc
  ψB_reg : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z
  ψC_reg : ∀ z ∈ ExtC, ∀ q, (ψC q).RegularAt z
  ψD_reg : ∀ z ∈ ExtD, ∀ q, (ψD q).RegularAt z
  ψ_reg : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z
  ψB_inv : ∀ xp e bi bj lg vb vc vd w vb' vc' vd' w' q,
    (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb' vc' vd' w')
  ψC_inv : ∀ xp e bi bj lg vb vc vd w vc' vd' w' q,
    (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc' vd' w')
  ψD_inv : ∀ xp e bi bj lg vb vc vd w vd' w' q,
    (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd' w')
  ψ_inv : ∀ xp e bi bj lg vb vc vd w w' q,
    (ψE q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      (ψE q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w')
  ExtB_inv : ∀ xp e bi bj lg vb vc vd w vb' vc' vd' w',
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ ExtB →
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb' vc' vd' w' ∈ ExtB
  ExtC_inv : ∀ xp e bi bj lg vb vc vd w vc' vd' w',
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ ExtC →
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc' vd' w' ∈ ExtC
  ExtD_inv : ∀ xp e bi bj lg vb vc vd w vd' w',
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ ExtD →
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd' w' ∈ ExtD
  Ext_inv : ∀ xp e bi bj lg vb vc vd w w',
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ Ext →
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w' ∈ Ext
  Adm : Set (Space (lmDim L0 i j p nb nc nd na))
  Adm_open : IsOpen Adm
  T0 : TerminalExpression Qc
  T0_reg : ∀ z ∈ Ext, z ∈ Adm → T0.RegularAt z
  T0_eval : ∀ xp e bi bj lg vb vc vd w,
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ Ext →
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ Adm →
    T0.eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w) =
      w (Fin.natAdd na 0) - L.kernel.transfer (fun q => w (Fin.castAdd 1 q))
  kernel_adm : ∀ xp e bi bj lg vb vc vd w,
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ Adm →
    (fun q => w (Fin.castAdd 1 q)) ∈ L.kernel.domain
  mCount : ℕ
  m : Fin mCount → TerminalExpression Qc
  m_reg : ∀ z ∈ Ext, ∀ q, (m q).RegularAt z
  m_pos : ∀ z ∈ Ext, ∀ q, 0 < (m q).eval z
  complete : ∀ (zs : ℕ → Space (lmDim L0 i j p nb nc nd na)) b,
    (∀ n, zs n ∈ Ext) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (m q).eval (zs n)) → b ∈ Ext
  aCount : ℕ
  am : Fin aCount → TerminalExpression Qc
  am_reg : ∀ z ∈ Adm, ∀ q, (am q).RegularAt z
  am_pos : ∀ z ∈ Adm, ∀ q, 0 < (am q).eval z
  am_complete : ∀ (zs : ℕ → Space (lmDim L0 i j p nb nc nd na)) b,
    (∀ n, zs n ∈ Adm) → Tendsto zs atTop (𝓝 b) →
    (∀ q, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ (am q).eval (zs n)) → b ∈ Adm
  base_charts : ∀ x ∈ L.arguments.base,
    lgChL L0 ι x ∈ L0.posDomain i ∧ lgChR L0 ι x ∈ L0.posDomain j
  /-- The auxiliary values over a base point, stage by stage. -/
  act_ext : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    let bi := lgBI L0 i ι (Fin.append xp e)
    let bj := lgBJ L0 j ι (Fin.append xp e)
    let lg := lgLgv L0 hu i j ι (Fin.append xp e)
    let vb := fun q => (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0)
    let vc := fun q => (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0)
    let vd := fun q => (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0)
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0 ∈ Ext
  act_adm : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    let bi := lgBI L0 i ι (Fin.append xp e)
    let bj := lgBJ L0 j ι (Fin.append xp e)
    let lg := lgLgv L0 hu i j ι (Fin.append xp e)
    let vb := fun q => (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0)
    let vc := fun q => (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0)
    let vd := fun q => (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0)
    let w := fun q => (ψE q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0)
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w ∈ Adm
  arg_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base → ∀ q,
    let bi := lgBI L0 i ι (Fin.append xp e)
    let bj := lgBJ L0 j ι (Fin.append xp e)
    let lg := lgLgv L0 hu i j ι (Fin.append xp e)
    let vb := fun q => (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0)
    let vc := fun q => (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0)
    let vd := fun q => (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0)
    (ψE (Fin.castAdd 1 q)).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0) =
      L.arguments.branch (Fin.append xp e) q
  out_id : ∀ xp e, Fin.append xp e ∈ L.arguments.base →
    let bi := lgBI L0 i ι (Fin.append xp e)
    let bj := lgBJ L0 j ι (Fin.append xp e)
    let lg := lgLgv L0 hu i j ι (Fin.append xp e)
    let vb := fun q => (ψB q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0)
    let vc := fun q => (ψC q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0)
    let vd := fun q => (ψD q).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0)
    (ψE (Fin.natAdd na 0)).eval (lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0) =
      L.outputCoordinate (Fin.append xp e)

end Hilbert16.TerminalAnnuli
