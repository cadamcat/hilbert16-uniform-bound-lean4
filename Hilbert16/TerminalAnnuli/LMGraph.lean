import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LGBase
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortGraph
/-!
# Letter graphs with three auxiliary tie stages over a general letter base

Over a letter base of dimension `p + 4`: the pulled-back product of two
endpoint charts, the four logarithmic ties, three successive stages of
explicit auxiliary ties (`nb`, `nc`, `nd` ties) and a last stage of explicit
ties for the `na` kernel arguments and the output. Each explicit tie is a
terminal expression evaluated at the system point whose later coordinates
are zero, regular on its own open set; a later stage may read the earlier
ones, so primitive calls whose arguments are tied in one stage can be read
by the next.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) (p : ℕ) (nb nc nd na : ℕ)

/-- The system dimension. -/
abbrev lmDim : ℕ :=
  p + (4 + ((((((L0.aux i + L0.aux j) + 4) + nb) + nc) + nd) + (na + 1)))

section Points

/-- A system point from its blocks. -/
def lmPt (xp : Space p) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (vb : Space nb) (vc : Space nc) (vd : Space nd)
    (w : Space (na + 1)) : Space (lmDim L0 i j p nb nc nd na) :=
  Fin.append xp (Fin.append e (Fin.append (Fin.append (Fin.append (Fin.append
    (Fin.append (Fin.append bi bj) lg) vb) vc) vd) w))

def lmP (s : Fin p) : Fin (lmDim L0 i j p nb nc nd na) := Fin.castAdd _ s

def lmE (q : Fin 4) : Fin (lmDim L0 i j p nb nc nd na) := Fin.natAdd p (Fin.castAdd _ q)

def lmTieI (t : Fin 4) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nd (Fin.castAdd nc
    (Fin.castAdd nb (Fin.natAdd (L0.aux i + L0.aux j) t))))))

def lmCL (c : Fin (L0.aux i)) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nd (Fin.castAdd nc
    (Fin.castAdd nb (Fin.castAdd 4 (Fin.castAdd (L0.aux j) c)))))))

def lmCR (c : Fin (L0.aux j)) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nd (Fin.castAdd nc
    (Fin.castAdd nb (Fin.castAdd 4 (Fin.natAdd (L0.aux i) c)))))))

def lmB (q : Fin nb) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nd (Fin.castAdd nc
    (Fin.natAdd ((L0.aux i + L0.aux j) + 4) q)))))

def lmC (q : Fin nc) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nd
    (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) q))))

def lmD (q : Fin nd) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1)
    (Fin.natAdd ((((L0.aux i + L0.aux j) + 4) + nb) + nc) q)))

def lmS2 (q : Fin (na + 1)) : Fin (lmDim L0 i j p nb nc nd na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.natAdd (((((L0.aux i + L0.aux j) + 4) + nb) + nc) + nd) q))

variable (xp : Space p) (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j))
  (lg : Space 4) (vb : Space nb) (vc : Space nc) (vd : Space nd) (w : Space (na + 1))

@[simp] theorem lmPt_p (s : Fin p) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmP L0 i j p nb nc nd na s) = xp s := by
  simp [lmPt, lmP]

@[simp] theorem lmPt_e (q : Fin 4) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmE L0 i j p nb nc nd na q) = e q := by
  simp [lmPt, lmE]

@[simp] theorem lmPt_tie (t : Fin 4) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmTieI L0 i j p nb nc nd na t) = lg t := by
  simp [lmPt, lmTieI]

@[simp] theorem lmPt_cL (c : Fin (L0.aux i)) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmCL L0 i j p nb nc nd na c) = bi c := by
  simp [lmPt, lmCL]

@[simp] theorem lmPt_cR (c : Fin (L0.aux j)) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmCR L0 i j p nb nc nd na c) = bj c := by
  simp [lmPt, lmCR]

@[simp] theorem lmPt_b (q : Fin nb) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmB L0 i j p nb nc nd na q) = vb q := by
  simp [lmPt, lmB]

@[simp] theorem lmPt_c (q : Fin nc) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmC L0 i j p nb nc nd na q) = vc q := by
  simp [lmPt, lmC]

@[simp] theorem lmPt_d (q : Fin nd) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmD L0 i j p nb nc nd na q) = vd q := by
  simp [lmPt, lmD]

@[simp] theorem lmPt_s2 (q : Fin (na + 1)) :
    lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd w (lmS2 L0 i j p nb nc nd na q) = w q := by
  simp [lmPt, lmS2]

end Points

section Graph

variable {p}
variable (ι : Fin L0.paramCount → Fin p)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lmDim L0 i j p nb nc nd na)}

local notation "AX" => (L0.aux i + L0.aux j) + 4

/-- System points of the stage graphs, with zero later blocks. -/
def lmSysB : Space ((p + 4) + AX) →L[ℝ] Space (lmDim L0 i j p nb nc nd na) :=
  (assocL p 4 (((((AX + nb) + nc) + nd) + (na + 1)))).comp
    (pairL (blk1 _ _) (pairL (pairL (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nb))
      (0 : Space _ →L[ℝ] Space nc)) (0 : Space _ →L[ℝ] Space nd))
      (0 : Space _ →L[ℝ] Space (na + 1))))

def lmSysC : Space ((p + 4) + (AX + nb)) →L[ℝ] Space (lmDim L0 i j p nb nc nd na) :=
  (assocL p 4 (((((AX + nb) + nc) + nd) + (na + 1)))).comp
    (pairL (blk1 _ _) (pairL (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nc))
      (0 : Space _ →L[ℝ] Space nd)) (0 : Space _ →L[ℝ] Space (na + 1))))

def lmSysD : Space ((p + 4) + ((AX + nb) + nc)) →L[ℝ] Space (lmDim L0 i j p nb nc nd na) :=
  (assocL p 4 (((((AX + nb) + nc) + nd) + (na + 1)))).comp
    (pairL (blk1 _ _) (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nd))
      (0 : Space _ →L[ℝ] Space (na + 1))))

def lmSysE : Space ((p + 4) + (((AX + nb) + nc) + nd)) →L[ℝ] Space (lmDim L0 i j p nb nc nd na) :=
  (assocL p 4 (((((AX + nb) + nc) + nd) + (na + 1)))).comp
    (pairL (blk1 _ _) (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space (na + 1))))

variable (xp : Space p) (e : Space 4) (bi : Space (L0.aux i)) (bj : Space (L0.aux j))
  (lg : Space 4) (vb : Space nb) (vc : Space nc) (vd : Space nd)

@[simp] theorem lmSysB_append :
    lmSysB L0 i j nb nc nd na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) =
      lmPt L0 i j p nb nc nd na xp e bi bj lg 0 0 0 0 := by
  simp [lmSysB, lmPt]

@[simp] theorem lmSysC_append :
    lmSysC L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) vb)) =
      lmPt L0 i j p nb nc nd na xp e bi bj lg vb 0 0 0 := by
  simp [lmSysC, lmPt]

@[simp] theorem lmSysD_append :
    lmSysD L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc)) =
      lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc 0 0 := by
  simp [lmSysD, lmPt]

@[simp] theorem lmSysE_append :
    lmSysE L0 i j nb nc nd na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) vb) vc) vd)) =
      lmPt L0 i j p nb nc nd na xp e bi bj lg vb vc vd 0 := by
  simp [lmSysE, lmPt]

variable (ExtB : Set (Space (lmDim L0 i j p nb nc nd na))) (hExtB : IsOpen ExtB)
variable (ExtC : Set (Space (lmDim L0 i j p nb nc nd na))) (hExtC : IsOpen ExtC)
variable (ExtD : Set (Space (lmDim L0 i j p nb nc nd na))) (hExtD : IsOpen ExtD)
variable (Ext : Set (Space (lmDim L0 i j p nb nc nd na))) (hExt : IsOpen Ext)
variable (ψB : Fin nb → TerminalExpression Qc) (ψC : Fin nc → TerminalExpression Qc)
  (ψD : Fin nd → TerminalExpression Qc) (ψE : Fin (na + 1) → TerminalExpression Qc)

/-- The tie functions of the stages. -/
def lmTieB (q : Fin nb) (u : Space ((p + 4) + AX)) : ℝ :=
  (ψB q).eval (lmSysB L0 i j nb nc nd na u)

def lmTieC (q : Fin nc) (u : Space ((p + 4) + (AX + nb))) : ℝ :=
  (ψC q).eval (lmSysC L0 i j nb nc nd na u)

def lmTieD (q : Fin nd) (u : Space ((p + 4) + ((AX + nb) + nc))) : ℝ :=
  (ψD q).eval (lmSysD L0 i j nb nc nd na u)

def lmTieE (q : Fin (na + 1)) (u : Space ((p + 4) + (((AX + nb) + nc) + nd))) : ℝ :=
  (ψE q).eval (lmSysE L0 i j nb nc nd na u)

theorem lmTieB_analytic (hψ : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) (q : Fin nb) :
    AnalyticOnNhd ℝ (lmTieB L0 i j nb nc nd na ψB q) (lmSysB L0 i j nb nc nd na ⁻¹' ExtB) :=
  fun u hu2 => (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lmSysB L0 i j nb nc nd na).analyticAt u)

theorem lmTieC_analytic (hψ : ∀ z ∈ ExtC, ∀ q, (ψC q).RegularAt z) (q : Fin nc) :
    AnalyticOnNhd ℝ (lmTieC L0 i j nb nc nd na ψC q) (lmSysC L0 i j nb nc nd na ⁻¹' ExtC) :=
  fun u hu2 => (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lmSysC L0 i j nb nc nd na).analyticAt u)

theorem lmTieD_analytic (hψ : ∀ z ∈ ExtD, ∀ q, (ψD q).RegularAt z) (q : Fin nd) :
    AnalyticOnNhd ℝ (lmTieD L0 i j nb nc nd na ψD q) (lmSysD L0 i j nb nc nd na ⁻¹' ExtD) :=
  fun u hu2 => (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lmSysD L0 i j nb nc nd na).analyticAt u)

theorem lmTieE_analytic (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) (q : Fin (na + 1)) :
    AnalyticOnNhd ℝ (lmTieE L0 i j nb nc nd na ψE q) (lmSysE L0 i j nb nc nd na ⁻¹' Ext) :=
  fun u hu2 => (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lmSysE L0 i j nb nc nd na).analyticAt u)

/-- The auxiliary stages. -/
def lmStageB (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) :
    RegularGraph (p + 4) (AX + nb) :=
  RegularGraph.stage (lgStage1 L0 hu i j ι) (fun _ => none) (fun _ => stageOK_none)
    (hExtB.preimage (lmSysB L0 i j nb nc nd na).continuous)
    (lmTieB_analytic L0 i j nb nc nd na ExtB ψB hψB)

def lmStageC (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z)
    (hψC : ∀ z ∈ ExtC, ∀ q, (ψC q).RegularAt z) :
    RegularGraph (p + 4) ((AX + nb) + nc) :=
  RegularGraph.stage (lmStageB L0 hu i j nb nc nd na ι ExtB hExtB ψB hψB) (fun _ => none)
    (fun _ => stageOK_none) (hExtC.preimage (lmSysC L0 i j nb nc nd na).continuous)
    (lmTieC_analytic L0 i j nb nc nd na ExtC ψC hψC)

def lmStageD (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z)
    (hψC : ∀ z ∈ ExtC, ∀ q, (ψC q).RegularAt z) (hψD : ∀ z ∈ ExtD, ∀ q, (ψD q).RegularAt z) :
    RegularGraph (p + 4) (((AX + nb) + nc) + nd) :=
  RegularGraph.stage (lmStageC L0 hu i j nb nc nd na ι ExtB hExtB ExtC hExtC ψB ψC hψB hψC)
    (fun _ => none) (fun _ => stageOK_none) (hExtD.preimage (lmSysD L0 i j nb nc nd na).continuous)
    (lmTieD_analytic L0 i j nb nc nd na ExtD ψD hψD)

/-- The argument and output stage. -/
def lmStage2 (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z)
    (hψC : ∀ z ∈ ExtC, ∀ q, (ψC q).RegularAt z) (hψD : ∀ z ∈ ExtD, ∀ q, (ψD q).RegularAt z)
    (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) :
    RegularGraph (p + 4) ((((AX + nb) + nc) + nd) + (na + 1)) :=
  RegularGraph.stage (lmStageD L0 hu i j nb nc nd na ι ExtB hExtB ExtC hExtC ExtD hExtD ψB ψC ψD
      hψB hψC hψD) (fun _ => none) (fun _ => stageOK_none)
    (hExt.preimage (lmSysE L0 i j nb nc nd na).continuous)
    (lmTieE_analytic L0 i j nb nc nd na Ext ψE hψ)

end Graph

end Hilbert16.TerminalAnnuli
