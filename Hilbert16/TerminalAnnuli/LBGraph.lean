import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortFit
import Hilbert16.TerminalAnnuli.ShortGraph
import Hilbert16.TerminalAnnuli.ShortSys
/-!
# Letter graphs with explicit auxiliary, argument and output ties

The general letter graph over a literal chart presentation: the pulled-back
product of two endpoint charts, the four logarithmic ties, a stage of
explicit auxiliary ties, and a stage of explicit ties for the kernel
arguments and the output. Each explicit tie is a terminal expression
evaluated at the system point whose later coordinates are zero.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) {r k : ℕ} (nb na : ℕ)

/-- The system dimension of a letter with `nb` auxiliary ties and `na` kernel
arguments. -/
abbrev lbDim : ℕ :=
  shortPDim L0 hu (k := k) (r := r) + (4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))

section Points

/-- A system point from its blocks. -/
def lbPt (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1)) :
    Space (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.append xp (Fin.append e (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w))

def lbTie (t : Fin 4) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb
    (Fin.natAdd (L0.aux i + L0.aux j) t))))

def lbCL (c : Fin (L0.aux i)) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.castAdd (L0.aux j) c)))))

def lbCR (c : Fin (L0.aux j)) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.natAdd (L0.aux i) c)))))

def lbB (q : Fin nb) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.natAdd ((L0.aux i + L0.aux j) + 4) q)))

def lbS2 (q : Fin (na + 1)) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) q))

def lbA0 : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.castAdd _ (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k)))

def lbChi (c : Fin r) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.castAdd _ (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) c))

def lbOrd (s : Fin k) : Fin (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  Fin.castAdd _ (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.castSucc s)))

variable (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

@[simp] theorem lbPt_tie (t : Fin 4) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbTie L0 hu i j nb na t) = lg t := by
  simp [lbPt, lbTie]

@[simp] theorem lbPt_cL (c : Fin (L0.aux i)) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbCL L0 hu i j nb na c) = bi c := by
  simp [lbPt, lbCL]

@[simp] theorem lbPt_cR (c : Fin (L0.aux j)) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbCR L0 hu i j nb na c) = bj c := by
  simp [lbPt, lbCR]

@[simp] theorem lbPt_b (q : Fin nb) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbB L0 hu i j nb na q) = v q := by
  simp [lbPt, lbB]

@[simp] theorem lbPt_s2 (q : Fin (na + 1)) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbS2 L0 hu i j nb na q) = w q := by
  simp [lbPt, lbS2]

@[simp] theorem lbPt_a0 :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbA0 L0 hu i j nb na (k := k) (r := r)) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.last k))) := by
  simp [lbPt, lbA0]

@[simp] theorem lbPt_chi (c : Fin r) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbChi L0 hu i j nb na (k := k) (r := r) c) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.natAdd (k + 1) c)) := by
  simp [lbPt, lbChi]

@[simp] theorem lbPt_ord (s : Fin k) :
    lbPt L0 hu i j nb na xp e bi bj lg v w (lbOrd L0 hu i j nb na (k := k) (r := r) s) =
      xp (Fin.natAdd (shortAtlas L0 hu).paramCount (Fin.castAdd r (Fin.castSucc s))) := by
  simp [lbPt, lbOrd]

end Points

section Graph

variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lbDim L0 hu i j nb na (k := k) (r := r))}

/-- The system point of a first-stage graph point, with zero later blocks. -/
def lbSysB : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + ((L0.aux i + L0.aux j) + 4))
    →L[ℝ] Space (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  (assocL (shortPDim L0 hu (k := k) (r := r)) 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nb))
      (0 : Space _ →L[ℝ] Space (na + 1))))

/-- The system point of an auxiliary-stage graph point, with zero last block. -/
def lbSysC : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + (((L0.aux i + L0.aux j) + 4) + nb))
    →L[ℝ] Space (lbDim L0 hu i j nb na (k := k) (r := r)) :=
  (assocL (shortPDim L0 hu (k := k) (r := r)) 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space (na + 1))))

@[simp] theorem lbSysB_append (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) :
    lbSysB L0 hu i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) =
      lbPt L0 hu i j nb na xp e bi bj lg 0 0 := by
  simp [lbSysB, lbPt]

@[simp] theorem lbSysC_append (xp : Space (shortPDim L0 hu (k := k) (r := r))) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) :
    lbSysC L0 hu i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) =
      lbPt L0 hu i j nb na xp e bi bj lg v 0 := by
  simp [lbSysC, lbPt]

variable (Ext : Set (Space (lbDim L0 hu i j nb na (k := k) (r := r)))) (hExt : IsOpen Ext)
variable (ψB : Fin nb → TerminalExpression Qc) (ψE : Fin (na + 1) → TerminalExpression Qc)

/-- The auxiliary tie functions. -/
def lbTieB (q : Fin nb)
    (u : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + ((L0.aux i + L0.aux j) + 4))) : ℝ :=
  (ψB q).eval (lbSysB L0 hu i j nb na u)

/-- The argument and output tie functions. -/
def lbTieC (q : Fin (na + 1))
    (u : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + (((L0.aux i + L0.aux j) + 4) + nb))) : ℝ :=
  (ψE q).eval (lbSysC L0 hu i j nb na u)

theorem lbTieB_analytic (hψ : ∀ z ∈ Ext, ∀ q, (ψB q).RegularAt z) (q : Fin nb) :
    AnalyticOnNhd ℝ (lbTieB L0 hu i j nb na ψB q) (lbSysB L0 hu i j nb na ⁻¹' Ext) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lbSysB L0 hu i j nb na).analyticAt u)

theorem lbTieC_analytic (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) (q : Fin (na + 1)) :
    AnalyticOnNhd ℝ (lbTieC L0 hu i j nb na ψE q) (lbSysC L0 hu i j nb na ⁻¹' Ext) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lbSysC L0 hu i j nb na).analyticAt u)

/-- The auxiliary stage. -/
def lbStageB (hψ : ∀ z ∈ Ext, ∀ q, (ψB q).RegularAt z) :
    RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4) (((L0.aux i + L0.aux j) + 4) + nb) :=
  RegularGraph.stage (shortStage1 L0 hu i j) (fun _ => none) (fun _ => stageOK_none)
    (hExt.preimage (lbSysB L0 hu i j nb na).continuous) (lbTieB_analytic L0 hu i j nb na Ext ψB hψ)

/-- The argument and output stage. -/
def lbStage2 (hψB : ∀ z ∈ Ext, ∀ q, (ψB q).RegularAt z) (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) :
    RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4)
      ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.stage (lbStageB L0 hu i j nb na Ext hExt ψB hψB) (fun _ => none)
    (fun _ => stageOK_none) (hExt.preimage (lbSysC L0 hu i j nb na).continuous)
    (lbTieC_analytic L0 hu i j nb na Ext ψE hψ)

end Graph

end Hilbert16.TerminalAnnuli
