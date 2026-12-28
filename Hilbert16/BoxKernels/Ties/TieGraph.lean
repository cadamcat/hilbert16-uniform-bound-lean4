import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.Ties.TieBase
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.ShortGraph
/-!
# Letter graphs with explicit ties over a general letter base

Over a letter base of dimension `p + 4`: the pulled-back product of two
endpoint charts, the four logarithmic ties, a stage of `nb` explicit
auxiliary ties, and a stage of explicit ties for the `na` kernel arguments
and the output. Each explicit tie is a terminal expression evaluated at the
system point whose later coordinates are zero; the auxiliary ties are
regular on one open set and the last stage on another, which may read the
auxiliary coordinates.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
variable (i j : Fin L0.count) (T : TieSpec L0 i j) (p : ℕ) (nb na : ℕ)

/-- The system dimension of a letter with `nb` auxiliary ties and `na` kernel
arguments over a base of dimension `p + 4`. -/
abbrev tgDim : ℕ := p + (4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))

section Points

/-- A system point from its blocks. -/
def tgPt (xp : Space p) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1)) :
    Space (tgDim L0 i j p nb na) :=
  Fin.append xp (Fin.append e (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w))

def tgP (s : Fin p) : Fin (tgDim L0 i j p nb na) := Fin.castAdd _ s

def tgE (q : Fin 4) : Fin (tgDim L0 i j p nb na) := Fin.natAdd p (Fin.castAdd _ q)

def tgTieI (t : Fin 4) : Fin (tgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb
    (Fin.natAdd (L0.aux i + L0.aux j) t))))

def tgCL (c : Fin (L0.aux i)) : Fin (tgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.castAdd (L0.aux j) c)))))

def tgCR (c : Fin (L0.aux j)) : Fin (tgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.natAdd (L0.aux i) c)))))

def tgB (q : Fin nb) : Fin (tgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.natAdd ((L0.aux i + L0.aux j) + 4) q)))

def tgS2 (q : Fin (na + 1)) : Fin (tgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) q))

variable (xp : Space p) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

@[simp] theorem tgPt_p (s : Fin p) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgP L0 i j p nb na s) = xp s := by
  simp [tgPt, tgP]

@[simp] theorem tgPt_e (q : Fin 4) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgE L0 i j p nb na q) = e q := by
  simp [tgPt, tgE]

@[simp] theorem tgPt_tie (t : Fin 4) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgTieI L0 i j p nb na t) = lg t := by
  simp [tgPt, tgTieI]

@[simp] theorem tgPt_cL (c : Fin (L0.aux i)) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgCL L0 i j p nb na c) = bi c := by
  simp [tgPt, tgCL]

@[simp] theorem tgPt_cR (c : Fin (L0.aux j)) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgCR L0 i j p nb na c) = bj c := by
  simp [tgPt, tgCR]

@[simp] theorem tgPt_b (q : Fin nb) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgB L0 i j p nb na q) = v q := by
  simp [tgPt, tgB]

@[simp] theorem tgPt_s2 (q : Fin (na + 1)) :
    tgPt L0 i j p nb na xp e bi bj lg v w (tgS2 L0 i j p nb na q) = w q := by
  simp [tgPt, tgS2]

end Points

section Graph

variable {p}
variable (ι : Fin L0.paramCount → Fin p)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (tgDim L0 i j p nb na)}

/-- The system point of a first-stage graph point, with zero later blocks. -/
def tgSysB : Space ((p + 4) + ((L0.aux i + L0.aux j) + 4))
    →L[ℝ] Space (tgDim L0 i j p nb na) :=
  (assocL p 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nb))
      (0 : Space _ →L[ℝ] Space (na + 1))))

/-- The system point of an auxiliary-stage graph point, with zero last block. -/
def tgSysC : Space ((p + 4) + (((L0.aux i + L0.aux j) + 4) + nb))
    →L[ℝ] Space (tgDim L0 i j p nb na) :=
  (assocL p 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space (na + 1))))

@[simp] theorem tgSysB_append (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) :
    tgSysB L0 i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) =
      tgPt L0 i j p nb na xp e bi bj lg 0 0 := by
  simp [tgSysB, tgPt]

@[simp] theorem tgSysC_append (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) :
    tgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) =
      tgPt L0 i j p nb na xp e bi bj lg v 0 := by
  simp [tgSysC, tgPt]

variable (ExtB : Set (Space (tgDim L0 i j p nb na))) (hExtB : IsOpen ExtB)
variable (Ext : Set (Space (tgDim L0 i j p nb na))) (hExt : IsOpen Ext)
variable (ψB : Fin nb → TerminalExpression Qc) (ψE : Fin (na + 1) → TerminalExpression Qc)

/-- The auxiliary tie functions. -/
def tgTieB (q : Fin nb) (u : Space ((p + 4) + ((L0.aux i + L0.aux j) + 4))) : ℝ :=
  (ψB q).eval (tgSysB L0 i j nb na u)

/-- The argument and output tie functions. -/
def tgTieC (q : Fin (na + 1)) (u : Space ((p + 4) + (((L0.aux i + L0.aux j) + 4) + nb))) : ℝ :=
  (ψE q).eval (tgSysC L0 i j nb na u)

theorem tgTieB_analytic (hψ : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) (q : Fin nb) :
    AnalyticOnNhd ℝ (tgTieB L0 i j nb na ψB q) (tgSysB L0 i j nb na ⁻¹' ExtB) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((tgSysB L0 i j nb na).analyticAt u)

theorem tgTieC_analytic (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) (q : Fin (na + 1)) :
    AnalyticOnNhd ℝ (tgTieC L0 i j nb na ψE q) (tgSysC L0 i j nb na ⁻¹' Ext) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((tgSysC L0 i j nb na).analyticAt u)

/-- The auxiliary stage. -/
def tgStageB (hψ : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) :
    RegularGraph (p + 4) (((L0.aux i + L0.aux j) + 4) + nb) :=
  RegularGraph.stage (tgStage1 L0 i j T ι) (fun _ => none) (fun _ => stageOK_none)
    (hExtB.preimage (tgSysB L0 i j nb na).continuous) (tgTieB_analytic L0 i j nb na ExtB ψB hψ)

/-- The argument and output stage. -/
def tgStage2 (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) :
    RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.stage (tgStageB L0 i j T nb na ι ExtB hExtB ψB hψB) (fun _ => none)
    (fun _ => stageOK_none) (hExt.preimage (tgSysC L0 i j nb na).continuous)
    (tgTieC_analytic L0 i j nb na Ext ψE hψ)

end Graph

end Hilbert16.BoxKernels
