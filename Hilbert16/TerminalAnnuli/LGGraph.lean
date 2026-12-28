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

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count) (p : ℕ) (nb na : ℕ)

/-- The system dimension of a letter with `nb` auxiliary ties and `na` kernel
arguments over a base of dimension `p + 4`. -/
abbrev lgDim : ℕ := p + (4 + ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)))

section Points

/-- A system point from its blocks. -/
def lgPt (xp : Space p) (e : Space 4) (bi : Space (L0.aux i))
    (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1)) :
    Space (lgDim L0 i j p nb na) :=
  Fin.append xp (Fin.append e (Fin.append (Fin.append (Fin.append (Fin.append bi bj) lg) v) w))

def lgP (s : Fin p) : Fin (lgDim L0 i j p nb na) := Fin.castAdd _ s

def lgE (q : Fin 4) : Fin (lgDim L0 i j p nb na) := Fin.natAdd p (Fin.castAdd _ q)

def lgTieI (t : Fin 4) : Fin (lgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb
    (Fin.natAdd (L0.aux i + L0.aux j) t))))

def lgCL (c : Fin (L0.aux i)) : Fin (lgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.castAdd (L0.aux j) c)))))

def lgCR (c : Fin (L0.aux j)) : Fin (lgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.castAdd nb (Fin.castAdd 4
    (Fin.natAdd (L0.aux i) c)))))

def lgB (q : Fin nb) : Fin (lgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.castAdd (na + 1) (Fin.natAdd ((L0.aux i + L0.aux j) + 4) q)))

def lgS2 (q : Fin (na + 1)) : Fin (lgDim L0 i j p nb na) :=
  Fin.natAdd _ (Fin.natAdd 4 (Fin.natAdd (((L0.aux i + L0.aux j) + 4) + nb) q))

variable (xp : Space p) (e : Space 4)
  (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) (w : Space (na + 1))

@[simp] theorem lgPt_p (s : Fin p) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgP L0 i j p nb na s) = xp s := by
  simp [lgPt, lgP]

@[simp] theorem lgPt_e (q : Fin 4) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgE L0 i j p nb na q) = e q := by
  simp [lgPt, lgE]

@[simp] theorem lgPt_tie (t : Fin 4) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgTieI L0 i j p nb na t) = lg t := by
  simp [lgPt, lgTieI]

@[simp] theorem lgPt_cL (c : Fin (L0.aux i)) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgCL L0 i j p nb na c) = bi c := by
  simp [lgPt, lgCL]

@[simp] theorem lgPt_cR (c : Fin (L0.aux j)) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgCR L0 i j p nb na c) = bj c := by
  simp [lgPt, lgCR]

@[simp] theorem lgPt_b (q : Fin nb) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgB L0 i j p nb na q) = v q := by
  simp [lgPt, lgB]

@[simp] theorem lgPt_s2 (q : Fin (na + 1)) :
    lgPt L0 i j p nb na xp e bi bj lg v w (lgS2 L0 i j p nb na q) = w q := by
  simp [lgPt, lgS2]

end Points

section Graph

variable {p}
variable (ι : Fin L0.paramCount → Fin p)
variable {cc : ℕ} {Qc : Fin cc → PrimitiveCall (lgDim L0 i j p nb na)}

/-- The system point of a first-stage graph point, with zero later blocks. -/
def lgSysB : Space ((p + 4) + ((L0.aux i + L0.aux j) + 4))
    →L[ℝ] Space (lgDim L0 i j p nb na) :=
  (assocL p 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space nb))
      (0 : Space _ →L[ℝ] Space (na + 1))))

/-- The system point of an auxiliary-stage graph point, with zero last block. -/
def lgSysC : Space ((p + 4) + (((L0.aux i + L0.aux j) + 4) + nb))
    →L[ℝ] Space (lgDim L0 i j p nb na) :=
  (assocL p 4 ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1))).comp
    (pairL (blk1 _ _) (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space (na + 1))))

@[simp] theorem lgSysB_append (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) :
    lgSysB L0 i j nb na (Fin.append (Fin.append xp e) (Fin.append (Fin.append bi bj) lg)) =
      lgPt L0 i j p nb na xp e bi bj lg 0 0 := by
  simp [lgSysB, lgPt]

@[simp] theorem lgSysC_append (xp : Space p) (e : Space 4)
    (bi : Space (L0.aux i)) (bj : Space (L0.aux j)) (lg : Space 4) (v : Space nb) :
    lgSysC L0 i j nb na (Fin.append (Fin.append xp e)
      (Fin.append (Fin.append (Fin.append bi bj) lg) v)) =
      lgPt L0 i j p nb na xp e bi bj lg v 0 := by
  simp [lgSysC, lgPt]

variable (ExtB : Set (Space (lgDim L0 i j p nb na))) (hExtB : IsOpen ExtB)
variable (Ext : Set (Space (lgDim L0 i j p nb na))) (hExt : IsOpen Ext)
variable (ψB : Fin nb → TerminalExpression Qc) (ψE : Fin (na + 1) → TerminalExpression Qc)

/-- The auxiliary tie functions. -/
def lgTieB (q : Fin nb) (u : Space ((p + 4) + ((L0.aux i + L0.aux j) + 4))) : ℝ :=
  (ψB q).eval (lgSysB L0 i j nb na u)

/-- The argument and output tie functions. -/
def lgTieC (q : Fin (na + 1)) (u : Space ((p + 4) + (((L0.aux i + L0.aux j) + 4) + nb))) : ℝ :=
  (ψE q).eval (lgSysC L0 i j nb na u)

theorem lgTieB_analytic (hψ : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) (q : Fin nb) :
    AnalyticOnNhd ℝ (lgTieB L0 i j nb na ψB q) (lgSysB L0 i j nb na ⁻¹' ExtB) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lgSysB L0 i j nb na).analyticAt u)

theorem lgTieC_analytic (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) (q : Fin (na + 1)) :
    AnalyticOnNhd ℝ (lgTieC L0 i j nb na ψE q) (lgSysC L0 i j nb na ⁻¹' Ext) := fun u hu2 =>
  (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _ (hψ _ hu2 q)).comp
    ((lgSysC L0 i j nb na).analyticAt u)

/-- The auxiliary stage. -/
def lgStageB (hψ : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) :
    RegularGraph (p + 4) (((L0.aux i + L0.aux j) + 4) + nb) :=
  RegularGraph.stage (lgStage1 L0 hu i j ι) (fun _ => none) (fun _ => stageOK_none)
    (hExtB.preimage (lgSysB L0 i j nb na).continuous) (lgTieB_analytic L0 i j nb na ExtB ψB hψ)

/-- The argument and output stage. -/
def lgStage2 (hψB : ∀ z ∈ ExtB, ∀ q, (ψB q).RegularAt z) (hψ : ∀ z ∈ Ext, ∀ q, (ψE q).RegularAt z) :
    RegularGraph (p + 4) ((((L0.aux i + L0.aux j) + 4) + nb) + (na + 1)) :=
  RegularGraph.stage (lgStageB L0 hu i j nb na ι ExtB hExtB ψB hψB) (fun _ => none)
    (fun _ => stageOK_none) (hExt.preimage (lgSysC L0 i j nb na).continuous)
    (lgTieC_analytic L0 i j nb na Ext ψE hψ)

end Graph

end Hilbert16.TerminalAnnuli
