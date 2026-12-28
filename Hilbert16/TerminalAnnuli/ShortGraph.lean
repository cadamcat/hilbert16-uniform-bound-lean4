import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LitGraph
import Hilbert16.TerminalAnnuli.LitStage
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.ShortLetter
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
/-!
# The regular graph of a short logarithmic letter

The graph is built in two diagonal stages over the pulled-back product of the
two endpoint charts. The first stage ties four new coordinates to the chart
slots by logarithms (left clock, left state, right clock, right state). The
second stage ties one explicit coordinate to the output expression, which is
evaluated at the system point with output coordinate zero. Finally the graph
is restricted to the admitted base of the letter.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

namespace RegularGraph

/-- The restriction of a regular graph to an open part of its base. -/
def restrict {n h : ℕ} (G : RegularGraph n h) (B : Set (Space n)) (hB : IsOpen B)
    (hsub : B ⊆ G.base) : RegularGraph n h where
  base := B
  base_open := hB
  branch := G.branch
  branch_analytic := fun x hx => G.branch_analytic x (hsub hx)
  equation := G.equation
  ambient := G.ambient
  ambient_open := G.ambient_open
  equation_analytic := G.equation_analytic
  tied := fun x hx => G.tied x (hsub hx)
  regular := fun x hx => G.regular x (hsub hx)
  unique := fun x hx => G.unique x (hsub hx)

end RegularGraph

/-- Reassociation of three blocks. -/
def assocL (p e h : ℕ) : Space ((p + e) + h) →L[ℝ] Space (p + (e + h)) :=
  pairL ((blk1 p e).comp (blk1 (p + e) h))
    (pairL ((blk2 p e).comp (blk1 (p + e) h)) (blk2 (p + e) h))

@[simp] theorem assocL_append {p e h : ℕ} (x : Space p) (y : Space e) (w : Space h) :
    assocL p e h (Fin.append (Fin.append x y) w) = Fin.append x (Fin.append y w) := by
  simp [assocL]

/-- The inverse reassociation. -/
def assocR (p e h : ℕ) : Space (p + (e + h)) →L[ℝ] Space ((p + e) + h) :=
  pairL (pairL (blk1 p (e + h)) ((blk1 e h).comp (blk2 p (e + h))))
    ((blk2 e h).comp (blk2 p (e + h)))

@[simp] theorem assocR_append {p e h : ℕ} (x : Space p) (y : Space e) (w : Space h) :
    assocR p e h (Fin.append x (Fin.append y w)) = Fin.append (Fin.append x y) w := by
  simp [assocR]

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A} (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {nL nR r k : ℕ} (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
variable (Lmax : ℝ)

section Stage1

/-- The chart slots tied by logarithms: left clock, left state, right clock,
right state. -/
def shortSlot : Fin 4 → Fin (L0.aux i + L0.aux j) :=
  ![Fin.castAdd _ (L0.slotA hu.T i), Fin.castAdd _ (L0.slotB hu.T i),
    Fin.natAdd _ (L0.slotA hu.T j), Fin.natAdd _ (L0.slotB hu.T j)]

/-- The signs of the four logarithmic ties. -/
def shortCoef : Fin 4 → ℝ :=
  ![(hu.T.cA : ℝ), (hu.T.cB : ℝ), (hu.T.cA : ℝ), (hu.T.cB : ℝ)]

theorem shortCoef_cases (t : Fin 4) : ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ shortCoef L0 hu t = (c : ℝ) := by
  fin_cases t
  · exact ⟨hu.T.cA, hu.T.hA, rfl⟩
  · exact ⟨hu.T.cB, hu.T.hB, rfl⟩
  · exact ⟨hu.T.cA, hu.T.hA, rfl⟩
  · exact ⟨hu.T.cB, hu.T.hB, rfl⟩

theorem stageOK_coef (t : Fin 4) : StageOK (some (shortCoef L0 hu t)) := by
  intro c hc
  cases hc
  obtain ⟨c', hc', e⟩ := shortCoef_cases L0 hu t
  rw [e]
  exact LogTieSpec.ne_zero hc'

/-- The tied chart slot value. -/
def shortTie (t : Fin 4)
    (u : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + (L0.aux i + L0.aux j))) : ℝ :=
  blk2 _ _ u (shortSlot L0 hu i j t)

theorem shortTie_analytic (t : Fin 4) :
    AnalyticOnNhd ℝ (shortTie L0 hu i j (k := k) (r := r) t) univ := fun u _ =>
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L0.aux i + L0.aux j) => ℝ)
    (shortSlot L0 hu i j t)).comp (blk2 _ _)).analyticAt u

theorem stageOK_one : StageOK (some (1 : ℝ)) := by
  intro c hc
  cases hc
  exact one_ne_zero

theorem stageOK_none : StageOK none := by
  intro c hc
  cases hc

/-- The first stage: four logarithmic ties. -/
def shortStage1 :
    RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4) ((L0.aux i + L0.aux j) + 4) :=
  RegularGraph.stage (chartsProd L0 hu i j (k := k) (r := r)) (fun t => some (shortCoef L0 hu t))
    (stageOK_coef L0 hu) isOpen_univ (shortTie_analytic L0 hu i j)

end Stage1

section Stage2

variable (B : StepBox D.spec) (R : ℝ) (hR : 0 < R) (N : ℕ)

/-- The system point of a second-stage input, with output coordinate zero. -/
def shortSysL : Space ((shortPDim L0 hu (k := k) (r := r) + 4) + ((L0.aux i + L0.aux j) + 4))
    →L[ℝ] Space (shortDim L0 hu i j (k := k) (r := r)) :=
  (assocL (shortPDim L0 hu (k := k) (r := r)) 4 (((L0.aux i + L0.aux j) + 4) + 1)).comp
    (pairL (blk1 _ _) (pairL (blk2 _ _) (0 : Space _ →L[ℝ] Space 1)))

@[simp] theorem shortSysL_append (x : Space (shortPDim L0 hu (k := k) (r := r)))
    (e : Space 4) (y : Space ((L0.aux i + L0.aux j) + 4)) :
    shortSysL L0 hu i j (Fin.append (Fin.append x e) y) =
      Fin.append x (Fin.append e (Fin.append y (0 : Space 1))) := by
  simp [shortSysL]

/-- The open set where the output expression is regular. -/
def shortU2 : Set (Space ((shortPDim L0 hu (k := k) (r := r) + 4) +
    ((L0.aux i + L0.aux j) + 4))) :=
  shortSysL L0 hu i j ⁻¹'
    Vtower (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N N

theorem shortU2_open (hN : 0 < N) : IsOpen (shortU2 L0 hu i j D B R hR N) :=
  ((Vtower_reg (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r))) L0 hu i j D B R hR N
    hN N le_rfl).1).preimage (shortSysL L0 hu i j).continuous

/-- The output expression is regular on the top tower level. -/
theorem outputE_regular (hN : 0 < N) (z : Space (shortDim L0 hu i j (k := k) (r := r)))
    (hz : z ∈ Vtower (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
      L0 hu i j D B R hR N N) :
    (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
      L0 hu i j D B R hR N).RegularAt z := by
  have hit := (Vtower_reg (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
    L0 hu i j D B R hR N hN N le_rfl).2 z hz
  unfold outputE
  exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, ⟨trivial, by
    unfold lenE
    exact ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩, ⟨trivial, hit⟩⟩⟩

/-- The output tie function. -/
def shortOut (_ : Fin 1) (u : Space ((shortPDim L0 hu (k := k) (r := r) + 4) +
    ((L0.aux i + L0.aux j) + 4))) : ℝ :=
  (outputE (Qc := shortNoCalls (shortDim L0 hu i j (k := k) (r := r)))
    L0 hu i j D B R hR N).eval (shortSysL L0 hu i j u)

theorem shortOut_analytic (hN : 0 < N) (t : Fin 1) :
    AnalyticOnNhd ℝ (shortOut L0 hu i j D B R hR N t) (shortU2 L0 hu i j D B R hR N) :=
  fun u hu2 =>
    (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
      (outputE_regular L0 hu i j D B R hR N hN _ hu2)).comp
      ((shortSysL L0 hu i j).analyticAt u)

/-- The second stage: the explicit output tie. -/
def shortStage2 (hN : 0 < N) :
    RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4) (((L0.aux i + L0.aux j) + 4) + 1) :=
  RegularGraph.stage (shortStage1 L0 hu i j) (fun _ => none) (fun _ => stageOK_none)
    (shortU2_open L0 hu i j D B R hR N hN) (shortOut_analytic L0 hu i j D B R hR N hN)

/-- The graph of a short letter: the second stage restricted to the admitted
base. -/
def shortGraph (hN : 0 < N)
    (hsub : shortBase (shortAtlas L0 hu) i j D M1 Lmax ⊆
      (shortStage2 L0 hu i j D B R hR N hN).base) :
    RegularGraph (shortPDim L0 hu (k := k) (r := r) + 4) (((L0.aux i + L0.aux j) + 4) + 1) :=
  RegularGraph.restrict (shortStage2 L0 hu i j D B R hR N hN)
    (shortBase (shortAtlas L0 hu) i j D M1 Lmax) (shortBase_open (shortAtlas L0 hu) i j D M1 Lmax) hsub

end Stage2

#print axioms shortGraph

end Hilbert16.TerminalAnnuli
