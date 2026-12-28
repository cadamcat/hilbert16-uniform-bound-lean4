import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Generalized letter coordinates and chart values

Over a generalized atlas, the letter parameter block holds the atlas
parameter, the ordinary factor parameters with the field amplitude appended,
and the profile coefficients, followed by the two proposed endpoints. The
clock and state values at the two ends, the amplitude and the clock length
are analytic wherever both endpoints lie in their charts. Unlike the
logarithmic mixed letters, the amplitude here is field-only data whose
straightened slope is computed from the endpoints in the branch; these
coordinates carry it unchanged.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {k r : ℕ}

/-- The generalized letter parameter dimension. -/
abbrev genParamCount : ℕ := G.paramCount + ((k + 1) + r)

section Coordinates

variable {G}

def gat (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space G.paramCount :=
  blk1 G.paramCount ((k + 1) + r) (blk1 _ 4 y)

def geta (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space (k + 1) :=
  blk1 (k + 1) r (blk2 G.paramCount ((k + 1) + r) (blk1 _ 4 y))

def gchi (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space r :=
  blk2 (k + 1) r (blk2 G.paramCount ((k + 1) + r) (blk1 _ 4 y))

def gend (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space 4 :=
  blk2 _ 4 y

def gleftPt (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    Space (G.paramCount + 2) :=
  Fin.append (gat y) (leftPlaneL (gend y))

def grightPt (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    Space (G.paramCount + 2) :=
  Fin.append (gat y) (rightPlaneL (gend y))

/-- The ordinary block of the letter parameter. -/
def gord (y : Space (genParamCount G (k := k) (r := r) + 4)) : Space k :=
  fun l => geta y (Fin.castSucc l)

end Coordinates

/-- The generalized letter parameter of a field. -/
def genLayerParam (G : GenAtlas P) (ord : Space a → Space k) (amp : Space a → ℝ)
    (χ : Space a → Space r) (V : PolynomialVectorField) :
    Space (genParamCount G (k := k) (r := r)) :=
  Fin.append (G.param V) (Fin.append (Fin.snoc (α := fun _ => ℝ) (ord (A.parameter V))
    (amp (A.parameter V))) (χ (A.parameter V)))

section Values

variable {G}

def gΘL (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  G.clock i (gleftPt y)

def gΥL (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  G.state i (gleftPt y)

def gΘR (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  G.clock j (grightPt y)

def gΥR (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  G.state j (grightPt y)

def gA (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  geta y (Fin.last k)

def gLen (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ := gΘR j y - gΘL i y

/-- Points where both endpoints lie in their charts. -/
def genChartSet : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  {y | gleftPt y ∈ G.domain i ∧ grightPt y ∈ G.domain j}

end Values

section Analytic

variable {G i j}

theorem genClm_analyticAt {m n : ℕ} (L : Space m →L[ℝ] Space n) (y : Space m) :
    AnalyticAt ℝ L y := L.analyticAt y

theorem gat_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gat (G := G) (k := k) (r := r)) y :=
  (genClm_analyticAt _ _).comp (genClm_analyticAt _ y)

theorem geta_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (geta (G := G) (k := k) (r := r)) y :=
  (genClm_analyticAt _ _).comp ((genClm_analyticAt _ _).comp (genClm_analyticAt _ y))

theorem gchi_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gchi (G := G) (k := k) (r := r)) y :=
  (genClm_analyticAt _ _).comp ((genClm_analyticAt _ _).comp (genClm_analyticAt _ y))

theorem gend_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gend (G := G) (k := k) (r := r)) y := genClm_analyticAt _ y

theorem gleftPt_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gleftPt (G := G) (k := k) (r := r)) y :=
  genAppend_analytic (gat_analytic y) ((genClm_analyticAt _ _).comp (gend_analytic y))

theorem grightPt_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (grightPt (G := G) (k := k) (r := r)) y :=
  genAppend_analytic (gat_analytic y) ((genClm_analyticAt _ _).comp (gend_analytic y))

theorem genChartSet_open : IsOpen (genChartSet i j (k := k) (r := r)) := by
  have hl : Continuous (gleftPt (G := G) (k := k) (r := r)) :=
    continuous_iff_continuousAt.mpr fun y => (gleftPt_analytic y).continuousAt
  have hr : Continuous (grightPt (G := G) (k := k) (r := r)) :=
    continuous_iff_continuousAt.mpr fun y => (grightPt_analytic y).continuousAt
  exact ((G.domain_open i).preimage hl).inter ((G.domain_open j).preimage hr)

variable (i j)

theorem gΘL_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) : AnalyticAt ℝ (gΘL i) y :=
  (G.clock_analytic i _ hy.1).comp (gleftPt_analytic y)

theorem gΥL_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) : AnalyticAt ℝ (gΥL i) y :=
  (G.state_analytic i _ hy.1).comp (gleftPt_analytic y)

theorem gΘR_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) : AnalyticAt ℝ (gΘR j) y :=
  (G.clock_analytic j _ hy.2).comp (grightPt_analytic y)

theorem gΥR_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) : AnalyticAt ℝ (gΥR j) y :=
  (G.state_analytic j _ hy.2).comp (grightPt_analytic y)

theorem gA_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gA (G := G) (k := k) (r := r)) y :=
  analyticAt_pi_iff.mp (geta_analytic y) _

theorem gord_analytic (y : Space (genParamCount G (k := k) (r := r) + 4)) :
    AnalyticAt ℝ (gord (G := G) (k := k) (r := r)) y :=
  AnalyticAt.pi fun l => analyticAt_pi_iff.mp (geta_analytic y) _

theorem gLen_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ genChartSet i j) : AnalyticAt ℝ (gLen i j) y :=
  (gΘR_analytic i j hy).sub (gΘL_analytic i j hy)

end Analytic

#print axioms gleftPt_analytic
#print axioms genChartSet_open
#print axioms gLen_analytic

end Hilbert16.TerminalAnnuli
