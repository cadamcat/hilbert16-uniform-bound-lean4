import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Finite literal chart presentations of prepared pieces

Preparation is performed with the field coefficients as parameters. Its
parameter-only data (centers, coefficients, bounded unit arguments) are
retained as independent coordinates, and the change from a physical point
back to the prepared clock and state is a finite regular graph whose
equations and strict margins are finite call-free terminal expressions:
translations, products, ratios, positive rational powers and bounded
analytic operations on smaller boxes with larger analytic room.

A literal chart presentation of a prepared piece consists of finitely many
such graphs, each computing the prepared clock and state of the physical
points of its admitted open domain, which together cover the piece.

From a literal chart presentation, the logarithmic clock and state form a
finite jointly analytic logarithmic chart atlas.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The two coordinate functions as a finite family for preparation. -/
def coordFamily (P : ScalarIdentityPiece A) :
    Fin 2 → Hilbert16.Preparation.Space (a + 2) → ℝ :=
  ![fun x => (P.coordinate x).1, fun x => (P.coordinate x).2]

/-- The empty family of primitive calls. -/
abbrev noCalls (D : ℕ) : Fin 0 → PrimitiveCall D := fun i => Fin.elim0 i

/-- Finite terminal expressions without primitive calls. -/
abbrev LiteralExpression (D : ℕ) := TerminalExpression (noCalls D)

/-- A finite literal regular graph on `n` input coordinates with `h`
auxiliary coordinates. The graph equations are the equations of an open
system whose equations and strict margins are finite call-free terminal
expressions, and whose domain is positive-margin complete. Every graph point
of the base lies in the system domain, and the system domain lies in the
ambient set where the graph is locally unique. -/
structure LiteralGraph (n h : ℕ) where
  graph : RegularGraph n h
  system : OpenSystem n h h
  equation : Fin h → LiteralExpression (n + h)
  margin : Fin system.marginCount → LiteralExpression (n + h)
  equation_identity : ∀ x ∈ system.domain, system.equation x = fun j => (equation j).eval x
  margin_identity : ∀ x ∈ system.domain, ∀ j, system.margin j x = (margin j).eval x
  equation_regular : ∀ x ∈ system.domain, ∀ j, (equation j).RegularAt x
  margin_regular : ∀ x ∈ system.domain, ∀ j, (margin j).RegularAt x
  domain_graph : ∀ z ∈ system.domain, z ∈ graph.ambient
  graph_points : ∀ x ∈ graph.base, Fin.append x (graph.branch x) ∈ system.domain
  equations : ∀ z ∈ system.domain, system.equation z = graph.equation z

/-- A finite literal chart presentation of a prepared piece. The parameter
block depends on the field alone; its entries are independent coordinates.
Chart `j` is a finite literal regular graph on the parameter block and one
physical point; two of its auxiliary coordinates are the prepared clock and
state of every physical point of the piece in its base. The bases cover the
piece. Source: 09-subdivision.tex:192–197,662–666,746–764;
11-counting.tex:304–336. -/
structure LiteralChartPresentation {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  paramCount : ℕ
  param : PolynomialVectorField → Space paramCount
  count : ℕ
  aux : Fin count → ℕ
  chart : ∀ j, LiteralGraph (paramCount + 2) (aux j)
  clockSlot : ∀ j, Fin (aux j)
  stateSlot : ∀ j, Fin (aux j)
  identity : ∀ V, V.DegreeLE d → ∀ j (z : Plane),
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
    Fin.append (param V) (planeCoordinates z) ∈ (chart j).graph.base →
      (chart j).graph.branch (Fin.append (param V) (planeCoordinates z)) (clockSlot j) =
          (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 ∧
        (chart j).graph.branch (Fin.append (param V) (planeCoordinates z)) (stateSlot j) =
          (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2
  covered : ∀ V, V.DegreeLE d → ∀ z : Plane,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
      ∃ j, Fin.append (param V) (planeCoordinates z) ∈ (chart j).graph.base

/-- The proposed preparation package: every prepared annulus piece has a
finite literal chart presentation.
Source: 09-subdivision.tex:192–197,233–254,662–666,746–764;
11-counting.tex:304–336. -/
def LiteralChartPresentationStatement : Prop :=
  ∀ (d a : ℕ) (A : PolynomialFieldFamily d a) (P : ScalarIdentityPiece A) (ε : ℝ),
    AnnulusForm P ε → Nonempty (LiteralChartPresentation P)

namespace LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L : LiteralChartPresentation P)

/-- The value of one auxiliary slot of a chart. -/
def slot (j : Fin L.count) (k : Fin (L.aux j)) (x : Space (L.paramCount + 2)) : ℝ :=
  (L.chart j).graph.branch x k

theorem slot_analytic (j : Fin L.count) (k : Fin (L.aux j)) :
    AnalyticOnNhd ℝ (L.slot j k) (L.chart j).graph.base := fun x hx =>
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L.aux j) => ℝ) k).analyticAt _ |>.comp
    ((L.chart j).graph.branch_analytic x hx)

/-- The part of a chart base where the prepared clock and state are positive. -/
def posDomain (j : Fin L.count) : Set (Space (L.paramCount + 2)) :=
  {x | x ∈ (L.chart j).graph.base ∧ 0 < L.slot j (L.clockSlot j) x ∧
    0 < L.slot j (L.stateSlot j) x}

theorem posDomain_open (j : Fin L.count) : IsOpen (L.posDomain j) := by
  have hb := (L.chart j).graph.base_open
  have h1 := ((L.slot_analytic j (L.clockSlot j)).continuousOn).isOpen_inter_preimage hb
    (isOpen_Ioi (a := (0 : ℝ)))
  have h2 := ((L.slot_analytic j (L.stateSlot j)).continuousOn).isOpen_inter_preimage hb
    (isOpen_Ioi (a := (0 : ℝ)))
  have e : L.posDomain j = ((L.chart j).graph.base ∩ L.slot j (L.clockSlot j) ⁻¹' Ioi 0) ∩
      ((L.chart j).graph.base ∩ L.slot j (L.stateSlot j) ⁻¹' Ioi 0) := by
    ext x
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, ⟨h0, h2⟩⟩, fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ => ⟨h0, h1, h2⟩⟩
  rw [e]
  exact h1.inter h2

/-- Any function analytic on the positive half-line, applied to a positive
slot, is analytic on the positive part of the chart. Applied to the clock and
state slots this gives the logarithmic chart (`Real.log`) and the swapped
power chart (`τ ^ λ`, `u ^ (1 - m)`). -/
theorem map_analytic (j : Fin L.count) (k : Fin (L.aux j)) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioi 0))
    (hk : ∀ x ∈ L.posDomain j, 0 < L.slot j k x) :
    AnalyticOnNhd ℝ (fun x => f (L.slot j k x)) (L.posDomain j) := fun x hx =>
  (hf _ (hk x hx)).comp (L.slot_analytic j k x hx.1)

/-- On the piece, the clock slot is the prepared clock. -/
theorem slot_clock (V : PolynomialVectorField) (hV : V.DegreeLE d) (j : Fin L.count) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region)
    (hd : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart j).graph.base) :
    L.slot j (L.clockSlot j) (Fin.append (L.param V) (planeCoordinates z)) =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 :=
  (L.identity V hV j z hz hd).1

/-- On the piece, the state slot is the prepared state. -/
theorem slot_state (V : PolynomialVectorField) (hV : V.DegreeLE d) (j : Fin L.count) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region)
    (hd : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart j).graph.base) :
    L.slot j (L.stateSlot j) (Fin.append (L.param V) (planeCoordinates z)) =
      (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2 :=
  (L.identity V hV j z hz hd).2

/-- Every physical point of the piece lies in the positive part of a chart. -/
theorem covered_pos (hu : ∀ x ∈ P.region, 0 < (P.coordinate x).2)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (z : Plane)
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) :
    ∃ j, Fin.append (L.param V) (planeCoordinates z) ∈ L.posDomain j := by
  obtain ⟨j, hj⟩ := L.covered V hV z hz
  refine ⟨j, hj, ?_, ?_⟩
  · rw [L.slot_clock V hV j z hz hj]
    exact P.positive_clock _ hz
  · rw [L.slot_state V hV j z hz hj]
    exact hu _ hz

/-- The logarithmic chart atlas of a literal chart presentation. -/
def logAtlas (hu : ∀ x ∈ P.region, 0 < (P.coordinate x).2) : LogChartAtlas P where
  sign := 1
  sign_cases := Or.inl rfl
  paramCount := L.paramCount
  param := L.param
  count := L.count
  domain := L.posDomain
  domain_open := L.posDomain_open
  clock := fun j x => Real.log (L.slot j (L.clockSlot j) x)
  state := fun j x => Real.log (L.slot j (L.stateSlot j) x)
  clock_analytic := fun j x hx =>
    (analyticAt_log hx.2.1).comp (L.slot_analytic j (L.clockSlot j) x hx.1)
  state_analytic := fun j x hx =>
    (analyticAt_log hx.2.2).comp (L.slot_analytic j (L.stateSlot j) x hx.1)
  identity := by
    intro V hV j z hz hd
    obtain ⟨h1, h2⟩ := L.identity V hV j z hz hd.1
    refine ⟨?_, ?_⟩
    · simp only [slot, h1, Rat.cast_one, one_mul]
    · simp only [slot, h2]
  covered := by
    intro V hV z hz
    obtain ⟨j, hj⟩ := L.covered V hV z hz
    obtain ⟨h1, h2⟩ := L.identity V hV j z hz hj
    refine ⟨j, hj, ?_, ?_⟩
    · simp only [slot, h1]
      exact P.positive_clock _ hz
    · simp only [slot, h2]
      exact hu _ hz

end LiteralChartPresentation

#print axioms LiteralChartPresentation.logAtlas
#print axioms LiteralChartPresentation.covered_pos

end Hilbert16.TerminalAnnuli
