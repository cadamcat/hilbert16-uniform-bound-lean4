import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
/-!
# Finite literal chart presentations of prepared scalar pieces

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
Source: 09-subdivision.tex:192–197,662–666,746–764; 11-counting.tex:304–338.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Hilbert16.Graphs
open scoped Topology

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

end LiteralChartPresentation

/-- A prepared scalar piece carries a finite literal chart atlas computing both
its clock and its state as finite call-free terminal expressions on open chart
domains covering the piece.
Source: 09-subdivision.tex:192–197,662–666,746–764; 11-counting.tex:304–338. -/
def ScalarIdentityPiece.HasLiteralChartAtlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) : Prop :=
  Nonempty (LiteralChartPresentation P)

/-- A finite analytic representation of the actual transformed state.
The encoded parameter depends only on the field; physical endpoints remain
independent inputs. Chart identities hold throughout their admitted physical
regions, and every point of the original piece is covered.
Source: 09-subdivision.tex:749–757; 11-counting.tex:315–338. -/
structure FiniteStateCoordinateAtlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) where
  parameterCount : ℕ
  parameter : PolynomialVectorField → Space parameterCount
  count : ℕ
  domain : Fin count → Set (Space (parameterCount + 2))
  domain_open : ∀ j, IsOpen (domain j)
  state : Fin count → Space (parameterCount + 2) → ℝ
  state_analytic : ∀ j, AnalyticOnNhd ℝ (state j) (domain j)
  identity : ∀ V, V.DegreeLE d → ∀ j z,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
    Fin.append (parameter V) (planeCoordinates z) ∈ domain j →
      state j (Fin.append (parameter V) (planeCoordinates z)) =
        (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2
  covered : ∀ V, V.DegreeLE d → ∀ z,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region →
      ∃ j, Fin.append (parameter V) (planeCoordinates z) ∈ domain j

/-- The residual state starts at zero and has identically zero displacement. -/
def zeroDisplacementKernel : ScalarKernel 0 where
  kind := .ordinary
  role := Fin.elim0
  domain := univ
  domain_open := isOpen_univ
  marginCount := 0
  margin := Fin.elim0
  margin_analytic := fun j => Fin.elim0 j
  margin_positive := fun _ _ j => Fin.elim0 j
  positive_margin_complete := fun _ _ _ _ _ => trivial
  stateDomain := univ
  stateDomain_open := isOpen_univ
  field := fun _ => 0
  field_analytic := analyticOnNhd_const
  input := fun _ => 0
  input_analytic := analyticOnNhd_const
  solution := fun _ _ => 0
  solution_initial := fun _ _ => rfl
  solution_room := fun _ _ _ _ => trivial
  solution_derivative := fun _ _ t _ => hasDerivAt_const t 0
  transfer := fun _ => 0
  transfer_identity := fun _ _ => rfl
  transfer_analytic := analyticOnNhd_const

def emptyArgumentGraph (n : ℕ) (U : Set (Space n)) (hU : IsOpen U) : RegularGraph n 0 where
  base := U
  base_open := hU
  branch := fun _ => 0
  branch_analytic := analyticOnNhd_const
  equation := fun _ => 0
  ambient := {x | firstBlockCLM n 0 x ∈ U}
  ambient_open := hU.preimage (firstBlockCLM n 0).continuous
  equation_analytic := analyticOnNhd_const
  tied := by
    intro x hx
    refine ⟨?_, rfl⟩
    change firstBlockCLM n 0 (Fin.append x 0) ∈ U
    have hfirst : firstBlockCLM n 0 (Fin.append x 0) = x := by
      ext j
      exact Fin.append_left x (0 : Space 0) j
    rwa [hfirst]
  regular := by
    intro x hx
    constructor
    · intro y z h
      exact Subsingleton.elim y z
    · intro z
      exact ⟨0, Subsingleton.elim _ _⟩
  unique := fun _ _ _ _ _ => Subsingleton.elim _ _

def stateAtlasLeftInput (r : ℕ) : Space (r + 4) →L[ℝ] Space (r + 2) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun j => ContinuousLinearMap.proj (Fin.castAdd 4 j))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd r (Fin.castAdd 2 j))))

def stateAtlasRightInput (r : ℕ) : Space (r + 4) →L[ℝ] Space (r + 2) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun j => ContinuousLinearMap.proj (Fin.castAdd 4 j))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd r (Fin.natAdd 2 j))))

def stateAtlasPairDomain {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) (i j : Fin C.count) :
    Set (Space (C.parameterCount + 4)) :=
  (stateAtlasLeftInput C.parameterCount) ⁻¹' C.domain i ∩
    (stateAtlasRightInput C.parameterCount) ⁻¹' C.domain j

theorem stateAtlasPairDomain_open {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) (i j : Fin C.count) :
    IsOpen (stateAtlasPairDomain C i j) :=
  ((C.domain_open i).preimage (stateAtlasLeftInput _).continuous).inter
    ((C.domain_open j).preimage (stateAtlasRightInput _).continuous)

def stateAtlasMismatch {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) (i j : Fin C.count)
    (x : Space (C.parameterCount + 4)) : ℝ :=
  C.state j (stateAtlasRightInput _ x) - C.state i (stateAtlasLeftInput _ x)

theorem stateAtlasMismatch_analytic {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) (i j : Fin C.count) :
    AnalyticOnNhd ℝ (stateAtlasMismatch C i j) (stateAtlasPairDomain C i j) := by
  intro x hx
  exact (AnalyticAt.comp (g := C.state j) (f := stateAtlasRightInput _)
    (C.state_analytic j _ hx.2) ((stateAtlasRightInput _).analyticAt x)).sub
    (AnalyticAt.comp (g := C.state i) (f := stateAtlasLeftInput _)
      (C.state_analytic i _ hx.1) ((stateAtlasLeftInput _).analyticAt x))

def stateAtlasPresentation {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) (i j : Fin C.count) :
    TerminalPresentation (C.parameterCount + 4) 0 where
  kernel := zeroDisplacementKernel
  arguments := emptyArgumentGraph _ (stateAtlasPairDomain C i j) (stateAtlasPairDomain_open C i j)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := stateAtlasMismatch C i j
  output_analytic := stateAtlasMismatch_analytic C i j
  physicalMismatch := stateAtlasMismatch C i j
  mismatch_analytic := stateAtlasMismatch_analytic C i j
  tied_identity := fun _ _ => (sub_zero _).symm

/-- Analytic state charts are accompanied by their actual finite literal
systems. These retain the full independent domain, every strict margin and
the output graph; analyticity of a chart alone does not supply this data.
Source: 11-counting.tex:315–434. -/
structure StateAtlasLiteralSystems {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} (C : FiniteStateCoordinateAtlas P) where
  system : ∀ i j, TerminalLetterSystem (stateAtlasPresentation C i j)

/-- A constant-state piece carries a finite analytic state-coordinate atlas
together with its literal endpoint expression systems.
Source: 09-subdivision.tex:749–757; 11-counting.tex:315–434. -/
def ScalarIdentityPiece.HasLiteralStateAtlas {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) : Prop :=
  ∃ C : FiniteStateCoordinateAtlas P, Nonempty (StateAtlasLiteralSystems C)

theorem ScalarIdentityPiece.HasLiteralStateAtlas.mono {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (hcoord : ∀ x ∈ Q.region, (Q.coordinate x).2 = (P.coordinate x).2)
    (h : P.HasLiteralStateAtlas) : Q.HasLiteralStateAtlas := by
  rcases h with ⟨C, ⟨S⟩⟩
  refine ⟨{
    parameterCount := C.parameterCount
    parameter := C.parameter
    count := C.count
    domain := C.domain
    domain_open := C.domain_open
    state := C.state
    state_analytic := C.state_analytic
    identity := fun V hV j z hz hdom =>
      (C.identity V hV j z (hsub hz) hdom).trans (hcoord _ hz).symm
    covered := fun V hV z hz => C.covered V hV z (hsub hz)
  }, ⟨{
    system := S.system
  }⟩⟩

theorem ScalarIdentityPiece.HasLiteralStateAtlas.of_empty {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (hempty : ∀ x, x ∉ P.region) : P.HasLiteralStateAtlas :=
  ⟨{
    parameterCount := 0
    parameter := fun _ => 0
    count := 0
    domain := Fin.elim0
    domain_open := fun j => Fin.elim0 j
    state := Fin.elim0
    state_analytic := fun j => Fin.elim0 j
    identity := fun _ _ j => Fin.elim0 j
    covered := fun _ _ _ hz => False.elim (hempty _ hz)
  }, ⟨{
    system := fun i => Fin.elim0 i
  }⟩⟩

/-! ## Internal regularity, lifting, and graph stage combinators -/

private theorem regularAt_eventually_analyticAt {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) :
    ∀ x, e.RegularAt x →
      (∀ᶠ y in 𝓝 x, e.RegularAt y) ∧ AnalyticAt ℝ e.eval x := by
  induction e with
  | constant c =>
      intro x _
      exact ⟨Eventually.of_forall fun _ => trivial, analyticAt_const⟩
  | coordinate j =>
      intro x _
      let coord : Space D →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hcoord : AnalyticAt ℝ (fun y : Space D => y j) x := by
        apply (coord.analyticAt x).congr
        filter_upwards [] with y
        simp [coord, ContinuousLinearMap.proj_apply]
      exact ⟨Eventually.of_forall fun _ => trivial,
        by simpa [TerminalExpression.eval] using hcoord⟩
  | primitive j word =>
      intro x hx
      let K := (P j).primitive.kernel
      let arg : Space D →L[ℝ] Space (P j).argumentCount :=
        ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj ((P j).slot l)
      have harg (y : Space D) : arg y = (P j).arguments y := by
        funext l
        rfl
      have hxarg : arg x ∈ K.domain := by
        rw [harg]
        exact hx
      have hdomain : IsOpen (arg ⁻¹' K.domain) := K.domain_open.preimage arg.continuous
      have hregularArg : ∀ᶠ y in 𝓝 x, arg y ∈ K.domain := hdomain.mem_nhds hxarg
      have hregular : ∀ᶠ y in 𝓝 x, (P j).arguments y ∈ K.domain := by
        filter_upwards [hregularArg] with y hy
        simpa [harg y] using hy
      have hjet : AnalyticOnNhd ℝ (independentJet word K.transfer) K.domain :=
        independentJet_analyticOnNhd K.domain_open word K.transfer K.transfer_analytic
      have hjetx := hjet (arg x) hxarg
      refine ⟨hregular, ?_⟩
      have hcomp := hjetx.comp (arg.analyticAt x)
      apply hcomp.congr
      filter_upwards [] with y
      simp [TerminalExpression.eval, harg, K]
  | affineExponential c a =>
      intro x _
      let linear : Space D →L[ℝ] ℝ :=
        ∑ j : Fin D, a j • (ContinuousLinearMap.proj j)
      have hlinear (y : Space D) : linear y = ∑ j, a j * y j := by
        simp [linear, smul_eq_mul]
      have harg : AnalyticAt ℝ (fun y : Space D => c + linear y) x :=
        analyticAt_const.add (linear.analyticAt x)
      refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
      have hcomp := analyticAt_rexp.comp harg
      apply hcomp.congr
      filter_upwards [] with y
      simp [TerminalExpression.eval, hlinear]
  | rationalPower j q =>
      intro x hx
      let coord : Space D →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have hpositive : ∀ᶠ t : ℝ in 𝓝 (x j), 0 < t := isOpen_Ioi.mem_nhds hx
      have hpowEq :
          (fun t : ℝ => Real.exp (Real.log t * (q : ℝ))) =ᶠ[𝓝 (x j)]
            (fun t => Real.rpow t (q : ℝ)) := by
        filter_upwards [hpositive] with t ht
        exact (Real.rpow_def_of_pos ht _).symm
      have hlog : AnalyticAt ℝ (fun t : ℝ => Real.log t) (x j) := analyticAt_log hx
      have hmul : AnalyticAt ℝ (fun t : ℝ => Real.log t * (q : ℝ)) (x j) :=
        hlog.mul analyticAt_const
      have hpow : AnalyticAt ℝ (fun t : ℝ => Real.rpow t (q : ℝ)) (x j) :=
        (analyticAt_rexp.comp hmul).congr hpowEq
      have hdomain : IsOpen {y : Space D | 0 < y j} :=
        isOpen_Ioi.preimage coord.continuous
      refine ⟨?_, ?_⟩
      · change {y : Space D | 0 < y j} ∈ 𝓝 x
        exact hdomain.mem_nhds hx
      · have hcoord : AnalyticAt ℝ (fun y : Space D => y j) x := by
          apply (coord.analyticAt x).congr
          filter_upwards [] with y
          simp [coord, ContinuousLinearMap.proj_apply]
        have hcomp : AnalyticAt ℝ
            (fun y : Space D => Real.rpow (y j) (q : ℝ)) x :=
          AnalyticAt.comp (g := fun t : ℝ => Real.rpow t (q : ℝ))
            (f := fun y : Space D => y j) hpow hcoord
        simpa [TerminalExpression.eval] using hcomp
  | add f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hg⟩ := hx
      obtain ⟨hef, haf⟩ := ihf x hf
      obtain ⟨heg, hag⟩ := ihg x hg
      refine ⟨?_, haf.add hag⟩
      filter_upwards [hef, heg] with y hyf hyg
      exact ⟨hyf, hyg⟩
  | mul f g ihf ihg =>
      intro x hx
      obtain ⟨hf, hg⟩ := hx
      obtain ⟨hef, haf⟩ := ihf x hf
      obtain ⟨heg, hag⟩ := ihg x hg
      refine ⟨?_, haf.mul hag⟩
      filter_upwards [hef, heg] with y hyf hyg
      exact ⟨hyf, hyg⟩
  | inv f ih =>
      intro x hx
      obtain ⟨hf, hne⟩ := hx
      obtain ⟨hef, haf⟩ := ih x hf
      refine ⟨?_, haf.inv hne⟩
      filter_upwards [hef, haf.continuousAt.eventually_ne hne] with y hy hny
      exact ⟨hy, hny⟩
  | analytic a op args ih =>
      intro x hx
      obtain ⟨hregularArgs, hball⟩ := hx
      let argsEval : Space D → Space a := fun y l => (args l).eval y
      have hargsAnalytic : AnalyticAt ℝ argsEval x :=
        AnalyticAt.pi fun l => (ih l x (hregularArgs l)).2
      have hargsRegular : ∀ᶠ y in 𝓝 x, ∀ l, (args l).RegularAt y :=
        Filter.eventually_all.2 fun l => (ih l x (hregularArgs l)).1
      have hballOpen : IsOpen (Metric.ball op.center op.radius) := Metric.isOpen_ball
      have hargsBall : ∀ᶠ y in 𝓝 x, argsEval y ∈ Metric.ball op.center op.radius :=
        hargsAnalytic.continuousAt.preimage_mem_nhds (hballOpen.mem_nhds hball)
      have hlarge : argsEval x ∈ Metric.ball op.center (2 * op.radius) := by
        apply Metric.mem_ball.mpr
        have hdist := Metric.mem_ball.mp hball
        nlinarith [op.radius_positive]
      refine ⟨?_, ?_⟩
      · filter_upwards [hargsRegular, hargsBall] with y hyreg hyball
        exact ⟨hyreg, hyball⟩
      · have hopen := op.analytic (argsEval x) hlarge
        have hcomp := hopen.comp hargsAnalytic
        apply hcomp.congr
        filter_upwards [] with y
        rfl

private theorem analyticAt_eval {D calls : ℕ} {P : Fin calls → PrimitiveCall D}
    (e : TerminalExpression P) {x : Space D} (h : e.RegularAt x) :
    AnalyticAt ℝ e.eval x :=
  (regularAt_eventually_analyticAt e x h).2

private def pushCoeff {D D' : ℕ} (f : Fin D → Fin D') (a : Space D) : Space D' :=
  fun i => ∑ j : Fin D, if f j = i then a j else 0

private theorem sum_pushCoeff {D D' : ℕ} (f : Fin D → Fin D') (a : Space D) (z : Space D') :
    ∑ i, pushCoeff f a i * z i = ∑ j, a j * z (f j) := by
  simp only [pushCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

private def liftFree {D D' : ℕ} (f : Fin D → Fin D') :
    LiteralExpression D → LiteralExpression D'
  | .constant c => .constant c
  | .coordinate j => .coordinate (f j)
  | .primitive j _ => Fin.elim0 j
  | .affineExponential c a => .affineExponential c (pushCoeff f a)
  | .rationalPower j q => .rationalPower (f j) q
  | .add e g => .add (liftFree f e) (liftFree f g)
  | .mul e g => .mul (liftFree f e) (liftFree f g)
  | .inv e => .inv (liftFree f e)
  | .analytic a op args => .analytic a op (fun k => liftFree f (args k))

private theorem liftFree_eval {D D' : ℕ} (f : Fin D → Fin D')
    (e : LiteralExpression D) (z : Space D') :
    (liftFree f e).eval z = e.eval (fun j => z (f j)) := by
  induction e with
  | constant c => rfl
  | coordinate j => rfl
  | primitive j _ => exact Fin.elim0 j
  | affineExponential c a =>
      simp only [liftFree, TerminalExpression.eval, sum_pushCoeff]
  | rationalPower j q => rfl
  | add e g he hg => simp only [liftFree, TerminalExpression.eval, he, hg]
  | mul e g he hg => simp only [liftFree, TerminalExpression.eval, he, hg]
  | inv e he => simp only [liftFree, TerminalExpression.eval, he]
  | analytic a op args ih =>
      simp only [liftFree, TerminalExpression.eval, ih]

private theorem liftFree_regularAt {D D' : ℕ} (f : Fin D → Fin D')
    (e : LiteralExpression D) (z : Space D') :
    (liftFree f e).RegularAt z ↔ e.RegularAt (fun j => z (f j)) := by
  induction e with
  | constant c => exact Iff.rfl
  | coordinate j => exact Iff.rfl
  | primitive j _ => exact Fin.elim0 j
  | affineExponential c a => exact Iff.rfl
  | rationalPower j q => exact Iff.rfl
  | add e g he hg => simp only [liftFree, TerminalExpression.RegularAt, he, hg]
  | mul e g he hg => simp only [liftFree, TerminalExpression.RegularAt, he, hg]
  | inv e he =>
      simp only [liftFree, TerminalExpression.RegularAt, he, liftFree_eval]
  | analytic a op args ih =>
      simp only [liftFree, TerminalExpression.RegularAt, ih, liftFree_eval]

private def blk1 (m n : ℕ) : Space (m + n) →L[ℝ] Space m := firstBlockCLM m n
private def blk2 (m n : ℕ) : Space (m + n) →L[ℝ] Space n := lastBlockCLM m n

@[simp] private theorem blk1_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk1 m n (Fin.append u v) = u := by
  funext i; simp [blk1, firstBlockCLM]

@[simp] private theorem blk2_append {m n : ℕ} (u : Space m) (v : Space n) :
    blk2 m n (Fin.append u v) = v := by
  funext i; simp [blk2, lastBlockCLM]

private theorem blk_append_eq {m n : ℕ} (y : Space (m + n)) :
    Fin.append (blk1 m n y) (blk2 m n y) = y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [blk1, blk2, firstBlockCLM, lastBlockCLM]

private def appendL (m k : ℕ) : (Space m × Space k) →L[ℝ] Space (m + k) :=
  ContinuousLinearMap.pi fun i => Fin.addCases
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Space m) (Space k)))
    (fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Space m) (Space k))) i

@[simp] private theorem appendL_apply {m k : ℕ} (u : Space m × Space k) :
    appendL m k u = Fin.append u.1 u.2 := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [appendL]

private def inR (n h : ℕ) : Space h →L[ℝ] Space (n + h) :=
  (appendL n h).comp (ContinuousLinearMap.inr ℝ (Space n) (Space h))

@[simp] private theorem inR_apply {n h : ℕ} (y : Space h) : inR n h y = Fin.append 0 y := by
  simp [inR]

private theorem append_eq_add_inR {n h : ℕ} (x : Space n) (y : Space h) :
    Fin.append x y = Fin.append x 0 + inR n h y := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem hasFDerivAt_append_right {n h : ℕ} (x : Space n) (y : Space h) :
    HasFDerivAt (fun y : Space h => Fin.append x y) (inR n h) y := by
  have : (fun y : Space h => Fin.append x y) = fun y => Fin.append x 0 + inR n h y :=
    funext fun y => append_eq_add_inR x y
  rw [this]
  exact (inR n h).hasFDerivAt.const_add _

private def pairL {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k) :
    Space n →L[ℝ] Space (m + k) :=
  (appendL m k).comp (A.prod B)

@[simp] private theorem pairL_apply {n m k : ℕ} (A : Space n →L[ℝ] Space m)
    (B : Space n →L[ℝ] Space k) (z : Space n) : pairL A B z = Fin.append (A z) (B z) := by
  simp [pairL]

private theorem pairL_castAdd {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k)
    (z : Space n) (s : Fin m) : pairL A B z (Fin.castAdd k s) = A z s := by
  simp [pairL_apply]

private theorem pairL_natAdd {n m k : ℕ} (A : Space n →L[ℝ] Space m) (B : Space n →L[ℝ] Space k)
    (z : Space n) (t : Fin k) : pairL A B z (Fin.natAdd m t) = B z t := by
  simp [pairL_apply]

private theorem append_injective {m k : ℕ} {a a' : Space m} {b b' : Space k}
    (h : Fin.append a b = Fin.append a' b') : a = a' ∧ b = b' := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := congrFun h (Fin.castAdd k i)
    simpa using this
  · have := congrFun h (Fin.natAdd m i)
    simpa using this

private theorem append_eq_zero {m k : ℕ} {a : Space m} {b : Space k} (h : Fin.append a b = 0) :
    a = 0 ∧ b = 0 := by
  have h0 : (0 : Space (m + k)) = Fin.append (0 : Space m) (0 : Space k) := by
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  rw [h0] at h
  exact append_injective h

private theorem bijective_of_injective_clm {k : ℕ} (T : Space k →L[ℝ] Space k)
    (h : Function.Injective T) : Function.Bijective T :=
  ⟨h, LinearMap.injective_iff_surjective.mp h⟩

private def pullIn {n n' h : ℕ} (π : Space n' →L[ℝ] Space n) : Space (n' + h) →L[ℝ] Space (n + h) :=
  pairL (π.comp (blk1 n' h)) (blk2 n' h)

@[simp] private theorem pullIn_append {n n' h : ℕ} (π : Space n' →L[ℝ] Space n) (x : Space n')
    (y : Space h) : pullIn π (Fin.append x y) = Fin.append (π x) y := by
  simp [pullIn]

private def rgPullback {n n' h : ℕ} (G : RegularGraph n h) (π : Space n' →L[ℝ] Space n) :
    RegularGraph n' h where
  base := π ⁻¹' G.base
  base_open := G.base_open.preimage π.continuous
  branch := fun x => G.branch (π x)
  branch_analytic := fun x hx => (G.branch_analytic _ hx).comp (π.analyticAt x)
  equation := fun z => G.equation (pullIn π z)
  ambient := pullIn π ⁻¹' G.ambient
  ambient_open := G.ambient_open.preimage (pullIn π).continuous
  equation_analytic := fun z hz => (G.equation_analytic _ hz).comp ((pullIn π).analyticAt z)
  tied := fun x hx => by
    refine ⟨?_, ?_⟩
    · show pullIn π (Fin.append x (G.branch (π x))) ∈ G.ambient
      rw [pullIn_append]
      exact (G.tied _ hx).1
    · show G.equation (pullIn π (Fin.append x (G.branch (π x)))) = 0
      rw [pullIn_append]
      exact (G.tied _ hx).2
  regular := fun x hx => by
    have e : (fun y => G.equation (pullIn π (Fin.append x y))) =
        fun y => G.equation (Fin.append (π x) y) := funext fun y => by rw [pullIn_append]
    show Function.Bijective (fderiv ℝ (fun y => G.equation (pullIn π (Fin.append x y)))
      (G.branch (π x)))
    rw [e]
    exact G.regular _ hx
  unique := fun x hx y hy hzero => by
    have hy' : Fin.append (π x) y ∈ G.ambient := by
      have := hy; simp only [mem_preimage, pullIn_append] at this; exact this
    have hz' : G.equation (Fin.append (π x) y) = 0 := by
      have := hzero; simp only [pullIn_append] at this; exact this
    exact G.unique _ hx y hy' hz'

private def prodIn1 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h1) :=
  pairL (blk1 n (h1 + h2)) ((blk1 h1 h2).comp (blk2 n (h1 + h2)))

private def prodIn2 (n h1 h2 : ℕ) : Space (n + (h1 + h2)) →L[ℝ] Space (n + h2) :=
  pairL (blk1 n (h1 + h2)) ((blk2 h1 h2).comp (blk2 n (h1 + h2)))

@[simp] private theorem prodIn1_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn1 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x y := by
  simp [prodIn1]

@[simp] private theorem prodIn2_append {n h1 h2 : ℕ} (x : Space n) (y : Space h1) (w : Space h2) :
    prodIn2 n h1 h2 (Fin.append x (Fin.append y w)) = Fin.append x w := by
  simp [prodIn2]

private theorem hasFDerivAt_slice {n h : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space (n + h) → E} {x : Space n} {y : Space h}
    (hF : AnalyticAt ℝ F (Fin.append x y)) :
    HasFDerivAt (fun y => F (Fin.append x y)) ((fderiv ℝ F (Fin.append x y)).comp (inR n h)) y :=
  hF.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_append_right x y)

private def rgProd {n h1 h2 : ℕ} (G1 : RegularGraph n h1) (G2 : RegularGraph n h2) :
    RegularGraph n (h1 + h2) where
  base := G1.base ∩ G2.base
  base_open := G1.base_open.inter G2.base_open
  branch := fun x => Fin.append (G1.branch x) (G2.branch x)
  branch_analytic := fun x hx => by
    have hp : AnalyticAt ℝ (fun y => (G1.branch y, G2.branch y)) x :=
      (G1.branch_analytic x hx.1).prod (G2.branch_analytic x hx.2)
    have h := AnalyticAt.comp (g := appendL h1 h2) (f := fun y => (G1.branch y, G2.branch y))
      ((appendL h1 h2).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  equation := fun z => Fin.append (G1.equation (prodIn1 n h1 h2 z))
    (G2.equation (prodIn2 n h1 h2 z))
  ambient := prodIn1 n h1 h2 ⁻¹' G1.ambient ∩ prodIn2 n h1 h2 ⁻¹' G2.ambient
  ambient_open := (G1.ambient_open.preimage (prodIn1 n h1 h2).continuous).inter
    (G2.ambient_open.preimage (prodIn2 n h1 h2).continuous)
  equation_analytic := fun z hz => by
    have hp : AnalyticAt ℝ (fun y => (G1.equation (prodIn1 n h1 h2 y),
        G2.equation (prodIn2 n h1 h2 y))) z :=
      ((G1.equation_analytic _ hz.1).comp ((prodIn1 n h1 h2).analyticAt z)).prod
        ((G2.equation_analytic _ hz.2).comp ((prodIn2 n h1 h2).analyticAt z))
    have h := AnalyticAt.comp (g := appendL h1 h2)
      (f := fun y => (G1.equation (prodIn1 n h1 h2 y), G2.equation (prodIn2 n h1 h2 y)))
      ((appendL h1 h2).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  tied := fun x hx => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show prodIn1 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))) ∈ G1.ambient
      rw [prodIn1_append]; exact (G1.tied x hx.1).1
    · show prodIn2 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))) ∈ G2.ambient
      rw [prodIn2_append]; exact (G2.tied x hx.2).1
    · show Fin.append (G1.equation (prodIn1 n h1 h2 (Fin.append x
        (Fin.append (G1.branch x) (G2.branch x)))))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x (Fin.append (G1.branch x) (G2.branch x))))) = 0
      rw [prodIn1_append, prodIn2_append, (G1.tied x hx.1).2, (G2.tied x hx.2).2]
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  regular := fun x hx => by
    set b1 := G1.branch x
    set b2 := G2.branch x
    have hd1 := hasFDerivAt_slice (G1.equation_analytic _ (G1.tied x hx.1).1)
    have hd2 := hasFDerivAt_slice (G2.equation_analytic _ (G2.tied x hx.2).1)
    set D1 := (fderiv ℝ G1.equation (Fin.append x b1)).comp (inR n h1)
    set D2 := (fderiv ℝ G2.equation (Fin.append x b2)).comp (inR n h2)
    have hD1 : D1 = fderiv ℝ (fun y => G1.equation (Fin.append x y)) b1 := hd1.fderiv.symm
    have hD2 : D2 = fderiv ℝ (fun y => G2.equation (Fin.append x y)) b2 := hd2.fderiv.symm
    have hb1 : Function.Bijective D1 := by rw [hD1]; exact G1.regular x hx.1
    have hb2 : Function.Bijective D2 := by rw [hD2]; exact G2.regular x hx.2
    have e : (fun v : Space (h1 + h2) => Fin.append
        (G1.equation (prodIn1 n h1 h2 (Fin.append x v)))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x v)))) =
        fun v => appendL h1 h2 ((fun y => G1.equation (Fin.append x y)) (blk1 h1 h2 v),
          (fun y => G2.equation (Fin.append x y)) (blk2 h1 h2 v)) := by
      funext v
      rw [appendL_apply]
      conv_lhs => rw [← blk_append_eq v, prodIn1_append, prodIn2_append]
    have hF : HasFDerivAt (fun v : Space (h1 + h2) => appendL h1 h2
        ((fun y => G1.equation (Fin.append x y)) (blk1 h1 h2 v),
          (fun y => G2.equation (Fin.append x y)) (blk2 h1 h2 v)))
        ((appendL h1 h2).comp ((D1.comp (blk1 h1 h2)).prod (D2.comp (blk2 h1 h2))))
        (Fin.append b1 b2) := by
      have hc1 : HasFDerivAt (fun v : Space (h1 + h2) => G1.equation (Fin.append x (blk1 h1 h2 v)))
          (D1.comp (blk1 h1 h2)) (Fin.append b1 b2) := by
        have hd1' : HasFDerivAt (fun y => G1.equation (Fin.append x y)) D1
            (blk1 h1 h2 (Fin.append b1 b2)) := by rw [blk1_append]; exact hd1
        exact hd1'.comp (Fin.append b1 b2) (blk1 h1 h2).hasFDerivAt
      have hc2 : HasFDerivAt (fun v : Space (h1 + h2) => G2.equation (Fin.append x (blk2 h1 h2 v)))
          (D2.comp (blk2 h1 h2)) (Fin.append b1 b2) := by
        have hd2' : HasFDerivAt (fun y => G2.equation (Fin.append x y)) D2
            (blk2 h1 h2 (Fin.append b1 b2)) := by rw [blk2_append]; exact hd2
        exact hd2'.comp (Fin.append b1 b2) (blk2 h1 h2).hasFDerivAt
      exact (appendL h1 h2).hasFDerivAt.comp _ (hc1.prodMk hc2)
    show Function.Bijective (fderiv ℝ (fun v : Space (h1 + h2) => Fin.append
        (G1.equation (prodIn1 n h1 h2 (Fin.append x v)))
        (G2.equation (prodIn2 n h1 h2 (Fin.append x v)))) (Fin.append b1 b2))
    rw [e, hF.fderiv]
    apply bijective_of_injective_clm
    intro u v huv
    have huv' : Fin.append (D1 (blk1 h1 h2 u)) (D2 (blk2 h1 h2 u)) =
        Fin.append (D1 (blk1 h1 h2 v)) (D2 (blk2 h1 h2 v)) := by
      simpa using huv
    obtain ⟨e1, e2⟩ := append_injective huv'
    rw [← blk_append_eq u, ← blk_append_eq v, hb1.1 e1, hb2.1 e2]
  unique := fun x hx v hv hzero => by
    rw [← blk_append_eq v] at hv hzero ⊢
    have hv1 : Fin.append x (blk1 h1 h2 v) ∈ G1.ambient := by
      have := hv.1; simpa using this
    have hv2 : Fin.append x (blk2 h1 h2 v) ∈ G2.ambient := by
      have := hv.2; simpa using this
    have hz : G1.equation (Fin.append x (blk1 h1 h2 v)) = 0 ∧
        G2.equation (Fin.append x (blk2 h1 h2 v)) = 0 := by
      have := hzero
      simp only [prodIn1_append, prodIn2_append] at this
      exact append_eq_zero this
    rw [G1.unique x hx.1 _ hv1 hz.1, G2.unique x hx.2 _ hv2 hz.2]

private def stageOld (n h m : ℕ) : Space (n + (h + m)) →L[ℝ] Space (n + h) :=
  prodIn1 n h m

private def stageNew (n h m : ℕ) : Space (n + (h + m)) →L[ℝ] Space m :=
  (blk2 h m).comp (blk2 n (h + m))

@[simp] private theorem stageOld_append {n h m : ℕ} (x : Space n) (y : Space h) (w : Space m) :
    stageOld n h m (Fin.append x (Fin.append y w)) = Fin.append x y :=
  prodIn1_append x y w

@[simp] private theorem stageNew_append {n h m : ℕ} (x : Space n) (y : Space h) (w : Space m) :
    stageNew n h m (Fin.append x (Fin.append y w)) = w := by
  simp [stageNew]

private theorem stageOld_apply {n h m : ℕ} (z : Space (n + (h + m))) (k : Fin (n + h)) :
    stageOld n h m z k = Fin.addCases
      (fun s : Fin n => z (Fin.castAdd (h + m) s))
      (fun w : Fin h => z (Fin.natAdd n (Fin.castAdd m w))) k := by
  induction k using Fin.addCases with
  | left s =>
    simp only [stageOld, prodIn1]
    rw [pairL_castAdd]
    simp [blk1, firstBlockCLM]
  | right w =>
    simp only [stageOld, prodIn1]
    rw [pairL_natAdd]
    simp [blk1, blk2, firstBlockCLM, lastBlockCLM]

private theorem stageNew_apply {n h m : ℕ} (z : Space (n + (h + m))) (i : Fin m) :
    stageNew n h m z i = z (Fin.natAdd n (Fin.natAdd h i)) := by
  simp [stageNew, blk2, lastBlockCLM]

private theorem graphPoint_analytic {n h : ℕ} (G : RegularGraph n h) {x : Space n} (hx : x ∈ G.base) :
    AnalyticAt ℝ (fun x => Fin.append x (G.branch x)) x := by
  have hp : AnalyticAt ℝ (fun y => (y, G.branch y)) x :=
    analyticAt_id.prod (G.branch_analytic x hx)
  have h := AnalyticAt.comp (g := appendL n h) (f := fun y => (y, G.branch y))
    ((appendL n h).analyticAt _) hp
  exact h.congr (Eventually.of_forall fun y => by simp)

/-- Add `1` explicit auxiliary coordinate `w = ψ (x, y)` on an open subset `U` of `Space (n + h)`
containing all graph points of `G.base`. -/
private def rgStageExplicit {n h : ℕ} (G : RegularGraph n h)
    {U : Set (Space (n + h))} (hU : IsOpen U)
    (hGU : ∀ x ∈ G.base, Fin.append x (G.branch x) ∈ U)
    {ψ : Space (n + h) → ℝ} (hψ : AnalyticOnNhd ℝ ψ U) :
    RegularGraph n (h + 1) where
  base := G.base
  base_open := G.base_open
  branch := fun x => Fin.append (G.branch x) (fun _ : Fin 1 => ψ (Fin.append x (G.branch x)))
  branch_analytic := fun x hx => by
    have hv : AnalyticAt ℝ (fun y : Space n => fun _ : Fin 1 => ψ (Fin.append y (G.branch y))) x :=
      AnalyticAt.pi fun _ =>
        AnalyticAt.comp (g := ψ) (f := fun y => Fin.append y (G.branch y))
          (hψ _ (hGU x hx)) (graphPoint_analytic G hx)
    have hp : AnalyticAt ℝ (fun y => (G.branch y, fun _ : Fin 1 => ψ (Fin.append y (G.branch y)))) x :=
      (G.branch_analytic x hx).prod hv
    have h := AnalyticAt.comp (g := appendL h 1)
      (f := fun y => (G.branch y, fun _ : Fin 1 => ψ (Fin.append y (G.branch y))))
      ((appendL h 1).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  equation := fun z => Fin.append (G.equation (stageOld n h 1 z))
    (fun k : Fin 1 => stageNew n h 1 z k - ψ (stageOld n h 1 z))
  ambient := stageOld n h 1 ⁻¹' (G.ambient ∩ U)
  ambient_open := (G.ambient_open.inter hU).preimage (stageOld n h 1).continuous
  equation_analytic := fun z hz => by
    have hr : AnalyticAt ℝ (fun z => fun k : Fin 1 => stageNew n h 1 z k -
        ψ (stageOld n h 1 z)) z := by
      apply AnalyticAt.pi
      intro k
      have h1 : AnalyticAt ℝ (fun z => stageNew n h 1 z k) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) k).comp
          (stageNew n h 1)).analyticAt z
      exact h1.sub (AnalyticAt.comp (g := ψ) (f := stageOld n h 1)
        (hψ _ hz.2) ((stageOld n h 1).analyticAt z))
    have hp : AnalyticAt ℝ (fun z => (G.equation (stageOld n h 1 z),
        fun k : Fin 1 => stageNew n h 1 z k - ψ (stageOld n h 1 z))) z :=
      ((G.equation_analytic _ hz.1).comp ((stageOld n h 1).analyticAt z)).prod hr
    have h := AnalyticAt.comp (g := appendL h 1) (f := fun z => (G.equation (stageOld n h 1 z),
        fun k : Fin 1 => stageNew n h 1 z k - ψ (stageOld n h 1 z)))
      ((appendL h 1).analyticAt _) hp
    exact h.congr (Eventually.of_forall fun y => by simp)
  tied := fun x hx => by
    refine ⟨?_, ?_⟩
    · show stageOld n h 1 (Fin.append x (Fin.append (G.branch x) _)) ∈ G.ambient ∩ U
      rw [stageOld_append]
      exact ⟨(G.tied x hx).1, hGU x hx⟩
    · show Fin.append (G.equation (stageOld n h 1 (Fin.append x (Fin.append (G.branch x) _))))
        (fun k : Fin 1 => stageNew n h 1 (Fin.append x (Fin.append (G.branch x) _)) k -
          ψ (stageOld n h 1 (Fin.append x (Fin.append (G.branch x) _)))) = 0
      simp only [stageOld_append, stageNew_append, (G.tied x hx).2, sub_self]
      ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  regular := fun x hx => by
    set b := G.branch x
    set w0 : Space 1 := fun _ => ψ (Fin.append x b)
    have hga : AnalyticAt ℝ G.equation (Fin.append x b) := G.equation_analytic _ (G.tied x hx).1
    have hdg := hasFDerivAt_slice hga
    set Dg := (fderiv ℝ G.equation (Fin.append x b)).comp (inR n h)
    have hDg : Function.Bijective Dg := by
      have : Dg = fderiv ℝ (fun y => G.equation (Fin.append x y)) b := hdg.fderiv.symm
      rw [this]; exact G.regular x hx
    have hdψ : HasFDerivAt (fun y => ψ (Fin.append x y))
        ((fderiv ℝ ψ (Fin.append x b)).comp (inR n h)) b :=
      hasFDerivAt_slice (hψ (Fin.append x b) (hGU x hx))
    set Dψ : Space h →L[ℝ] ℝ := (fderiv ℝ ψ (Fin.append x b)).comp (inR n h)
    set T2 : Space (h + 1) →L[ℝ] Space 1 := ContinuousLinearMap.pi fun k =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) k).comp (blk2 h 1)) -
        Dψ.comp (blk1 h 1)
    have hrows : HasFDerivAt (fun v : Space (h + 1) => fun k : Fin 1 =>
        blk2 h 1 v k - ψ (Fin.append x (blk1 h 1 v))) T2
        (Fin.append b w0) := by
      apply hasFDerivAt_pi'.mpr
      intro k
      have hp : HasFDerivAt (fun v : Space (h + 1) => blk2 h 1 v k)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) k).comp (blk2 h 1))
          (Fin.append b w0) :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) k).comp
          (blk2 h 1)).hasFDerivAt
      have h2 : HasFDerivAt (fun v : Space (h + 1) => ψ (Fin.append x (blk1 h 1 v)))
          (Dψ.comp (blk1 h 1)) (Fin.append b w0) := by
        have hk : HasFDerivAt (fun y => ψ (Fin.append x y)) Dψ
            (blk1 h 1 (Fin.append b w0)) := by rw [blk1_append]; exact hdψ
        exact hk.comp _ (blk1 h 1).hasFDerivAt
      refine (hp.sub h2).congr_fderiv ?_
      ext v
      simp [T2]
    have hg1 : HasFDerivAt (fun v : Space (h + 1) => G.equation (Fin.append x (blk1 h 1 v)))
        (Dg.comp (blk1 h 1)) (Fin.append b w0) := by
      have hk : HasFDerivAt (fun y => G.equation (Fin.append x y)) Dg
          (blk1 h 1 (Fin.append b w0)) := by rw [blk1_append]; exact hdg
      exact hk.comp _ (blk1 h 1).hasFDerivAt
    have hF : HasFDerivAt (fun v : Space (h + 1) => appendL h 1
        (G.equation (Fin.append x (blk1 h 1 v)),
          fun k : Fin 1 => blk2 h 1 v k - ψ (Fin.append x (blk1 h 1 v))))
        ((appendL h 1).comp ((Dg.comp (blk1 h 1)).prod T2)) (Fin.append b w0) :=
      (appendL h 1).hasFDerivAt.comp _ (hg1.prodMk hrows)
    have e : (fun v : Space (h + 1) => Fin.append (G.equation (stageOld n h 1 (Fin.append x v)))
        (fun k : Fin 1 => stageNew n h 1 (Fin.append x v) k -
          ψ (stageOld n h 1 (Fin.append x v)))) =
        fun v => appendL h 1 (G.equation (Fin.append x (blk1 h 1 v)),
          fun k : Fin 1 => blk2 h 1 v k - ψ (Fin.append x (blk1 h 1 v))) := by
      funext v
      rw [appendL_apply]
      conv_lhs => rw [← blk_append_eq v, stageOld_append, stageNew_append]
    show Function.Bijective (fderiv ℝ (fun v : Space (h + 1) =>
        Fin.append (G.equation (stageOld n h 1 (Fin.append x v)))
        (fun k : Fin 1 => stageNew n h 1 (Fin.append x v) k -
          ψ (stageOld n h 1 (Fin.append x v)))) (Fin.append b w0))
    rw [e, hF.fderiv]
    apply bijective_of_injective_clm
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu' : Fin.append (Dg (blk1 h 1 u)) (T2 u) = 0 := by simpa using hu
    obtain ⟨h1, h2⟩ := append_eq_zero hu'
    have hb1 : blk1 h 1 u = 0 := hDg.1 (by rw [h1, map_zero])
    have hb2 : blk2 h 1 u = 0 := by
      funext k
      have hk := congrFun h2 k
      simp only [T2, ContinuousLinearMap.pi_apply, sub_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        hb1, map_zero, sub_zero, Pi.zero_apply] at hk
      exact hk
    rw [← blk_append_eq u, hb1, hb2]
    ext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  unique := fun x hx v hv hzero => by
    rw [← blk_append_eq v] at hv hzero ⊢
    have hv' : Fin.append x (blk1 h 1 v) ∈ G.ambient ∩ U := by
      have := hv; simpa using this
    have hz := hzero
    simp only [stageOld_append, stageNew_append] at hz
    obtain ⟨h1, h2⟩ := append_eq_zero hz
    have hy : blk1 h 1 v = G.branch x := G.unique x hx _ hv'.1 h1
    have hw : blk2 h 1 v = fun _ : Fin 1 => ψ (Fin.append x (G.branch x)) := by
      funext k
      have hk := congrFun h2 k
      simp only [Pi.zero_apply, sub_eq_zero, hy] at hk
      exact hk
    rw [hy, hw]

/-! ## `HasLiteralChartAtlas.to_hasLiteralStateAtlas` -/

namespace LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L : LiteralChartPresentation P)

/-- Forget the clock slot of a literal chart presentation to obtain a finite
analytic state-coordinate atlas. -/
@[reducible] def toStateCoordinateAtlas : FiniteStateCoordinateAtlas P where
  parameterCount := L.paramCount
  parameter := L.param
  count := L.count
  domain j := (L.chart j).graph.base
  domain_open j := (L.chart j).graph.base_open
  state j := L.slot j (L.stateSlot j)
  state_analytic j := L.slot_analytic j (L.stateSlot j)
  identity V hV j z hz hdom := L.slot_state V hV j z hz hdom
  covered V hV z hz := L.covered V hV z hz

private def pairLeftIdx (p h1 h2 : ℕ) : Fin ((p + 2) + h1) → Fin (p + (4 + ((h1 + h2) + 1))) :=
  Fin.addCases
    (Fin.addCases
      (fun s : Fin p => Fin.castAdd (4 + ((h1 + h2) + 1)) s)
      (fun s : Fin 2 => Fin.natAdd p (Fin.castAdd ((h1 + h2) + 1) (Fin.castAdd 2 s))))
    (fun w : Fin h1 => Fin.natAdd p (Fin.natAdd 4 (Fin.castAdd 1 (Fin.castAdd h2 w))))

private def pairRightIdx (p h1 h2 : ℕ) : Fin ((p + 2) + h2) → Fin (p + (4 + ((h1 + h2) + 1))) :=
  Fin.addCases
    (Fin.addCases
      (fun s : Fin p => Fin.castAdd (4 + ((h1 + h2) + 1)) s)
      (fun s : Fin 2 => Fin.natAdd p (Fin.castAdd ((h1 + h2) + 1) (Fin.natAdd 2 s))))
    (fun w : Fin h2 => Fin.natAdd p (Fin.natAdd 4 (Fin.castAdd 1 (Fin.natAdd h1 w))))

private def pairLeftCLM (p h1 h2 : ℕ) :
    Space (p + (4 + ((h1 + h2) + 1))) →L[ℝ] Space ((p + 2) + h1) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (pairLeftIdx p h1 h2 k)

private def pairRightCLM (p h1 h2 : ℕ) :
    Space (p + (4 + ((h1 + h2) + 1))) →L[ℝ] Space ((p + 2) + h2) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (pairRightIdx p h1 h2 k)

private theorem pairLeftCLM_append {p h1 h2 : ℕ} (param : Space p) (ep : Space 4)
    (y1 : Space h1) (y2 : Space h2) (w : Space 1) :
    pairLeftCLM p h1 h2 (Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w))) =
      Fin.append (stateAtlasLeftInput p (Fin.append param ep)) y1 := by
  ext k
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) s
    · simp [pairLeftCLM, pairLeftIdx, stateAtlasLeftInput]
    · simp [pairLeftCLM, pairLeftIdx, stateAtlasLeftInput]
  · simp [pairLeftCLM, pairLeftIdx]

private theorem pairRightCLM_append {p h1 h2 : ℕ} (param : Space p) (ep : Space 4)
    (y1 : Space h1) (y2 : Space h2) (w : Space 1) :
    pairRightCLM p h1 h2 (Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w))) =
      Fin.append (stateAtlasRightInput p (Fin.append param ep)) y2 := by
  ext k
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k
  · refine Fin.addCases (fun u => ?_) (fun u => ?_) s
    · simp [pairRightCLM, pairRightIdx, stateAtlasRightInput]
    · simp [pairRightCLM, pairRightIdx, stateAtlasRightInput]
  · simp [pairRightCLM, pairRightIdx]

/-- Every pair of literal charts induces a `TerminalLetterSystem` for the
constant-state endpoint mismatch presentation. -/
def toStateAtlasSystem (i j : Fin L.count) :
    TerminalLetterSystem (stateAtlasPresentation L.toStateCoordinateAtlas i j) := by
  let p := L.paramCount
  let h1 := L.aux i
  let h2 := L.aux j
  let G1 : RegularGraph (p + 4) h1 := rgPullback (L.chart i).graph (stateAtlasLeftInput p)
  let G2 : RegularGraph (p + 4) h2 := rgPullback (L.chart j).graph (stateAtlasRightInput p)
  let G12 : RegularGraph (p + 4) (h1 + h2) := rgProd G1 G2
  let leftIdxG : Fin ((p + 4) + (h1 + h2)) :=
    Fin.natAdd (p + 4) (Fin.castAdd h2 (L.stateSlot i))
  let rightIdxG : Fin ((p + 4) + (h1 + h2)) :=
    Fin.natAdd (p + 4) (Fin.natAdd h1 (L.stateSlot j))
  let ψ : Space ((p + 4) + (h1 + h2)) → ℝ := fun z => z rightIdxG - z leftIdxG
  have hψ : AnalyticOnNhd ℝ ψ univ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((p + 4) + (h1 + h2)) => ℝ) rightIdxG) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((p + 4) + (h1 + h2)) => ℝ) leftIdxG)).analyticOnNhd univ
  let G : RegularGraph (p + 4) ((h1 + h2) + 1) :=
    rgStageExplicit G12 isOpen_univ (fun _ _ => trivial) hψ
  let outSlot : Fin ((h1 + h2) + 1) := Fin.natAdd (h1 + h2) 0
  let π1 := pairLeftCLM p h1 h2
  let π2 := pairRightCLM p h1 h2
  let dom : Set (Space (p + (4 + ((h1 + h2) + 1)))) :=
    {z | π1 z ∈ (L.chart i).system.domain ∧ π2 z ∈ (L.chart j).system.domain}
  have hdom_open : IsOpen dom :=
    ((L.chart i).system.domain_open.preimage π1.continuous).inter
      ((L.chart j).system.domain_open.preimage π2.continuous)
  let outIdx : Fin (p + (4 + ((h1 + h2) + 1))) :=
    Fin.natAdd p (Fin.natAdd 4 (Fin.natAdd (h1 + h2) 0))
  let leftStateSysIdx : Fin (p + (4 + ((h1 + h2) + 1))) :=
    Fin.natAdd p (Fin.natAdd 4 (Fin.castAdd 1 (Fin.castAdd h2 (L.stateSlot i))))
  let rightStateSysIdx : Fin (p + (4 + ((h1 + h2) + 1))) :=
    Fin.natAdd p (Fin.natAdd 4 (Fin.castAdd 1 (Fin.natAdd h1 (L.stateSlot j))))
  let stageEqExpr : LiteralExpression (p + (4 + ((h1 + h2) + 1))) :=
    .add (.coordinate outIdx)
      (.mul (.constant (-1))
        (.add (.coordinate rightStateSysIdx)
          (.mul (.constant (-1)) (.coordinate leftStateSysIdx))))
  let eqExpr : Fin (1 + ((h1 + h2) + 1)) → LiteralExpression (p + (4 + ((h1 + h2) + 1))) :=
    Fin.addCases
      (fun _ : Fin 1 => .coordinate outIdx)
      (Fin.addCases
        (Fin.addCases
          (fun k : Fin h1 => liftFree (pairLeftIdx p h1 h2) ((L.chart i).equation k))
          (fun k : Fin h2 => liftFree (pairRightIdx p h1 h2) ((L.chart j).equation k)))
        (fun _ : Fin 1 => stageEqExpr))
  let marginExpr : Fin ((L.chart i).system.marginCount + (L.chart j).system.marginCount) →
      LiteralExpression (p + (4 + ((h1 + h2) + 1))) :=
    Fin.addCases
      (fun k => liftFree (pairLeftIdx p h1 h2) ((L.chart i).margin k))
      (fun k => liftFree (pairRightIdx p h1 h2) ((L.chart j).margin k))
  have heq_reg : ∀ z ∈ dom, ∀ k, (eqExpr k).RegularAt z := by
    intro z hz k
    induction k using Fin.addCases with
    | left s =>
      simp only [eqExpr, Fin.addCases_left]
      exact trivial
    | right k1 =>
      induction k1 using Fin.addCases with
      | left k2 =>
        induction k2 using Fin.addCases with
        | left s =>
          simp only [eqExpr, Fin.addCases_right, Fin.addCases_left, liftFree_regularAt]
          exact (L.chart i).equation_regular (π1 z) hz.1 s
        | right s =>
          simp only [eqExpr, Fin.addCases_right, Fin.addCases_left, liftFree_regularAt]
          exact (L.chart j).equation_regular (π2 z) hz.2 s
      | right s =>
        simp only [eqExpr, Fin.addCases_right]
        exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  have hmargin_reg : ∀ z ∈ dom, ∀ k, (marginExpr k).RegularAt z := by
    intro z hz k
    induction k using Fin.addCases with
    | left s =>
      simp only [marginExpr, Fin.addCases_left, liftFree_regularAt]
      exact (L.chart i).margin_regular (π1 z) hz.1 s
    | right s =>
      simp only [marginExpr, Fin.addCases_right, liftFree_regularAt]
      exact (L.chart j).margin_regular (π2 z) hz.2 s
  have hmargin_pos : ∀ z ∈ dom, ∀ k, 0 < (marginExpr k).eval z := by
    intro z hz k
    induction k using Fin.addCases with
    | left s =>
      simp only [marginExpr, Fin.addCases_left, liftFree_eval]
      change 0 < ((L.chart i).margin s).eval (π1 z)
      rw [← (L.chart i).margin_identity (π1 z) hz.1 s]
      exact (L.chart i).system.margin_positive (π1 z) hz.1 s
    | right s =>
      simp only [marginExpr, Fin.addCases_right, liftFree_eval]
      change 0 < ((L.chart j).margin s).eval (π2 z)
      rw [← (L.chart j).margin_identity (π2 z) hz.2 s]
      exact (L.chart j).system.margin_positive (π2 z) hz.2 s
  have hcomplete : ∀ (z : ℕ → Space (p + (4 + ((h1 + h2) + 1))))
      (b : Space (p + (4 + ((h1 + h2) + 1)))),
      (∀ k, z k ∈ dom) → Tendsto z atTop (𝓝 b) →
      (∀ m, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ (marginExpr m).eval (z k)) → b ∈ dom := by
    intro z b hz hlim hm
    refine ⟨?_, ?_⟩
    · refine (L.chart i).system.positive_margin_complete (fun k => π1 (z k)) (π1 b)
        (fun k => (hz k).1) ((π1.continuous.tendsto b).comp hlim) fun s => ?_
      obtain ⟨c, hc, hck⟩ := hm (Fin.castAdd _ s)
      refine ⟨c, hc, fun k => ?_⟩
      have hk := hck k
      simp only [marginExpr, Fin.addCases_left, liftFree_eval] at hk
      rwa [(L.chart i).margin_identity (π1 (z k)) (hz k).1 s]
    · refine (L.chart j).system.positive_margin_complete (fun k => π2 (z k)) (π2 b)
        (fun k => (hz k).2) ((π2.continuous.tendsto b).comp hlim) fun s => ?_
      obtain ⟨c, hc, hck⟩ := hm (Fin.natAdd _ s)
      refine ⟨c, hc, fun k => ?_⟩
      have hk := hck k
      simp only [marginExpr, Fin.addCases_right, liftFree_eval] at hk
      rwa [(L.chart j).margin_identity (π2 (z k)) (hz k).2 s]
  let sys : OpenSystem p (4 + ((h1 + h2) + 1)) (1 + ((h1 + h2) + 1)) := {
    domain := dom
    domain_open := hdom_open
    equation := fun z k => (eqExpr k).eval z
    equation_analytic := fun z hz => AnalyticAt.pi fun k => analyticAt_eval (eqExpr k) (heq_reg z hz k)
    marginCount := (L.chart i).system.marginCount + (L.chart j).system.marginCount
    margin := fun k z => (marginExpr k).eval z
    margin_analytic := fun k z hz => analyticAt_eval (marginExpr k) (hmargin_reg z hz k)
    margin_positive := hmargin_pos
    positive_margin_complete := hcomplete
  }
  refine {
    auxiliary := (h1 + h2) + 1
    graph := G
    base := rfl
    argumentSlot := ⟨Fin.elim0, fun a => Fin.elim0 a⟩
    outputSlot := outSlot
    argument_identity := fun _ _ => funext fun a => Fin.elim0 a
    output_identity := fun x _ => by
      simp [G, rgStageExplicit, outSlot, G12, rgProd, G1, G2, rgPullback,
        ψ, rightIdxG, leftIdxG, stateAtlasPresentation, stateAtlasMismatch,
        toStateCoordinateAtlas, slot, p]
    system := sys
    terminal := {
      callCount := 0
      call := noCalls _
      equation := eqExpr
      margin := marginExpr
      equation_identity := fun _ _ => rfl
      margin_identity := fun _ _ _ => rfl
      equation_regular := heq_reg
      margin_regular := hmargin_reg
    }
    domain_graph := fun param ep extra hz => by
      rw [← blk_append_eq extra, ← blk_append_eq (blk1 (h1 + h2) 1 extra)] at hz ⊢
      set y1 := blk1 h1 h2 (blk1 (h1 + h2) 1 extra)
      set y2 := blk2 h1 h2 (blk1 (h1 + h2) 1 extra)
      set w := blk2 (h1 + h2) 1 extra
      have hz1 : Fin.append (stateAtlasLeftInput p (Fin.append param ep)) y1 ∈
          (L.chart i).graph.ambient := by
        apply (L.chart i).domain_graph
        have h1 := hz.1
        dsimp only [π1] at h1
        rwa [pairLeftCLM_append param ep y1 y2 w] at h1
      have hz2 : Fin.append (stateAtlasRightInput p (Fin.append param ep)) y2 ∈
          (L.chart j).graph.ambient := by
        apply (L.chart j).domain_graph
        have h2 := hz.2
        dsimp only [π2] at h2
        rwa [pairRightCLM_append param ep y1 y2 w] at h2
      show stageOld (p + 4) (h1 + h2) 1
          (Fin.append (Fin.append param ep) (Fin.append (Fin.append y1 y2) w)) ∈
        G12.ambient ∩ univ
      rw [stageOld_append]
      refine ⟨⟨?_, ?_⟩, trivial⟩
      · show pullIn (stateAtlasLeftInput p)
            (prodIn1 (p + 4) h1 h2 (Fin.append (Fin.append param ep) (Fin.append y1 y2))) ∈
          (L.chart i).graph.ambient
        rw [prodIn1_append, pullIn_append]
        exact hz1
      · show pullIn (stateAtlasRightInput p)
            (prodIn2 (p + 4) h1 h2 (Fin.append (Fin.append param ep) (Fin.append y1 y2))) ∈
          (L.chart j).graph.ambient
        rw [prodIn2_append, pullIn_append]
        exact hz2
    kernel_admissible := fun _ _ _ _ => trivial
    graph_points := fun param ep hx => by
      let x := Fin.append param ep
      let y1 := (L.chart i).graph.branch (stateAtlasLeftInput p x)
      let y2 := (L.chart j).graph.branch (stateAtlasRightInput p x)
      let w : Space 1 := fun _ => ψ (Fin.append x (Fin.append y1 y2))
      change Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w)) ∈ dom
      refine ⟨?_, ?_⟩
      · show pairLeftCLM p h1 h2
            (Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w))) ∈
          (L.chart i).system.domain
        rw [pairLeftCLM_append]
        exact (L.chart i).graph_points _ hx.1
      · show pairRightCLM p h1 h2
            (Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w))) ∈
          (L.chart j).system.domain
        rw [pairRightCLM_append]
        exact (L.chart j).graph_points _ hx.2
    equations := fun param ep extra hz => by
      rw [← blk_append_eq extra, ← blk_append_eq (blk1 (h1 + h2) 1 extra)] at hz ⊢
      set y1 := blk1 h1 h2 (blk1 (h1 + h2) 1 extra)
      set y2 := blk2 h1 h2 (blk1 (h1 + h2) 1 extra)
      set w := blk2 (h1 + h2) 1 extra
      set z : Space (p + (4 + ((h1 + h2) + 1))) :=
        Fin.append param (Fin.append ep (Fin.append (Fin.append y1 y2) w))
      have hπ1 : π1 z = Fin.append (stateAtlasLeftInput p (Fin.append param ep)) y1 :=
        pairLeftCLM_append param ep y1 y2 w
      have hπ2 : π2 z = Fin.append (stateAtlasRightInput p (Fin.append param ep)) y2 :=
        pairRightCLM_append param ep y1 y2 w
      ext k
      induction k using Fin.addCases with
      | left s =>
        have hs : s = 0 := Subsingleton.elim s 0
        subst hs
        simp [sys, eqExpr, outIdx, outSlot, z, p, stateAtlasPresentation, zeroDisplacementKernel,
          TerminalExpression.eval]
      | right k1 =>
        induction k1 using Fin.addCases with
        | left k2 =>
          induction k2 using Fin.addCases with
          | left s =>
            simp only [sys, eqExpr, Fin.addCases_right, Fin.addCases_left,
              Fin.append_right, liftFree_eval]
            change ((L.chart i).equation s).eval (π1 z) = _
            have heq1 := congrFun (((L.chart i).equation_identity (π1 z) hz.1).symm.trans
              ((L.chart i).equations (π1 z) hz.1)) s
            rw [heq1, hπ1]
            simp [G, rgStageExplicit, G12, rgProd, G1, rgPullback, p]
          | right s =>
            simp only [sys, eqExpr, Fin.addCases_right, Fin.addCases_left,
              Fin.append_right, liftFree_eval]
            change ((L.chart j).equation s).eval (π2 z) = _
            have heq2 := congrFun (((L.chart j).equation_identity (π2 z) hz.2).symm.trans
              ((L.chart j).equations (π2 z) hz.2)) s
            rw [heq2, hπ2]
            simp [G, rgStageExplicit, G12, rgProd, G2, rgPullback, p]
        | right s =>
          have hs : s = 0 := Subsingleton.elim s 0
          subst hs
          simp only [sys, eqExpr, Fin.addCases_right, Fin.append_right, stageEqExpr,
            TerminalExpression.eval, G, rgStageExplicit,
            stageOld_append, stageNew_append,
            ψ, rightIdxG, leftIdxG, z, p, outIdx, rightStateSysIdx, leftStateSysIdx, Fin.append_left]
          ring
  }

/-- Every literal chart presentation induces the literal state-coordinate
systems of `toStateCoordinateAtlas`. -/
def toStateAtlasLiteralSystems : StateAtlasLiteralSystems L.toStateCoordinateAtlas where
  system i j := L.toStateAtlasSystem i j

end LiteralChartPresentation

/-- Every piece with a literal chart atlas also has a literal state atlas. -/
theorem ScalarIdentityPiece.HasLiteralChartAtlas.to_hasLiteralStateAtlas
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (h : P.HasLiteralChartAtlas) : P.HasLiteralStateAtlas := by
  rcases h with ⟨L⟩
  exact ⟨L.toStateCoordinateAtlas, ⟨L.toStateAtlasLiteralSystems⟩⟩

/-! ## Modular `LiteralGraph` combinators -/

namespace LiteralGraph

/-- The empty literal graph on `univ` with `0` auxiliary coordinates. -/
def empty (n : ℕ) : LiteralGraph n 0 where
  graph := emptyArgumentGraph n univ isOpen_univ
  system := {
    domain := univ
    domain_open := isOpen_univ
    equation := fun _ => 0
    equation_analytic := analyticOnNhd_const
    marginCount := 0
    margin := Fin.elim0
    margin_analytic := fun j => Fin.elim0 j
    margin_positive := fun _ _ j => Fin.elim0 j
    positive_margin_complete := fun _ _ _ _ _ => trivial
  }
  equation := Fin.elim0
  margin := Fin.elim0
  equation_identity := fun _ _ => funext fun j => Fin.elim0 j
  margin_identity := fun _ _ j => Fin.elim0 j
  equation_regular := fun _ _ j => Fin.elim0 j
  margin_regular := fun _ _ j => Fin.elim0 j
  domain_graph := fun _ _ => trivial
  graph_points := fun _ _ => trivial
  equations := fun _ _ => rfl

/-- Pull back a literal graph along a base coordinate map `ι : Fin n → Fin n'`. -/
def pullback {n n' h : ℕ} (G : LiteralGraph n h) (ι : Fin n → Fin n') : LiteralGraph n' h := by
  let π : Space n' →L[ℝ] Space n :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ι j)
  let ιExt : Fin (n + h) → Fin (n' + h) :=
    Fin.addCases (fun j => Fin.castAdd h (ι j)) (Fin.natAdd n')
  have hpull (z : Space (n' + h)) : pullIn π z = fun k => z (ιExt k) := by
    ext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
      simp [pullIn, π, ιExt, blk1, blk2, firstBlockCLM, lastBlockCLM]
  refine {
    graph := rgPullback G.graph π
    system := {
      domain := pullIn π ⁻¹' G.system.domain
      domain_open := G.system.domain_open.preimage (pullIn π).continuous
      equation := fun z => G.system.equation (pullIn π z)
      equation_analytic := fun z hz => (G.system.equation_analytic _ hz).comp ((pullIn π).analyticAt z)
      marginCount := G.system.marginCount
      margin := fun j z => G.system.margin j (pullIn π z)
      margin_analytic := fun j z hz => (G.system.margin_analytic j _ hz).comp ((pullIn π).analyticAt z)
      margin_positive := fun z hz j => G.system.margin_positive _ hz j
      positive_margin_complete := fun z b hz hlim hm =>
        G.system.positive_margin_complete (fun k => pullIn π (z k)) (pullIn π b) hz
          (((pullIn π).continuous.tendsto b).comp hlim) hm
    }
    equation := fun j => liftFree ιExt (G.equation j)
    margin := fun j => liftFree ιExt (G.margin j)
    equation_identity := fun z hz => by
      ext j
      rw [congrFun (G.equation_identity (pullIn π z) hz) j, liftFree_eval, hpull]
    margin_identity := fun z hz j => by
      rw [G.margin_identity (pullIn π z) hz j, liftFree_eval, hpull]
    equation_regular := fun z hz j => by
      rw [liftFree_regularAt, ← hpull]
      exact G.equation_regular (pullIn π z) hz j
    margin_regular := fun z hz j => by
      rw [liftFree_regularAt, ← hpull]
      exact G.margin_regular (pullIn π z) hz j
    domain_graph := fun z hz => G.domain_graph (pullIn π z) hz
    graph_points := fun x hx => by
      change pullIn π (Fin.append x (G.graph.branch (π x))) ∈ G.system.domain
      rw [pullIn_append]
      exact G.graph_points (π x) hx
    equations := fun z hz => G.equations (pullIn π z) hz
  }

@[simp] theorem pullback_base {n n' h : ℕ} (G : LiteralGraph n h) (ι : Fin n → Fin n')
    (x : Space n') :
    x ∈ (G.pullback ι).graph.base ↔ (fun j => x (ι j)) ∈ G.graph.base := Iff.rfl

@[simp] theorem pullback_branch {n n' h : ℕ} (G : LiteralGraph n h) (ι : Fin n → Fin n')
    (x : Space n') :
    (G.pullback ι).graph.branch x = G.graph.branch (fun j => x (ι j)) := rfl

@[simp] theorem pullback_branch_apply {n n' h : ℕ} (G : LiteralGraph n h) (ι : Fin n → Fin n')
    (x : Space n') (s : Fin h) :
    (G.pullback ι).graph.branch x s = G.graph.branch (fun j => x (ι j)) s := rfl

@[simp] theorem pullback_domain {n n' h : ℕ} (G : LiteralGraph n h) (ι : Fin n → Fin n')
    (z : Space (n' + h)) :
    z ∈ (G.pullback ι).system.domain ↔
      Fin.append (fun j => z (Fin.castAdd h (ι j))) (fun j => z (Fin.natAdd n' j)) ∈
        G.system.domain := by
  change pullIn _ z ∈ G.system.domain ↔ _
  have h : pullIn (ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (ι j)) z =
      Fin.append (fun j => z (Fin.castAdd h (ι j))) (fun j => z (Fin.natAdd n' j)) := by
    ext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
      simp [pullIn, blk1, blk2, firstBlockCLM, lastBlockCLM]
  rw [h]

/-- Restrict a literal graph by adjoining `T` positive literal margins that are
regular on `G.system.domain`. -/
def restrictMargin {n h T : ℕ} (G : LiteralGraph n h)
    (tailMargin : Fin T → LiteralExpression (n + h))
    (htail_reg : ∀ z ∈ G.system.domain, ∀ t, (tailMargin t).RegularAt z) :
    LiteralGraph n h := by
  let U : Set (Space (n + h)) :=
    {z | z ∈ G.system.domain ∧ ∀ t : Fin T, 0 < (tailMargin t).eval z}
  have hU : IsOpen U := by
    have ht_open : ∀ t : Fin T, IsOpen (G.system.domain ∩ (tailMargin t).eval ⁻¹' Ioi 0) := by
      intro t
      have hcont : ContinuousOn (tailMargin t).eval G.system.domain := fun z hz =>
        (analyticAt_eval (tailMargin t) (htail_reg z hz t)).continuousAt.continuousWithinAt
      exact hcont.isOpen_inter_preimage G.system.domain_open isOpen_Ioi
    have e : U = G.system.domain ∩ ⋂ t : Fin T, (G.system.domain ∩ (tailMargin t).eval ⁻¹' Ioi 0) := by
      ext z
      simp only [U, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun t => ⟨h1, h2 t⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun t => (h2 t).2⟩⟩
    rw [e]
    exact G.system.domain_open.inter (isOpen_iInter_of_finite ht_open)
  let V : Set (Space n) := {x | x ∈ G.graph.base ∧ Fin.append x (G.graph.branch x) ∈ U}
  have hV : IsOpen V := by
    have hg : ContinuousOn (fun x => Fin.append x (G.graph.branch x)) G.graph.base := fun x hx =>
      (graphPoint_analytic G.graph hx).continuousAt.continuousWithinAt
    exact hg.isOpen_inter_preimage G.graph.base_open hU
  let marginExpr : Fin (G.system.marginCount + T) → LiteralExpression (n + h) :=
    Fin.addCases G.margin tailMargin
  have hmargin_reg : ∀ z ∈ U, ∀ k, (marginExpr k).RegularAt z := by
    intro z hz k
    refine Fin.addCases (fun s => ?_) (fun t => ?_) k
    · simp only [marginExpr, Fin.addCases_left]
      exact G.margin_regular z hz.1 s
    · simp only [marginExpr, Fin.addCases_right]
      exact htail_reg z hz.1 t
  have hmargin_pos : ∀ z ∈ U, ∀ k, 0 < (marginExpr k).eval z := by
    intro z hz k
    refine Fin.addCases (fun s => ?_) (fun t => ?_) k
    · simp only [marginExpr, Fin.addCases_left, ← G.margin_identity z hz.1 s]
      exact G.system.margin_positive z hz.1 s
    · simp only [marginExpr, Fin.addCases_right]
      exact hz.2 t
  have hcomplete : ∀ (z : ℕ → Space (n + h)) (b : Space (n + h)),
      (∀ k, z k ∈ U) → Tendsto z atTop (𝓝 b) →
      (∀ m, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ (marginExpr m).eval (z k)) → b ∈ U := by
    intro z b hz hlim hm
    have hb1 : b ∈ G.system.domain := by
      refine G.system.positive_margin_complete z b (fun k => (hz k).1) hlim fun s => ?_
      obtain ⟨c, hc, hck⟩ := hm (Fin.castAdd T s)
      refine ⟨c, hc, fun k => ?_⟩
      have hk := hck k
      simp only [marginExpr, Fin.addCases_left] at hk
      rwa [G.margin_identity (z k) (hz k).1 s]
    refine ⟨hb1, fun t => ?_⟩
    obtain ⟨c, hc, hck⟩ := hm (Fin.natAdd G.system.marginCount t)
    have hck' : ∀ k, c ≤ (tailMargin t).eval (z k) := fun k => by
      have hk := hck k
      simpa only [marginExpr, Fin.addCases_right] using hk
    have hcont : ContinuousAt (tailMargin t).eval b :=
      (analyticAt_eval (tailMargin t) (htail_reg b hb1 t)).continuousAt
    exact lt_of_lt_of_le hc (ge_of_tendsto (hcont.tendsto.comp hlim) (Eventually.of_forall hck'))
  refine {
    graph := {
      base := V
      base_open := hV
      branch := G.graph.branch
      branch_analytic := G.graph.branch_analytic.mono (fun _ hx => hx.1)
      equation := G.graph.equation
      ambient := G.graph.ambient
      ambient_open := G.graph.ambient_open
      equation_analytic := G.graph.equation_analytic
      tied := fun x hx => G.graph.tied x hx.1
      regular := fun x hx => G.graph.regular x hx.1
      unique := fun x hx => G.graph.unique x hx.1
    }
    system := {
      domain := U
      domain_open := hU
      equation := G.system.equation
      equation_analytic := G.system.equation_analytic.mono (fun _ hz => hz.1)
      marginCount := G.system.marginCount + T
      margin := fun k z => (marginExpr k).eval z
      margin_analytic := fun k z hz => analyticAt_eval (marginExpr k) (hmargin_reg z hz k)
      margin_positive := hmargin_pos
      positive_margin_complete := hcomplete
    }
    equation := G.equation
    margin := marginExpr
    equation_identity := fun z hz => G.equation_identity z hz.1
    margin_identity := fun _ _ _ => rfl
    equation_regular := fun z hz => G.equation_regular z hz.1
    margin_regular := hmargin_reg
    domain_graph := fun z hz => G.domain_graph z hz.1
    graph_points := fun _ hx => hx.2
    equations := fun z hz => G.equations z hz.1
  }

@[simp] theorem restrictMargin_base {n h T : ℕ} (G : LiteralGraph n h)
    (tailMargin : Fin T → LiteralExpression (n + h))
    (htail_reg : ∀ z ∈ G.system.domain, ∀ t, (tailMargin t).RegularAt z) (x : Space n) :
    x ∈ (G.restrictMargin tailMargin htail_reg).graph.base ↔
      x ∈ G.graph.base ∧ ∀ t, 0 < (tailMargin t).eval (Fin.append x (G.graph.branch x)) := by
  change (x ∈ G.graph.base ∧ Fin.append x (G.graph.branch x) ∈ G.system.domain ∧ _) ↔ _
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, G.graph_points x h1, h3⟩⟩

@[simp] theorem restrictMargin_branch {n h T : ℕ} (G : LiteralGraph n h)
    (tailMargin : Fin T → LiteralExpression (n + h))
    (htail_reg : ∀ z ∈ G.system.domain, ∀ t, (tailMargin t).RegularAt z) :
    (G.restrictMargin tailMargin htail_reg).graph.branch = G.graph.branch := rfl

@[simp] theorem restrictMargin_branch_apply {n h T : ℕ} (G : LiteralGraph n h)
    (tailMargin : Fin T → LiteralExpression (n + h))
    (htail_reg : ∀ z ∈ G.system.domain, ∀ t, (tailMargin t).RegularAt z)
    (x : Space n) (s : Fin h) :
    (G.restrictMargin tailMargin htail_reg).graph.branch x s = G.graph.branch x s := rfl

@[simp] theorem restrictMargin_domain {n h T : ℕ} (G : LiteralGraph n h)
    (tailMargin : Fin T → LiteralExpression (n + h))
    (htail_reg : ∀ z ∈ G.system.domain, ∀ t, (tailMargin t).RegularAt z) (z : Space (n + h)) :
    z ∈ (G.restrictMargin tailMargin htail_reg).system.domain ↔
      z ∈ G.system.domain ∧ ∀ t, 0 < (tailMargin t).eval z := Iff.rfl

private def oldStageIdx (n h : ℕ) : Fin (n + h) → Fin (n + (h + 1)) :=
  Fin.addCases (Fin.castAdd (h + 1)) (fun w => Fin.natAdd n (Fin.castAdd 1 w))

private theorem stageOld_eq_oldStageIdx {n h : ℕ} (z : Space (n + (h + 1))) :
    stageOld n h 1 z = fun k => z (oldStageIdx n h k) := by
  ext k
  rw [stageOld_apply]
  refine Fin.addCases (fun s => ?_) (fun w => ?_) k <;> simp [oldStageIdx]

/-- Extend a literal graph by `1` explicit auxiliary coordinate `w = E.eval z`
where `E` is regular on `G.system.domain`. -/
def extendExplicit {n h : ℕ} (G : LiteralGraph n h)
    (E : LiteralExpression (n + h))
    (hE_reg : ∀ z ∈ G.system.domain, E.RegularAt z) :
    LiteralGraph n (h + 1) := by
  have hE_ana : AnalyticOnNhd ℝ E.eval G.system.domain := fun z hz =>
    analyticAt_eval E (hE_reg z hz)
  let G' : RegularGraph n (h + 1) :=
    rgStageExplicit G.graph G.system.domain_open G.graph_points hE_ana
  let newIdx : Fin (n + (h + 1)) := Fin.natAdd n (Fin.natAdd h 0)
  let dom : Set (Space (n + (h + 1))) := stageOld n h 1 ⁻¹' G.system.domain
  have hdom_open : IsOpen dom := G.system.domain_open.preimage (stageOld n h 1).continuous
  have hstage (z : Space (n + (h + 1))) :
      (fun j => z (oldStageIdx n h j)) = stageOld n h 1 z :=
    (stageOld_eq_oldStageIdx z).symm
  let eqExpr : Fin (h + 1) → LiteralExpression (n + (h + 1)) :=
    Fin.addCases
      (fun j => liftFree (oldStageIdx n h) (G.equation j))
      (fun _ : Fin 1 =>
        .add (.coordinate newIdx) (.mul (.constant (-1)) (liftFree (oldStageIdx n h) E)))
  let marginExpr : Fin G.system.marginCount → LiteralExpression (n + (h + 1)) :=
    fun j => liftFree (oldStageIdx n h) (G.margin j)
  have heq_reg : ∀ z ∈ dom, ∀ j, (eqExpr j).RegularAt z := by
    intro z hz j
    refine Fin.addCases (fun s => ?_) (fun _ => ?_) j
    · simp only [eqExpr, Fin.addCases_left, liftFree_regularAt, hstage]
      exact G.equation_regular (stageOld n h 1 z) hz s
    · simp only [eqExpr, Fin.addCases_right]
      refine ⟨trivial, trivial, ?_⟩
      rw [liftFree_regularAt, hstage]
      exact hE_reg (stageOld n h 1 z) hz
  have hmargin_reg : ∀ z ∈ dom, ∀ j, (marginExpr j).RegularAt z := by
    intro z hz j
    simp only [marginExpr, liftFree_regularAt, hstage]
    exact G.margin_regular (stageOld n h 1 z) hz j
  have hmargin_pos : ∀ z ∈ dom, ∀ j, 0 < (marginExpr j).eval z := by
    intro z hz j
    simp only [marginExpr, liftFree_eval, hstage, ← G.margin_identity _ hz j]
    exact G.system.margin_positive (stageOld n h 1 z) hz j
  have hcomplete : ∀ (z : ℕ → Space (n + (h + 1))) (b : Space (n + (h + 1))),
      (∀ k, z k ∈ dom) → Tendsto z atTop (𝓝 b) →
      (∀ j, ∃ c : ℝ, 0 < c ∧ ∀ k, c ≤ (marginExpr j).eval (z k)) → b ∈ dom := by
    intro z b hz hlim hm
    refine G.system.positive_margin_complete (fun k => stageOld n h 1 (z k)) (stageOld n h 1 b) hz
      (((stageOld n h 1).continuous.tendsto b).comp hlim) fun j => ?_
    obtain ⟨c, hc, hck⟩ := hm j
    refine ⟨c, hc, fun k => ?_⟩
    have hk := hck k
    simp only [marginExpr, liftFree_eval, hstage] at hk
    rwa [G.margin_identity (stageOld n h 1 (z k)) (hz k) j]
  refine {
    graph := G'
    system := {
      domain := dom
      domain_open := hdom_open
      equation := fun z j => (eqExpr j).eval z
      equation_analytic := fun z hz => AnalyticAt.pi fun j => analyticAt_eval (eqExpr j) (heq_reg z hz j)
      marginCount := G.system.marginCount
      margin := fun j z => (marginExpr j).eval z
      margin_analytic := fun j z hz => analyticAt_eval (marginExpr j) (hmargin_reg z hz j)
      margin_positive := hmargin_pos
      positive_margin_complete := hcomplete
    }
    equation := eqExpr
    margin := marginExpr
    equation_identity := fun _ _ => rfl
    margin_identity := fun _ _ _ => rfl
    equation_regular := heq_reg
    margin_regular := hmargin_reg
    domain_graph := fun z hz => ⟨G.domain_graph (stageOld n h 1 z) hz, hz⟩
    graph_points := fun x hx => by
      show stageOld n h 1 (Fin.append x (Fin.append (G.graph.branch x)
        (fun _ : Fin 1 => E.eval (Fin.append x (G.graph.branch x))))) ∈ G.system.domain
      rw [stageOld_append]
      exact G.graph_points x hx
    equations := fun z hz => by
      ext j
      refine Fin.addCases (fun s => ?_) (fun s => ?_) j
      · simp only [eqExpr, Fin.addCases_left, liftFree_eval, hstage]
        have heq := congrFun ((G.equation_identity (stageOld n h 1 z) hz).symm.trans
          (G.equations (stageOld n h 1 z) hz)) s
        simpa [G', rgStageExplicit] using heq
      · have hs : s = 0 := Subsingleton.elim s 0
        subst hs
        simp only [eqExpr, Fin.addCases_right, TerminalExpression.eval, liftFree_eval,
          hstage, G', rgStageExplicit, Fin.append_right, stageNew_apply, newIdx]
        ring
  }

@[simp] theorem extendExplicit_base {n h : ℕ} (G : LiteralGraph n h)
    (E : LiteralExpression (n + h)) (hE_reg : ∀ z ∈ G.system.domain, E.RegularAt z) :
    (G.extendExplicit E hE_reg).graph.base = G.graph.base := rfl

@[simp] theorem extendExplicit_branch {n h : ℕ} (G : LiteralGraph n h)
    (E : LiteralExpression (n + h)) (hE_reg : ∀ z ∈ G.system.domain, E.RegularAt z)
    (x : Space n) :
    (G.extendExplicit E hE_reg).graph.branch x =
      Fin.append (G.graph.branch x) (fun _ : Fin 1 => E.eval (Fin.append x (G.graph.branch x))) := rfl

@[simp] theorem extendExplicit_branch_castAdd {n h : ℕ} (G : LiteralGraph n h)
    (E : LiteralExpression (n + h)) (hE_reg : ∀ z ∈ G.system.domain, E.RegularAt z)
    (x : Space n) (s : Fin h) :
    (G.extendExplicit E hE_reg).graph.branch x (Fin.castAdd 1 s) = G.graph.branch x s := by
  simp [extendExplicit_branch]

@[simp] theorem extendExplicit_branch_natAdd {n h : ℕ} (G : LiteralGraph n h)
    (E : LiteralExpression (n + h)) (hE_reg : ∀ z ∈ G.system.domain, E.RegularAt z)
    (x : Space n) (s : Fin 1) :
    (G.extendExplicit E hE_reg).graph.branch x (Fin.natAdd h s) =
      E.eval (Fin.append x (G.graph.branch x)) := by
  simp [extendExplicit_branch]

end LiteralGraph

/-! ## Preservation combinators for `LiteralChartPresentation` and `HasLiteralChartAtlas` -/

private theorem reg_const {D : ℕ} (c : ℝ) (z : Space D) :
    (TerminalExpression.constant c : LiteralExpression D).RegularAt z := trivial

private theorem reg_coord {D : ℕ} (i : Fin D) (z : Space D) :
    (TerminalExpression.coordinate i : LiteralExpression D).RegularAt z := trivial

private theorem reg_rpow {D : ℕ} (i : Fin D) (q : ℚ) {z : Space D} (h : 0 < z i) :
    (TerminalExpression.rationalPower i q : LiteralExpression D).RegularAt z := h

private theorem reg_add {D : ℕ} {e₁ e₂ : LiteralExpression D} {z : Space D}
    (h₁ : e₁.RegularAt z) (h₂ : e₂.RegularAt z) :
    (e₁.add e₂).RegularAt z := ⟨h₁, h₂⟩

private theorem reg_mul {D : ℕ} {e₁ e₂ : LiteralExpression D} {z : Space D}
    (h₁ : e₁.RegularAt z) (h₂ : e₂.RegularAt z) :
    (e₁.mul e₂).RegularAt z := ⟨h₁, h₂⟩

private theorem reg_inv {D : ℕ} {e : LiteralExpression D} {z : Space D}
    (h : e.RegularAt z) (hne : e.eval z ≠ 0) :
    e.inv.RegularAt z := ⟨h, hne⟩

private theorem reg_analytic {D a : ℕ} (op : BoundedAnalyticOperation a)
    (args : Fin a → LiteralExpression D) {z : Space D}
    (hargs : ∀ j, (args j).RegularAt z)
    (hball : (fun j => (args j).eval z) ∈ Metric.ball op.center op.radius) :
    (TerminalExpression.analytic a op args).RegularAt z := ⟨hargs, hball⟩

namespace LiteralChartPresentation

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- Restrict a literal chart presentation to a subpiece with the same coordinate map. -/
def mono {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (hcoord : ∀ x ∈ Q.region, Q.coordinate x = P.coordinate x)
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount
  param := L.param
  count := L.count
  aux := L.aux
  chart := L.chart
  clockSlot := L.clockSlot
  stateSlot := L.stateSlot
  identity V hV j z hz hdom := by
    rw [hcoord _ hz]
    exact L.identity V hV j z (hsub hz) hdom
  covered V hV z hz := L.covered V hV z (hsub hz)

/-- The empty literal chart presentation of a piece with empty region. -/
def of_empty (P : ScalarIdentityPiece A) (hempty : ∀ x, x ∉ P.region) :
    LiteralChartPresentation P where
  paramCount := 0
  param := fun _ => 0
  count := 0
  aux := Fin.elim0
  chart j := Fin.elim0 j
  clockSlot j := Fin.elim0 j
  stateSlot j := Fin.elim0 j
  identity _ _ j := Fin.elim0 j
  covered _ _ _ hz := False.elim (hempty _ hz)

/-- Swap the clock and state slots of a literal chart presentation. -/
def of_swap {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (hcoord : ∀ x ∈ Q.region, Q.coordinate x = ((P.coordinate x).2, (P.coordinate x).1))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount
  param := L.param
  count := L.count
  aux := L.aux
  chart := L.chart
  clockSlot := L.stateSlot
  stateSlot := L.clockSlot
  identity V hV j z hz hdom := by
    rw [hcoord _ hz]
    exact (L.identity V hV j z (hsub hz) hdom).symm
  covered V hV z hz := L.covered V hV z (hsub hz)

/-- A 1-chart literal presentation on `univ` for any piece whose coordinates are
affine linear functions of the two physical plane coordinates. -/
def of_physical_linear (P : ScalarIdentityPiece A) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hcoord : ∀ x ∈ P.region,
      P.coordinate x =
        (a₁ * x (Fin.natAdd a 0) + b₁ * x (Fin.natAdd a 1) + c₁,
          a₂ * x (Fin.natAdd a 0) + b₂ * x (Fin.natAdd a 1) + c₂)) :
    LiteralChartPresentation P := by
  let G₀ := LiteralGraph.empty (0 + 2)
  let x₀_0 : Fin ((0 + 2) + 0) := Fin.castAdd 0 (Fin.natAdd 0 (0 : Fin 2))
  let x₁_0 : Fin ((0 + 2) + 0) := Fin.castAdd 0 (Fin.natAdd 0 (1 : Fin 2))
  let E₁ : LiteralExpression ((0 + 2) + 0) :=
    .add (.add (.mul (.constant a₁) (.coordinate x₀_0))
      (.mul (.constant b₁) (.coordinate x₁_0))) (.constant c₁)
  let G₁ := G₀.extendExplicit E₁ (fun z _ =>
    reg_add (reg_add (reg_mul (reg_const a₁ z) (reg_coord x₀_0 z))
      (reg_mul (reg_const b₁ z) (reg_coord x₁_0 z))) (reg_const c₁ z))
  let x₀_1 : Fin ((0 + 2) + (0 + 1)) := Fin.castAdd (0 + 1) (Fin.natAdd 0 (0 : Fin 2))
  let x₁_1 : Fin ((0 + 2) + (0 + 1)) := Fin.castAdd (0 + 1) (Fin.natAdd 0 (1 : Fin 2))
  let E₂ : LiteralExpression ((0 + 2) + (0 + 1)) :=
    .add (.add (.mul (.constant a₂) (.coordinate x₀_1))
      (.mul (.constant b₂) (.coordinate x₁_1))) (.constant c₂)
  let G₂ := G₁.extendExplicit E₂ (fun z _ =>
    reg_add (reg_add (reg_mul (reg_const a₂ z) (reg_coord x₀_1 z))
      (reg_mul (reg_const b₂ z) (reg_coord x₁_1 z))) (reg_const c₂ z))
  refine {
    paramCount := 0
    param := fun _ => 0
    count := 1
    aux := fun _ => (0 + 1) + 1
    chart := fun _ => G₂
    clockSlot := fun _ => Fin.castAdd 1 (Fin.natAdd 0 (0 : Fin 1))
    stateSlot := fun _ => Fin.natAdd (0 + 1) (0 : Fin 1)
    identity := fun V _ _ z hz _ => by
      rw [hcoord _ hz]
      have hx0 : (Fin.append (A.parameter V) (planeCoordinates z)) (Fin.natAdd a 0) = z.1 := by
        simp [planeCoordinates]
      have hx1 : (Fin.append (A.parameter V) (planeCoordinates z)) (Fin.natAdd a 1) = z.2 := by
        simp [planeCoordinates]
      rw [hx0, hx1]
      refine ⟨?_, ?_⟩
      · simp only [G₂, G₁, G₀, LiteralGraph.extendExplicit_branch_castAdd,
          LiteralGraph.extendExplicit_branch_natAdd, E₁, x₀_0, x₁_0,
          TerminalExpression.eval, Fin.append_left, Fin.append_right, planeCoordinates]
        rfl
      · simp only [G₂, G₁, G₀, LiteralGraph.extendExplicit_branch_natAdd,
          E₂, x₀_1, x₁_1, TerminalExpression.eval, Fin.append_left, planeCoordinates]
        rfl
    covered := fun _ _ _ _ => ⟨0, trivial⟩
  }

private def paramLiftIdx (p extra : ℕ) : Fin (p + 2) → Fin ((p + extra) + 2) :=
  Fin.addCases
    (fun s : Fin p => Fin.castAdd 2 (Fin.castAdd extra s))
    (fun s : Fin 2 => Fin.natAdd (p + extra) s)

private theorem paramLiftIdx_append {p extra : ℕ} (p₀ : Space p) (p₁ : Space extra) (z : Space 2) :
    (fun k => Fin.append (Fin.append p₀ p₁) z (paramLiftIdx p extra k)) = Fin.append p₀ z := by
  ext k
  refine Fin.addCases (fun s => ?_) (fun s => ?_) k <;> simp [paramLiftIdx]

private def auxVarIdx (p extra h : ℕ) (s : Fin h) : Fin (((p + extra) + 2) + h) :=
  Fin.natAdd ((p + extra) + 2) s

private def extraVarIdx (p extra h : ℕ) (e : Fin extra) : Fin (((p + extra) + 2) + h) :=
  Fin.castAdd h (Fin.castAdd 2 (Fin.natAdd p e))

@[simp] private theorem auxVarIdx_append {p extra h : ℕ} (p₀ : Space p) (p₁ : Space extra)
    (z : Space 2) (y : Space h) (s : Fin h) :
    Fin.append (Fin.append (Fin.append p₀ p₁) z) y (auxVarIdx p extra h s) = y s := by
  simp [auxVarIdx]

@[simp] private theorem extraVarIdx_append {p extra h : ℕ} (p₀ : Space p) (p₁ : Space extra)
    (z : Space 2) (y : Space h) (e : Fin extra) :
    Fin.append (Fin.append (Fin.append p₀ p₁) z) y (extraVarIdx p extra h e) = p₁ e := by
  simp [extraVarIdx]

/-- Transform the clock coordinate by an affine parameter shift and sign/scale
`τ_new = σ * (τ_old - b p)`. -/
def of_clock_affine {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (b : Space a → ℝ) (σ : ℝ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        (σ * ((P.coordinate x).1 - b (fun i => x (Fin.castAdd 2 i))), (P.coordinate x).2))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount + 1
  param V := Fin.append (L.param V) (fun _ : Fin 1 => b (A.parameter V))
  count := L.count
  aux j := L.aux j + 1
  chart j :=
    ((L.chart j).pullback (paramLiftIdx L.paramCount 1)).extendExplicit
      (.mul (.constant σ)
        (.add (.coordinate (auxVarIdx L.paramCount 1 (L.aux j) (L.clockSlot j)))
          (.mul (.constant (-1)) (.coordinate (extraVarIdx L.paramCount 1 (L.aux j) 0)))))
      (fun z _ => reg_mul (reg_const σ z) (reg_add (reg_coord _ z)
        (reg_mul (reg_const (-1) z) (reg_coord _ z))))
  clockSlot j := Fin.natAdd (L.aux j) 0
  stateSlot j := Fin.castAdd 1 (L.stateSlot j)
  identity V hV j z hz hdom := by
    have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart j).graph.base := by
      simpa only [LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
        paramLiftIdx_append] using hdom
    obtain ⟨hc, hs⟩ := L.identity V hV j z (hsub hz) hdom0
    rw [hcoord _ hz]
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    refine ⟨?_, ?_⟩
    · simp only [LiteralGraph.extendExplicit_branch_natAdd, LiteralGraph.pullback_branch,
        paramLiftIdx_append, TerminalExpression.eval,
        auxVarIdx_append, extraVarIdx_append, hc, hp]
      ring
    · simp only [LiteralGraph.extendExplicit_branch_castAdd, LiteralGraph.pullback_branch_apply,
        paramLiftIdx_append, hs]
  covered V hV z hz := by
    obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
    refine ⟨j, ?_⟩
    simpa only [LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
      paramLiftIdx_append] using hj

/-- Transform the state coordinate by a parameter center shift and scale
`u_new = (u_old - c p) / s`. -/
def of_state_affine {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (c : Space a → ℝ) (s : ℝ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1, ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) / s))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount + 1
  param V := Fin.append (L.param V) (fun _ : Fin 1 => c (A.parameter V))
  count := L.count
  aux j := L.aux j + 1
  chart j :=
    ((L.chart j).pullback (paramLiftIdx L.paramCount 1)).extendExplicit
      (.mul
        (.add (.coordinate (auxVarIdx L.paramCount 1 (L.aux j) (L.stateSlot j)))
          (.mul (.constant (-1)) (.coordinate (extraVarIdx L.paramCount 1 (L.aux j) 0))))
        (.constant s⁻¹))
      (fun z _ => reg_mul (reg_add (reg_coord _ z)
        (reg_mul (reg_const (-1) z) (reg_coord _ z))) (reg_const s⁻¹ z))
  clockSlot j := Fin.castAdd 1 (L.clockSlot j)
  stateSlot j := Fin.natAdd (L.aux j) 0
  identity V hV j z hz hdom := by
    have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart j).graph.base := by
      simpa only [LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
        paramLiftIdx_append] using hdom
    obtain ⟨hc, hs⟩ := L.identity V hV j z (hsub hz) hdom0
    rw [hcoord _ hz]
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    refine ⟨?_, ?_⟩
    · simp only [LiteralGraph.extendExplicit_branch_castAdd, LiteralGraph.pullback_branch_apply,
        paramLiftIdx_append, hc]
    · simp only [LiteralGraph.extendExplicit_branch_natAdd, LiteralGraph.pullback_branch,
        paramLiftIdx_append, TerminalExpression.eval,
        auxVarIdx_append, extraVarIdx_append, hs, hp, div_eq_mul_inv]
      ring
  covered V hV z hz := by
    obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
    refine ⟨j, ?_⟩
    simpa only [LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
      paramLiftIdx_append] using hj

/-- Transform the state coordinate by a monomial clock scaling and parameter
amplitude `u_new = u_old * τ_old ^ q / C p`. -/
def of_state_mul_scaling {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (C : Space a → ℝ) (q : ℚ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 * Real.rpow (P.coordinate x).1 (q : ℝ) /
            C (fun i => x (Fin.castAdd 2 i))))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount + 1
  param V := Fin.append (L.param V) (fun _ : Fin 1 => (C (A.parameter V))⁻¹)
  count := L.count
  aux j := L.aux j + 1
  chart j :=
    (((L.chart j).pullback (paramLiftIdx L.paramCount 1)).restrictMargin
      (fun _ : Fin 1 => .coordinate (auxVarIdx L.paramCount 1 (L.aux j) (L.clockSlot j)))
      (fun z _ _ => reg_coord _ z)).extendExplicit
      (.mul
        (.mul (.coordinate (auxVarIdx L.paramCount 1 (L.aux j) (L.stateSlot j)))
          (.rationalPower (auxVarIdx L.paramCount 1 (L.aux j) (L.clockSlot j)) q))
        (.coordinate (extraVarIdx L.paramCount 1 (L.aux j) 0)))
      (fun z hz => reg_mul (reg_mul (reg_coord _ z) (reg_rpow _ q (hz.2 0))) (reg_coord _ z))
  clockSlot j := Fin.castAdd 1 (L.clockSlot j)
  stateSlot j := Fin.natAdd (L.aux j) 0
  identity V hV j z hz hdom := by
    have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart j).graph.base := by
      have h1 := hdom
      simp only [LiteralGraph.extendExplicit_base, LiteralGraph.restrictMargin_base,
        LiteralGraph.pullback_base, paramLiftIdx_append] at h1
      exact h1.1
    obtain ⟨hc, hs⟩ := L.identity V hV j z (hsub hz) hdom0
    rw [hcoord _ hz]
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    refine ⟨?_, ?_⟩
    · simp only [LiteralGraph.extendExplicit_branch_castAdd,
        LiteralGraph.restrictMargin_branch_apply, LiteralGraph.pullback_branch_apply,
        paramLiftIdx_append, hc]
    · simp only [LiteralGraph.extendExplicit_branch_natAdd, LiteralGraph.restrictMargin_branch,
        LiteralGraph.pullback_branch, paramLiftIdx_append,
        TerminalExpression.eval, auxVarIdx_append, extraVarIdx_append, hc, hs, hp,
        div_eq_mul_inv]
  covered V hV z hz := by
    obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
    obtain ⟨hc, _⟩ := L.identity V hV j z (hsub hz) hj
    refine ⟨j, ?_⟩
    rw [LiteralGraph.extendExplicit_base, LiteralGraph.restrictMargin_base,
      LiteralGraph.pullback_base, LiteralGraph.pullback_branch, paramLiftIdx_append]
    refine ⟨hj, fun _ => ?_⟩
    simp only [TerminalExpression.eval, auxVarIdx_append, hc]
    exact P.positive_clock _ (hsub hz)

/-- Transform the state coordinate by dividing by `C p * τ_old ^ q`:
`u_new = u_old / (C p * τ_old ^ q)`. -/
def of_state_scaling {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (C : Space a → ℝ) (q : ℚ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 /
            (C (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (q : ℝ))))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q :=
  L.of_state_mul_scaling hsub C (-q) fun x hx => by
    rw [hcoord x hx]
    ext
    · rfl
    · dsimp only
      have hτ : 0 ≤ (P.coordinate x).1 := (P.positive_clock x (hsub hx)).le
      have hrpow : Real.rpow (P.coordinate x).1 ((-q : ℚ) : ℝ) =
          (Real.rpow (P.coordinate x).1 (q : ℝ))⁻¹ := by
        rw [Rat.cast_neg]
        exact Real.rpow_neg hτ (q : ℝ)
      rw [hrpow]
      ring

/-- Any analytic function on a compact set `K ⊆ Space m` is covered by finitely
many `BoundedAnalyticOperation m` balls that all evaluate to `f`. -/
theorem exists_boundedAnalyticOperation_cover {m : ℕ} {K : Set (Space m)}
    (hK : IsCompact K) {f : Space m → ℝ} (hf : AnalyticOnNhd ℝ f K) :
    ∃ (count : ℕ) (op : Fin count → BoundedAnalyticOperation m),
      (∀ j, (op j).value = f) ∧
      ∀ x ∈ K, ∃ j, x ∈ Metric.ball (op j).center (op j).radius := by
  classical
  have hlocal : ∀ x : {x // x ∈ K},
      ∃ op : BoundedAnalyticOperation m, op.center = x.1 ∧ op.value = f := by
    intro x
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf x.1 x.2).eventually_analyticAt
    refine ⟨{
      center := x.1
      radius := ε / 2
      radius_positive := half_pos hε
      value := f
      analytic := fun y hy => by
        apply hball
        have heq : 2 * (ε / 2) = ε := by ring
        simpa only [heq] using hy
    }, rfl, rfl⟩
  let localOp : {x // x ∈ K} → BoundedAnalyticOperation m := fun x =>
    Classical.choose (hlocal x)
  have localOp_spec (x : {x // x ∈ K}) :=
    Classical.choose_spec (hlocal x)
  let U : {x // x ∈ K} → Set (Space m) := fun x =>
    Metric.ball x.1 (localOp x).radius
  have hU_open : ∀ x, IsOpen (U x) := fun _ => Metric.isOpen_ball
  have hU_cover : K ⊆ ⋃ x, U x := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact Metric.mem_ball_self (localOp ⟨x, hx⟩).radius_positive
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU_open hU_cover
  let op : Fin t.card → BoundedAnalyticOperation m := fun j =>
    localOp (t.equivFin.symm j).1
  refine ⟨t.card, op, fun j => (localOp_spec (t.equivFin.symm j).1).2, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht hx)
  obtain ⟨hit, hxi⟩ := Set.mem_iUnion.mp hi
  have hball : x ∈ Metric.ball (localOp i).center (localOp i).radius := by
    change x ∈ Metric.ball i.1 (localOp i).radius at hxi
    have hc : (localOp i).center = i.1 := (localOp_spec i).1
    rwa [hc]
  exact ⟨t.equivFin ⟨i, hit⟩, by simpa [op] using hball⟩

private def ballMargin {D m : ℕ} (op : BoundedAnalyticOperation m)
    (arg : Fin m → LiteralExpression D) : Fin (m + m) → LiteralExpression D :=
  Fin.addCases
    (fun r => .add (.constant (op.radius + op.center r)) (.mul (.constant (-1)) (arg r)))
    (fun r => .add (.constant (op.radius - op.center r)) (arg r))

private theorem ballMargin_reg {D m : ℕ} (op : BoundedAnalyticOperation m)
    (arg : Fin m → LiteralExpression D) {z : Space D}
    (harg : ∀ r, (arg r).RegularAt z) (t : Fin (m + m)) :
    (ballMargin op arg t).RegularAt z := by
  refine Fin.addCases (fun r => ?_) (fun r => ?_) t
  · simp only [ballMargin, Fin.addCases_left]
    exact reg_add (reg_const _ z) (reg_mul (reg_const (-1) z) (harg r))
  · simp only [ballMargin, Fin.addCases_right]
    exact reg_add (reg_const _ z) (harg r)

private theorem ballMargin_pos_iff {D m : ℕ} (op : BoundedAnalyticOperation m)
    (arg : Fin m → LiteralExpression D) (z : Space D) :
    (∀ t, 0 < (ballMargin op arg t).eval z) ↔
      (fun r => (arg r).eval z) ∈ Metric.ball op.center op.radius := by
  rw [Metric.mem_ball, dist_pi_lt_iff op.radius_positive]
  constructor
  · intro h r
    have h1 := h (Fin.castAdd m r)
    have h2 := h (Fin.natAdd m r)
    simp only [ballMargin, Fin.addCases_left, Fin.addCases_right, TerminalExpression.eval] at h1 h2
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  · intro h t
    refine Fin.addCases (fun r => ?_) (fun r => ?_) t
    · have hr := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using h r)).1
      simp only [ballMargin, Fin.addCases_left, TerminalExpression.eval]
      linarith
    · have hr := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using h r)).2
      simp only [ballMargin, Fin.addCases_right, TerminalExpression.eval]
      linarith

private def prepArgExpr (p m h : ℕ) (clockSlot : Fin h) (argExp : Fin m → ℚ) (r : Fin m) :
    LiteralExpression (((p + (1 + m)) + 2) + h) :=
  .mul (.coordinate (extraVarIdx p (1 + m) h (Fin.natAdd 1 r)))
    (.rationalPower (auxVarIdx p (1 + m) h clockSlot) (argExp r))

private def prepTermExpr (p m h : ℕ) (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ)
    (op : BoundedAnalyticOperation m) :
    LiteralExpression (((p + (1 + m)) + 2) + h) :=
  .mul
    (.mul (.coordinate (extraVarIdx p (1 + m) h (Fin.castAdd m 0)))
      (.rationalPower (auxVarIdx p (1 + m) h clockSlot) exp))
    (.analytic m op (prepArgExpr p m h clockSlot argExp))

private theorem reg_prepArg {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (argExp : Fin m → ℚ)
    (z : Space (((p + (1 + m)) + 2) + h))
    (hz : z ∈ ((G.pullback (paramLiftIdx p (1 + m))).restrictMargin
      (fun _ : Fin 1 => .coordinate (auxVarIdx p (1 + m) h clockSlot))
      (fun z _ _ => reg_coord _ z)).system.domain)
    (r : Fin m) :
    (prepArgExpr p m h clockSlot argExp r).RegularAt z :=
  reg_mul (reg_coord _ z) (reg_rpow _ (argExp r) (hz.2 0))

private theorem reg_prepTerm {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ) (op : BoundedAnalyticOperation m)
    (z : Space (((p + (1 + m)) + 2) + h))
    (hz : z ∈ (((G.pullback (paramLiftIdx p (1 + m))).restrictMargin
      (fun _ : Fin 1 => .coordinate (auxVarIdx p (1 + m) h clockSlot))
      (fun z _ _ => reg_coord _ z)).restrictMargin
      (ballMargin op (prepArgExpr p m h clockSlot argExp))
      (fun z hz => ballMargin_reg op (prepArgExpr p m h clockSlot argExp)
        (reg_prepArg G clockSlot argExp z hz))).system.domain) :
    (prepTermExpr p m h clockSlot exp argExp op).RegularAt z :=
  reg_mul
    (reg_mul (reg_coord _ z) (reg_rpow _ exp (hz.1.2 0)))
    (reg_analytic op (prepArgExpr p m h clockSlot argExp)
      (reg_prepArg G clockSlot argExp z hz.1)
      ((ballMargin_pos_iff op (prepArgExpr p m h clockSlot argExp) z).mp hz.2))

private def extendPrepared {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ) (op : BoundedAnalyticOperation m) :
    LiteralGraph ((p + (1 + m)) + 2) (h + 1) :=
  let G₁ := (G.pullback (paramLiftIdx p (1 + m))).restrictMargin
    (fun _ : Fin 1 => .coordinate (auxVarIdx p (1 + m) h clockSlot))
    (fun z _ _ => reg_coord _ z)
  let G₂ := G₁.restrictMargin
    (ballMargin op (prepArgExpr p m h clockSlot argExp))
    (fun z hz => ballMargin_reg op (prepArgExpr p m h clockSlot argExp)
      (reg_prepArg G clockSlot argExp z hz))
  G₂.extendExplicit (prepTermExpr p m h clockSlot exp argExp op)
    (reg_prepTerm G clockSlot exp argExp op)

private theorem extendPrepared_base {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ) (op : BoundedAnalyticOperation m)
    (p₀ : Space p) (c : ℝ) (ac : Space m) (z : Space 2) :
    Fin.append (Fin.append p₀ (Fin.append (fun _ : Fin 1 => c) ac)) z ∈
      (extendPrepared G clockSlot exp argExp op).graph.base ↔
      Fin.append p₀ z ∈ G.graph.base ∧
      0 < G.graph.branch (Fin.append p₀ z) clockSlot ∧
      (fun r => ac r * Real.rpow (G.graph.branch (Fin.append p₀ z) clockSlot) (argExp r : ℝ)) ∈
        Metric.ball op.center op.radius := by
  simp only [extendPrepared, LiteralGraph.extendExplicit_base, LiteralGraph.restrictMargin_base,
    LiteralGraph.restrictMargin_branch, LiteralGraph.pullback_base, LiteralGraph.pullback_branch,
    paramLiftIdx_append, ballMargin_pos_iff, prepArgExpr, TerminalExpression.eval,
    auxVarIdx_append, extraVarIdx_append, Fin.append_right]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2 0, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, fun _ => h2⟩, h3⟩⟩

private theorem extendPrepared_branch_castAdd {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ) (op : BoundedAnalyticOperation m)
    (p₀ : Space p) (c : ℝ) (ac : Space m) (z : Space 2) (s : Fin h) :
    (extendPrepared G clockSlot exp argExp op).graph.branch
      (Fin.append (Fin.append p₀ (Fin.append (fun _ : Fin 1 => c) ac)) z) (Fin.castAdd 1 s) =
      G.graph.branch (Fin.append p₀ z) s := by
  simp only [extendPrepared, LiteralGraph.extendExplicit_branch_castAdd,
    LiteralGraph.restrictMargin_branch_apply, LiteralGraph.pullback_branch_apply,
    paramLiftIdx_append]

private theorem extendPrepared_branch_natAdd {p m h : ℕ} (G : LiteralGraph (p + 2) h)
    (clockSlot : Fin h) (exp : ℚ) (argExp : Fin m → ℚ) (op : BoundedAnalyticOperation m)
    (p₀ : Space p) (c : ℝ) (ac : Space m) (z : Space 2) (i : Fin 1) :
    (extendPrepared G clockSlot exp argExp op).graph.branch
      (Fin.append (Fin.append p₀ (Fin.append (fun _ : Fin 1 => c) ac)) z) (Fin.natAdd h i) =
      c * Real.rpow (G.graph.branch (Fin.append p₀ z) clockSlot) (exp : ℝ) *
        op.value (fun r => ac r * Real.rpow (G.graph.branch (Fin.append p₀ z) clockSlot) (argExp r : ℝ)) := by
  simp only [extendPrepared, LiteralGraph.extendExplicit_branch_natAdd,
    LiteralGraph.restrictMargin_branch, LiteralGraph.pullback_branch,
    paramLiftIdx_append, prepTermExpr, prepArgExpr, TerminalExpression.eval,
    auxVarIdx_append, extraVarIdx_append, Fin.append_left, Fin.append_right]

/-- Transform the clock coordinate by a prepared monomial-times-unit formula:
`τ_new = coeff p * τ_old ^ exp * unit (fun r => argCoeff r p * τ_old ^ (argExp r))`. -/
def of_clock_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        (coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
          unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
            Real.rpow (P.coordinate x).1 (argExp r : ℝ)),
          (P.coordinate x).2))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount + (1 + m)
  param V := Fin.append (L.param V)
    (Fin.append (fun _ : Fin 1 => coeff (A.parameter V))
      (fun r : Fin m => argCoeff r (A.parameter V)))
  count := L.count * k
  aux idx := L.aux (finProdFinEquiv.symm idx).1 + 1
  chart idx :=
    let jl := finProdFinEquiv.symm idx
    extendPrepared (L.chart jl.1) (L.clockSlot jl.1) exp argExp (op jl.2)
  clockSlot idx := Fin.natAdd (L.aux (finProdFinEquiv.symm idx).1) 0
  stateSlot idx := Fin.castAdd 1 (L.stateSlot (finProdFinEquiv.symm idx).1)
  identity V hV idx z hz hdom := by
    let jl := finProdFinEquiv.symm idx
    have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart jl.1).graph.base :=
      ((extendPrepared_base (L.chart jl.1) (L.clockSlot jl.1) exp argExp (op jl.2)
        (L.param V) (coeff (A.parameter V)) (fun r => argCoeff r (A.parameter V))
        (planeCoordinates z)).mp hdom).1
    obtain ⟨hc, hs⟩ := L.identity V hV jl.1 z (hsub hz) hdom0
    rw [hcoord _ hz]
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    refine ⟨?_, ?_⟩
    · rw [extendPrepared_branch_natAdd, hc, hop_val jl.2, hp]
    · rw [extendPrepared_branch_castAdd, hs]
  covered V hV z hz := by
    obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
    obtain ⟨hc, _⟩ := L.identity V hV j z (hsub hz) hj
    obtain ⟨l, hl⟩ := hop_cov _ hz
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    rw [hp] at hl
    refine ⟨finProdFinEquiv (j, l), ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply, extendPrepared_base]
    rw [hc]
    exact ⟨hj, P.positive_clock _ (hsub hz), hl⟩

/-- Transform the clock coordinate by `τ_new = side * (τ_old - clockCenter p)` and
the state coordinate by a prepared moving-center shift in `τ_new`:
`u_new = σ * (u_old - coeff p * τ_new ^ exp * unit (fun r => argCoeff r p * τ_new ^ (argExp r)))`. -/
def of_prepared_center_shift {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (clockCenter : Space a → ℝ) (side : ℝ) (σ : ℝ)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (Q.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hclock : ∀ x ∈ Q.region,
      (Q.coordinate x).1 = side * ((P.coordinate x).1 - clockCenter (fun i => x (Fin.castAdd 2 i))))
    (hstate : ∀ x ∈ Q.region,
      (Q.coordinate x).2 =
        σ * ((P.coordinate x).2 -
          coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (Q.coordinate x).1 (exp : ℝ) *
            unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
              Real.rpow (Q.coordinate x).1 (argExp r : ℝ))))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q := by
  let Gc (j : Fin L.count) : LiteralGraph ((L.paramCount + 1) + 2) (L.aux j + 1) :=
    ((L.chart j).pullback (paramLiftIdx L.paramCount 1)).extendExplicit
      (.mul (.constant side)
        (.add (.coordinate (auxVarIdx L.paramCount 1 (L.aux j) (L.clockSlot j)))
          (.mul (.constant (-1)) (.coordinate (extraVarIdx L.paramCount 1 (L.aux j) 0)))))
      (fun z _ => reg_mul (reg_const side z) (reg_add (reg_coord _ z)
        (reg_mul (reg_const (-1) z) (reg_coord _ z))))
  let Gp (j : Fin L.count) (l : Fin k) :
      LiteralGraph (((L.paramCount + 1) + (1 + m)) + 2) ((L.aux j + 1) + 1) :=
    extendPrepared (Gc j) (Fin.natAdd (L.aux j) 0) exp argExp (op l)
  let Gs (j : Fin L.count) (l : Fin k) :
      LiteralGraph (((L.paramCount + 1) + (1 + m)) + 2) (((L.aux j + 1) + 1) + 1) :=
    (Gp j l).extendExplicit
      (.mul (.constant σ)
        (.add
          (.coordinate (auxVarIdx (L.paramCount + 1) (1 + m) ((L.aux j + 1) + 1)
            (Fin.castAdd 1 (Fin.castAdd 1 (L.stateSlot j)))))
          (.mul (.constant (-1))
            (.coordinate (auxVarIdx (L.paramCount + 1) (1 + m) ((L.aux j + 1) + 1)
              (Fin.natAdd (L.aux j + 1) 0))))))
      (fun z _ => reg_mul (reg_const σ z) (reg_add (reg_coord _ z)
        (reg_mul (reg_const (-1) z) (reg_coord _ z))))
  refine {
    paramCount := (L.paramCount + 1) + (1 + m)
    param V := Fin.append
      (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
      (Fin.append (fun _ : Fin 1 => coeff (A.parameter V))
        (fun r : Fin m => argCoeff r (A.parameter V)))
    count := L.count * k
    aux idx := ((L.aux (finProdFinEquiv.symm idx).1 + 1) + 1) + 1
    chart idx :=
      let jl := finProdFinEquiv.symm idx
      Gs jl.1 jl.2
    clockSlot idx :=
      Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (L.aux (finProdFinEquiv.symm idx).1) 0))
    stateSlot idx :=
      Fin.natAdd ((L.aux (finProdFinEquiv.symm idx).1 + 1) + 1) 0
    identity := fun V hV idx z hz hdom => by
      let jl := finProdFinEquiv.symm idx
      have hdom_p : Fin.append
          (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
          (planeCoordinates z) ∈ (Gc jl.1).graph.base := by
        have hdom1 : Fin.append
            (Fin.append (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
              (Fin.append (fun _ : Fin 1 => coeff (A.parameter V))
                (fun r : Fin m => argCoeff r (A.parameter V))))
            (planeCoordinates z) ∈ (Gp jl.1 jl.2).graph.base := by
          simpa only [Gs, LiteralGraph.extendExplicit_base] using hdom
        exact ((extendPrepared_base (Gc jl.1) (Fin.natAdd (L.aux jl.1) 0) exp argExp (op jl.2)
          (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
          (coeff (A.parameter V)) (fun r => argCoeff r (A.parameter V))
          (planeCoordinates z)).mp hdom1).1
      have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart jl.1).graph.base := by
        simpa only [Gc, LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
          paramLiftIdx_append] using hdom_p
      obtain ⟨hc, hs⟩ := L.identity V hV jl.1 z (hsub hz) hdom0
      have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
          A.parameter V := by
        ext i; simp
      have hτ_branch : (Gc jl.1).graph.branch
          (Fin.append (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
            (planeCoordinates z))
          (Fin.natAdd (L.aux jl.1) 0) =
          (Q.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 := by
        rw [hclock _ hz, hp]
        simp only [Gc, LiteralGraph.extendExplicit_branch_natAdd, LiteralGraph.pullback_branch,
          paramLiftIdx_append, TerminalExpression.eval, auxVarIdx_append, extraVarIdx_append, hc]
        ring
      have hu_branch : (Gc jl.1).graph.branch
          (Fin.append (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
            (planeCoordinates z))
          (Fin.castAdd 1 (L.stateSlot jl.1)) =
          (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).2 := by
        simp only [Gc, LiteralGraph.extendExplicit_branch_castAdd,
          LiteralGraph.pullback_branch_apply, paramLiftIdx_append, hs]
      refine ⟨?_, ?_⟩
      · simp only [Gs, Gp, LiteralGraph.extendExplicit_branch_castAdd]
        rw [extendPrepared_branch_castAdd, hτ_branch]
      · simp only [Gs, Gp, LiteralGraph.extendExplicit_branch_natAdd, TerminalExpression.eval,
          auxVarIdx_append]
        rw [extendPrepared_branch_castAdd, extendPrepared_branch_natAdd,
          hu_branch, hτ_branch, hop_val jl.2, hstate _ hz, hp]
        ring
    covered := fun V hV z hz => by
      obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
      obtain ⟨hc, _⟩ := L.identity V hV j z (hsub hz) hj
      obtain ⟨l, hl⟩ := hop_cov _ hz
      have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
          A.parameter V := by
        ext i; simp
      rw [hp] at hl
      have hτ_branch : (Gc j).graph.branch
          (Fin.append (Fin.append (L.param V) (fun _ : Fin 1 => clockCenter (A.parameter V)))
            (planeCoordinates z))
          (Fin.natAdd (L.aux j) 0) =
          (Q.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1 := by
        rw [hclock _ hz, hp]
        simp only [Gc, LiteralGraph.extendExplicit_branch_natAdd, LiteralGraph.pullback_branch,
          paramLiftIdx_append, TerminalExpression.eval, auxVarIdx_append, extraVarIdx_append, hc]
        ring
      refine ⟨finProdFinEquiv (j, l), ?_⟩
      dsimp only
      rw [Equiv.symm_apply_apply]
      simp only [Gs, Gp, LiteralGraph.extendExplicit_base]
      rw [extendPrepared_base, hτ_branch]
      refine ⟨?_, Q.positive_clock _ hz, hl⟩
      simpa only [Gc, LiteralGraph.extendExplicit_base, LiteralGraph.pullback_base,
        paramLiftIdx_append] using hj
  }

/-- Transform the state coordinate by a prepared moving-center shift:
`u_new = σ * (u_old - coeff p * τ_old ^ exp * unit (fun r => argCoeff r p * τ_old ^ (argExp r)))`. -/
def of_state_sub_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (σ : ℝ) (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          σ * ((P.coordinate x).2 -
            coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
              unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
                Real.rpow (P.coordinate x).1 (argExp r : ℝ)))))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q :=
  L.of_prepared_center_shift hsub (fun _ => 0) 1 σ coeff exp argCoeff argExp unit op hop_val
    (fun x hx => by
      rw [hcoord x hx]
      exact hop_cov x hx)
    (fun x hx => by
      rw [hcoord x hx, sub_zero, one_mul])
    (fun x hx => by
      rw [hcoord x hx])

/-- Transform the state coordinate by multiplying by a prepared factor:
`u_new = u_old * (coeff p * τ_old ^ exp * unit (fun r => argCoeff r p * τ_old ^ (argExp r)))`. -/
def of_state_mul_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 *
            (coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
              unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
                Real.rpow (P.coordinate x).1 (argExp r : ℝ)))))
    (L : LiteralChartPresentation P) : LiteralChartPresentation Q where
  paramCount := L.paramCount + (1 + m)
  param V := Fin.append (L.param V)
    (Fin.append (fun _ : Fin 1 => coeff (A.parameter V))
      (fun r : Fin m => argCoeff r (A.parameter V)))
  count := L.count * k
  aux idx := (L.aux (finProdFinEquiv.symm idx).1 + 1) + 1
  chart idx :=
    let jl := finProdFinEquiv.symm idx
    (extendPrepared (L.chart jl.1) (L.clockSlot jl.1) exp argExp (op jl.2)).extendExplicit
      (.mul
        (.coordinate (auxVarIdx L.paramCount (1 + m) (L.aux jl.1 + 1)
          (Fin.castAdd 1 (L.stateSlot jl.1))))
        (.coordinate (auxVarIdx L.paramCount (1 + m) (L.aux jl.1 + 1)
          (Fin.natAdd (L.aux jl.1) 0))))
      (fun z _ => reg_mul (reg_coord _ z) (reg_coord _ z))
  clockSlot idx := Fin.castAdd 1 (Fin.castAdd 1 (L.clockSlot (finProdFinEquiv.symm idx).1))
  stateSlot idx := Fin.natAdd (L.aux (finProdFinEquiv.symm idx).1 + 1) 0
  identity V hV idx z hz hdom := by
    let jl := finProdFinEquiv.symm idx
    have hdom1 : Fin.append
        (Fin.append (L.param V)
          (Fin.append (fun _ : Fin 1 => coeff (A.parameter V))
            (fun r : Fin m => argCoeff r (A.parameter V))))
        (planeCoordinates z) ∈
        (extendPrepared (L.chart jl.1) (L.clockSlot jl.1) exp argExp (op jl.2)).graph.base := by
      simpa only [LiteralGraph.extendExplicit_base] using hdom
    have hdom0 : Fin.append (L.param V) (planeCoordinates z) ∈ (L.chart jl.1).graph.base :=
      ((extendPrepared_base (L.chart jl.1) (L.clockSlot jl.1) exp argExp (op jl.2)
        (L.param V) (coeff (A.parameter V)) (fun r => argCoeff r (A.parameter V))
        (planeCoordinates z)).mp hdom1).1
    obtain ⟨hc, hs⟩ := L.identity V hV jl.1 z (hsub hz) hdom0
    rw [hcoord _ hz]
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    refine ⟨?_, ?_⟩
    · simp only [LiteralGraph.extendExplicit_branch_castAdd]
      rw [extendPrepared_branch_castAdd, hc]
    · simp only [LiteralGraph.extendExplicit_branch_natAdd, TerminalExpression.eval,
        auxVarIdx_append]
      rw [extendPrepared_branch_castAdd, extendPrepared_branch_natAdd, hs, hc, hop_val jl.2, hp]
  covered V hV z hz := by
    obtain ⟨j, hj⟩ := L.covered V hV z (hsub hz)
    obtain ⟨hc, _⟩ := L.identity V hV j z (hsub hz) hj
    obtain ⟨l, hl⟩ := hop_cov _ hz
    have hp : (fun i => Fin.append (A.parameter V) (planeCoordinates z) (Fin.castAdd 2 i)) =
        A.parameter V := by
      ext i; simp
    rw [hp] at hl
    refine ⟨finProdFinEquiv (j, l), ?_⟩
    dsimp only
    rw [Equiv.symm_apply_apply, LiteralGraph.extendExplicit_base, extendPrepared_base, hc]
    exact ⟨hj, P.positive_clock _ (hsub hz), hl⟩

end LiteralChartPresentation

namespace ScalarIdentityPiece.HasLiteralChartAtlas

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem mono {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (hcoord : ∀ x ∈ Q.region, Q.coordinate x = P.coordinate x)
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.mono hsub hcoord)

theorem of_empty (P : ScalarIdentityPiece A) (hempty : ∀ x, x ∉ P.region) :
    P.HasLiteralChartAtlas :=
  ⟨LiteralChartPresentation.of_empty P hempty⟩

theorem of_swap {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (hcoord : ∀ x ∈ Q.region, Q.coordinate x = ((P.coordinate x).2, (P.coordinate x).1))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_swap hsub hcoord)

theorem of_physical_linear (P : ScalarIdentityPiece A) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ)
    (hcoord : ∀ x ∈ P.region,
      P.coordinate x =
        (a₁ * x (Fin.natAdd a 0) + b₁ * x (Fin.natAdd a 1) + c₁,
          a₂ * x (Fin.natAdd a 0) + b₂ * x (Fin.natAdd a 1) + c₂)) :
    P.HasLiteralChartAtlas :=
  ⟨LiteralChartPresentation.of_physical_linear P a₁ b₁ c₁ a₂ b₂ c₂ hcoord⟩

theorem of_clock_affine {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (b : Space a → ℝ) (σ : ℝ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        (σ * ((P.coordinate x).1 - b (fun i => x (Fin.castAdd 2 i))), (P.coordinate x).2))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_clock_affine hsub b σ hcoord)

theorem of_clock_sub {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (b : Space a → ℝ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1 - b (fun i => x (Fin.castAdd 2 i)), (P.coordinate x).2))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.of_clock_affine hsub b 1 fun x hx => by
    rw [hcoord x hx, one_mul]

theorem of_state_affine {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (c : Space a → ℝ) (s : ℝ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1, ((P.coordinate x).2 - c (fun i => x (Fin.castAdd 2 i))) / s))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_state_affine hsub c s hcoord)

theorem of_state_mul_scaling {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (C : Space a → ℝ) (q : ℚ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 * Real.rpow (P.coordinate x).1 (q : ℝ) /
            C (fun i => x (Fin.castAdd 2 i))))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_state_mul_scaling hsub C q hcoord)

theorem of_state_scaling {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (C : Space a → ℝ) (q : ℚ)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 /
            (C (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (q : ℝ))))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_state_scaling hsub C q hcoord)

theorem of_clock_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        (coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
          unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
            Real.rpow (P.coordinate x).1 (argExp r : ℝ)),
          (P.coordinate x).2))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_clock_prepared hsub coeff exp argCoeff argExp unit op
    hop_val hop_cov hcoord)

theorem of_prepared_center_shift {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (clockCenter : Space a → ℝ) (side : ℝ) (σ : ℝ)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (Q.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hclock : ∀ x ∈ Q.region,
      (Q.coordinate x).1 = side * ((P.coordinate x).1 - clockCenter (fun i => x (Fin.castAdd 2 i))))
    (hstate : ∀ x ∈ Q.region,
      (Q.coordinate x).2 =
        σ * ((P.coordinate x).2 -
          coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (Q.coordinate x).1 (exp : ℝ) *
            unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
              Real.rpow (Q.coordinate x).1 (argExp r : ℝ))))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_prepared_center_shift hsub clockCenter side σ coeff exp
    argCoeff argExp unit op hop_val hop_cov hclock hstate)

theorem of_state_sub_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (σ : ℝ) (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          σ * ((P.coordinate x).2 -
            coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
              unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
                Real.rpow (P.coordinate x).1 (argExp r : ℝ)))))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_state_sub_prepared hsub σ coeff exp argCoeff argExp unit op
    hop_val hop_cov hcoord)

theorem of_state_mul_prepared {P Q : ScalarIdentityPiece A} (hsub : Q.region ⊆ P.region)
    (coeff : Space a → ℝ) (exp : ℚ) {m : ℕ}
    (argCoeff : Fin m → Space a → ℝ) (argExp : Fin m → ℚ) (unit : Space m → ℝ)
    {k : ℕ} (op : Fin k → BoundedAnalyticOperation m) (hop_val : ∀ l, (op l).value = unit)
    (hop_cov : ∀ x ∈ Q.region, ∃ l,
      (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
        Real.rpow (P.coordinate x).1 (argExp r : ℝ)) ∈
        Metric.ball (op l).center (op l).radius)
    (hcoord : ∀ x ∈ Q.region,
      Q.coordinate x =
        ((P.coordinate x).1,
          (P.coordinate x).2 *
            (coeff (fun i => x (Fin.castAdd 2 i)) * Real.rpow (P.coordinate x).1 (exp : ℝ) *
              unit (fun r => argCoeff r (fun i => x (Fin.castAdd 2 i)) *
                Real.rpow (P.coordinate x).1 (argExp r : ℝ)))))
    (h : P.HasLiteralChartAtlas) : Q.HasLiteralChartAtlas :=
  h.map (LiteralChartPresentation.of_state_mul_prepared hsub coeff exp argCoeff argExp unit op
    hop_val hop_cov hcoord)

end ScalarIdentityPiece.HasLiteralChartAtlas

#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.to_hasLiteralStateAtlas
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.mono
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_empty
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_swap
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_physical_linear
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_clock_affine
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_clock_sub
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_state_affine
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_state_mul_scaling
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_state_scaling
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_clock_prepared
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_prepared_center_shift
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_state_sub_prepared
#print axioms ScalarIdentityPiece.HasLiteralChartAtlas.of_state_mul_prepared

end Hilbert16.Blueprint


