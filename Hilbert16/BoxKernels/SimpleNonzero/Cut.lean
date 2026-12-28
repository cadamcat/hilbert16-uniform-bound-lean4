import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableRationalPowers
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
/-!
# Cutting a piece along a subanalytic set

A definable subset whose physical fibers are open cuts a scalar identity piece
into a smaller piece with the same chart, scalar and clock velocity; terminal
box forms restrict to it, and a finite letter family for the actual subarcs
of the piece that stay in the subset is a catalog of the smaller piece.
For a box with time exponent `λ`, the cut quantity is `u = B τ^λ`, which is
definable when the amplitude `B` is.
Source: 10-terminal.tex:9–19, 350–360, 1135–1145.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The part of a piece inside a definable set with open physical fibers. -/
def pieceCut (P : ScalarIdentityPiece A) (S : Set (Space (a + 2)))
    (hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S})
    (hdef : Preparation.GloballySubanalytic (P.region ∩ S)) : ScalarIdentityPiece A where
  region := P.region ∩ S
  region_fiber_open := hfib
  region_definable := hdef
  coordinate := P.coordinate
  coordinate_analytic := fun p => (P.coordinate_analytic p).mono fun _ hz => hz.1
  coordinate_definable := fun j => (P.coordinate_definable j).mono hdef inter_subset_left
  chart_regular := fun p z hz => P.chart_regular p z hz.1
  chart_injective := fun p => (P.chart_injective p).mono fun _ hz => hz.1
  positive_clock := fun x hx => P.positive_clock x hx.1
  scalar := P.scalar
  clockVelocity := P.clockVelocity
  clock_velocity := fun p z hz => P.clock_velocity p z hz.1
  clock_nonzero := fun x hx => P.clock_nonzero x hx.1
  field_identity := fun p z hz => P.field_identity p z hz.1

namespace PieceCut

variable {P : ScalarIdentityPiece A} {S : Set (Space (a + 2))}
  {hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S}}
  {hdef : Preparation.GloballySubanalytic (P.region ∩ S)}

@[simp] theorem cut_region : (pieceCut P S hfib hdef).region = P.region ∩ S := rfl
@[simp] theorem cut_coordinate : (pieceCut P S hfib hdef).coordinate = P.coordinate := rfl

/-- A root profile room restricts to a cut. -/
theorem rootProfileRoom_cut {profiles : ScalarProfiles a} {factor : ScalarFactor a profiles.count}
    {root : Space a → Space profiles.count → ℝ} {m : ℝ}
    (h : ScalarRootProfileRoom P profiles factor root m) :
    ScalarRootProfileRoom (pieceCut P S hfib hdef) profiles factor root m := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, fun x hx => h x hx.1⟩

/-- A terminal box form restricts to a cut. -/
def boxCut {ε : ℝ} (N : TerminalBoxForm P ε) : TerminalBoxForm (pieceCut P S hfib hdef) ε where
  profiles := N.profiles
  pure_time := N.pure_time
  factor := N.factor
  amplitude := N.amplitude
  amplitude_positive := fun x hx => N.amplitude_positive x hx.1
  clockPower := N.clockPower
  profile_small := fun x hx => N.profile_small x hx.1
  room := fun x hx => N.room x hx.1
  identity := fun x hx => N.identity x hx.1
  alternative := by
    rcases N.alternative with ⟨c, hc, h⟩ | ⟨root, c, hc, h, hroom⟩
    · exact Or.inl ⟨c, hc, fun x hx => h x hx.1⟩
    · exact Or.inr ⟨root, c, hc, fun x hx => h x hx.1, rootProfileRoom_cut hroom⟩

/-- Letters covering the actual subarcs of the piece that stay in the cut set
form a catalog of the cut piece. -/
theorem catalog_cut (h : SubarcCover P (fun V curve start finish =>
      ∀ t ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ S)) :
    Nonempty (TerminalPieceCatalog (pieceCut P S hfib hdef)) := by
  obtain ⟨n, letter, hl⟩ := h
  refine ⟨⟨n, letter, fun V curve start finish hs => hl V curve start finish ?_ ?_⟩⟩
  · exact ⟨hs.degree, hs.solution, hs.ordered, fun t ht => (hs.admissible t ht).1⟩
  · exact fun t ht => (hs.admissible t ht).2

/-- A literal chart presentation restricts to a cut. -/
def literalCut (L : Hilbert16.Blueprint.LiteralChartPresentation P) :
    Hilbert16.Blueprint.LiteralChartPresentation (pieceCut P S hfib hdef) where
  paramCount := L.paramCount
  param := L.param
  count := L.count
  aux := L.aux
  chart := L.chart
  clockSlot := L.clockSlot
  stateSlot := L.stateSlot
  identity := fun V hV j z hz hb => L.identity V hV j z hz.1 hb
  covered := fun V hV z hz => L.covered V hV z hz.1

end PieceCut

/-- The cut quantity `u = B τ^λ` of a box. -/
def boxCutValue {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (x : Space (a + 2)) : ℝ :=
  N.amplitude (fun j => x (Fin.castAdd 2 j)) * Real.rpow (P.coordinate x).1 (N.clockPower : ℝ)

theorem boxCutValue_pos {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) : 0 < boxCutValue N x :=
  mul_pos (N.amplitude_positive x hx) (Real.rpow_pos_of_pos (P.positive_clock x hx) _)

/-- The cut quantity is definable when the amplitude is. -/
theorem boxCutValue_definable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hB : Preparation.GloballySubanalyticOn P.region
      (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j)))) :
    Preparation.GloballySubanalyticOn P.region (boxCutValue N) := by
  have hτ : Preparation.GloballySubanalyticOn P.region (fun x => (P.coordinate x).1) := by
    simpa using P.coordinate_definable 0
  exact hB.mul (hτ.rpow_rat_of_pos P.region_definable (fun x hx => P.positive_clock x hx) _)
    P.region_definable

/-- Along a physical fiber the cut quantity is continuous. -/
theorem boxCutValue_continuousOn {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (p : Space a) :
    ContinuousOn (fun z : Plane => boxCutValue N (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  have hc : ContinuousOn (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    continuous_fst.comp_continuousOn (P.coordinate_analytic p).continuousOn
  have hp : ∀ z : Plane, (fun j => (Fin.append p (planeCoordinates z)) (Fin.castAdd 2 j)) = p := by
    intro z; funext j; simp
  unfold boxCutValue
  simp only [hp]
  refine continuousOn_const.mul (hc.rpow_const fun z hz => Or.inl ?_)
  exact (P.positive_clock _ hz).ne'

end Hilbert16.BoxKernels
