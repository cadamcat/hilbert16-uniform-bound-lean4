import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.CatalogPack
/-!
# Finite refinements of an annulus by subanalytic cuts

A definable subset whose physical fibers are open cuts a scalar identity
piece into a smaller piece with the same chart, scalar and clock velocity;
annulus forms restrict to it, and letters for the actual subarcs of the piece
that stay in the subset form a catalog of the smaller piece.

`CutCatalogs P` records finitely many such cuts, dense in every physical
fiber of `P`, each with letters for the subarcs staying in it. It depends
only on the region, so it is transported along the coordinate changes of the
power annuli, and it yields a terminal split of every annulus form of the
piece.
Source: 10-terminal.tex:9-19, 350-360, 1135-1145.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The part of a piece inside a definable set with open physical fibers. -/
def regionCut (P : ScalarIdentityPiece A) (S : Set (Space (a + 2)))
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

/-- An annulus form restricts to a cut. -/
def annulusFormCut {P : ScalarIdentityPiece A} {S : Set (Space (a + 2))}
    {hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S}}
    {hdef : Preparation.GloballySubanalytic (P.region ∩ S)} {ε : ℝ} (N : AnnulusForm P ε) :
    AnnulusForm (regionCut P S hfib hdef) ε where
  profiles := N.profiles
  factor := N.factor
  amplitude := N.amplitude
  clockPower := N.clockPower
  statePower := N.statePower
  amplitude_nonzero := fun x hx => N.amplitude_nonzero x hx.1
  positive_state := fun x hx => N.positive_state x hx.1
  normalized := N.normalized
  profile_only := N.profile_only
  bounds := fun x hx => N.bounds x hx.1
  identity := fun x hx => N.identity x hx.1

/-- The class of subarcs whose points all lie in a set. -/
def StaysIn (S : Set (Space (a + 2))) :
    PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop :=
  fun V curve start finish =>
    ∀ t ∈ Icc start finish, Fin.append (A.parameter V) (planeCoordinates (curve t)) ∈ S

/-- Letters for the subarcs of a piece staying in a cut form a catalog of the
cut piece. -/
theorem catalog_regionCut {P : ScalarIdentityPiece A} {S : Set (Space (a + 2))}
    {hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S}}
    {hdef : Preparation.GloballySubanalytic (P.region ∩ S)}
    (h : CoversClass P (StaysIn (A := A) S)) :
    Nonempty (TerminalPieceCatalog (regionCut P S hfib hdef)) := by
  obtain ⟨letters, hl⟩ := h
  refine TerminalAnnuli.catalog_of_covering letters fun V curve start finish hs => ?_
  refine hl V curve start finish ⟨hs.degree, hs.solution, hs.ordered,
    fun t ht => (hs.admissible t ht).1⟩ fun t ht => (hs.admissible t ht).2

/-- Finitely many cuts of a piece, open in every physical fiber, definable,
dense in every physical fiber of the piece, each with letters for the actual
subarcs staying in it. Source: 10-terminal.tex:9-19, 1135-1145. -/
def CutCatalogs (P : ScalarIdentityPiece A) : Prop :=
  ∃ (m : ℕ) (S : Fin m → Set (Space (a + 2))),
    (∀ l p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S l}) ∧
    (∀ l, Preparation.GloballySubanalytic (P.region ∩ S l)) ∧
    (∀ p, {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region} ⊆
      ⋃ l, closure {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S l}) ∧
    ∀ l, CoversClass P (StaysIn (A := A) (S l))

/-- Cut catalogs depend only on the region. -/
theorem CutCatalogs.of_region_eq {P Q : ScalarIdentityPiece A} (h : Q.region = P.region)
    (hQ : CutCatalogs Q) : CutCatalogs P := by
  obtain ⟨m, S, hfib, hdef, hdense, hcov⟩ := hQ
  refine ⟨m, S, fun l p => h ▸ hfib l p, fun l => h ▸ hdef l, fun p => h ▸ hdense p,
    fun l => ?_⟩
  obtain ⟨letters, hl⟩ := hcov l
  exact ⟨letters, fun V curve start finish hs hc => hl V curve start finish
    ⟨hs.degree, hs.solution, hs.ordered, fun t ht => h ▸ hs.admissible t ht⟩ hc⟩

/-- A piece with a catalog has the trivial cut catalog. -/
theorem CutCatalogs.of_catalog {P : ScalarIdentityPiece A}
    (h : Nonempty (TerminalPieceCatalog P)) : CutCatalogs P := by
  obtain ⟨C⟩ := h
  refine ⟨1, fun _ => univ, fun _ p => by simpa using P.region_fiber_open p,
    fun _ => by simpa using P.region_definable, fun p z hz => ?_, fun _ => ?_⟩
  · exact mem_iUnion.mpr ⟨0, subset_closure (by simpa using hz)⟩
  · refine ⟨List.ofFn C.letter, fun V curve start finish hs _ => ?_⟩
    obtain ⟨j, hj⟩ := C.complete V curve start finish hs
    exact ⟨C.letter j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj⟩

/-- Cut catalogs of an annulus give a terminal split: the refined pieces are
the cuts, with the restricted annulus form and the catalogs of the cuts.
Source: 10-terminal.tex:9-19, 1135-1145. -/
theorem split_of_cutCatalogs {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (h : CutCatalogs P) : Nonempty (TerminalPieceSplit P ε) := by
  obtain ⟨m, S, hfib, hdef, hdense, hcov⟩ := h
  exact ⟨{
    count := m
    piece := fun l => regionCut P (S l) (hfib l) (hdef l)
    subset := fun l => inter_subset_left
    dense := hdense
    forms := fun l => Or.inr (Or.inr ⟨annulusFormCut N⟩)
    catalog := fun l => Classical.choice (catalog_regionCut (hcov l)) }⟩

end Hilbert16.PowerAnnuli
