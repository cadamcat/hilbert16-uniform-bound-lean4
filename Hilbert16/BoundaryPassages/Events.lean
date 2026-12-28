import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.Algebra.Module.Equiv
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Interfaces.BoundaryFiberFiniteness
import Hilbert16.Blueprint.Subdivision.Boundary.BoundaryEvents
import Hilbert16.Blueprint.Subdivision.Boundary.Image
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.Blueprint.Subdivision.Boundary.RegularBoundaryArc
import Hilbert16.Blueprint.Subdivision.Boundary.Tangent
import Hilbert16.Blueprint.Subdivision.Boundary.Transverse
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Challenge
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.Preparation.Statements
noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint
open scoped Topology

abbrev planeEquiv : Preparation.Space 2 ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.finTwoArrow ℝ ℝ

@[simp] theorem planeEquiv_coordinates (z : Plane) : planeEquiv (planeCoordinates z) = z := rfl

@[simp] theorem coordinates_planeEquiv (z : Preparation.Space 2) :
    planeCoordinates (planeEquiv z) = z := by
  ext i
  fin_cases i <;> rfl

theorem polynomial_zero_definable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Preparation.GloballySubanalytic {x | MvPolynomial.eval x p = 0} := by
  have h := (Preparation.GloballySubanalytic.polynomial p).compl.inter
    (Preparation.GloballySubanalytic.polynomial (-p)).compl
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, map_neg]
  constructor
  · intro hx
    simp [hx]
  · intro hx
    linarith

theorem polynomial_definable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Preparation.GloballySubanalyticOn univ (fun x => MvPolynomial.eval x p) := by
  unfold Preparation.GloballySubanalyticOn
  have h := polynomial_zero_definable
    (MvPolynomial.X (Fin.last n) - MvPolynomial.rename Fin.castSucc p)
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, mem_univ, true_and, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_rename, Function.comp_def, sub_eq_zero]
  rfl

def regularArc {I : Set ℝ} {γ : ℝ → Preparation.Space 2}
    (h : Preparation.IsRegularAnalyticArc I γ) : RegularBoundaryArc where
  interval := I
  interval_open := h.1
  interval_connected := h.2.1
  interval_nonempty := h.2.2.1
  curve := planeEquiv ∘ γ
  analytic := planeEquiv.toContinuousLinearMap.comp_analyticOnNhd h.2.2.2.1
  injective := planeEquiv.injective.comp_injOn h.2.2.2.2.1
  regular := by
    intro t ht
    have hd := ((planeEquiv.hasFDerivAt).comp_hasDerivAt t
      (h.2.2.2.1 t ht).differentiableAt.hasDerivAt).deriv
    rw [hd]
    exact fun he => h.2.2.2.2.2.1 t ht (planeEquiv.injective (by simpa using he))

theorem regularArc_deriv {I : Set ℝ} {γ : ℝ → Preparation.Space 2}
    (h : Preparation.IsRegularAnalyticArc I γ) {t : ℝ} (ht : t ∈ I) :
    deriv (regularArc h).curve t = planeEquiv (deriv γ t) :=
  ((planeEquiv.hasFDerivAt).comp_hasDerivAt t
    (h.2.2.2.1 t ht).differentiableAt.hasDerivAt).deriv

@[simp] theorem regularArc_image {I : Set ℝ} {γ : ℝ → Preparation.Space 2}
    (h : Preparation.IsRegularAnalyticArc I γ) :
    (regularArc h).image = planeEquiv '' (γ '' I) := by
  simp [RegularBoundaryArc.image, regularArc, image_image]

theorem regularArc_determinant {I : Set ℝ} {γ : ℝ → Preparation.Space 2}
    (h : Preparation.IsRegularAnalyticArc I γ) (V : PolynomialVectorField)
    (W : Preparation.Space 2 → Preparation.Space 2)
    (hW : ∀ z, planeEquiv (W z) = V.toFun (planeEquiv z))
    {t : ℝ} (ht : t ∈ I) :
    planarDeterminant (V.toFun ((regularArc h).curve t)) (deriv (regularArc h).curve t) =
      W (γ t) 0 * deriv γ t 1 - W (γ t) 1 * deriv γ t 0 := by
  rw [regularArc_deriv h ht]
  change planarDeterminant (V.toFun (planeEquiv (γ t))) (planeEquiv (deriv γ t)) = _
  rw [← hW]
  rfl

theorem boundaryPiece_representation {n : ℕ} {B : Set (Preparation.Space 2)}
    {f : Fin n → Preparation.Space 2 → ℝ} {W : Preparation.Space 2 → Preparation.Space 2}
    (V : PolynomialVectorField) (hW : ∀ z, planeEquiv (W z) = V.toFun (planeEquiv z))
    (h : Preparation.IsBoundaryPiece B f W) :
    (∃ z : Plane, planeEquiv '' B = {z}) ∨
      ∃ A : RegularBoundaryArc, A.image = planeEquiv '' B ∧
        (A.Transverse V ∨ A.Tangent V ∨ ∀ z ∈ A.image, V.toFun z = 0) := by
  rcases h with ⟨z, rfl⟩ | ⟨I, γ, hγ, rfl, _, hdet, hzero⟩
  · exact Or.inl ⟨planeEquiv z, image_singleton⟩
  right
  refine ⟨regularArc hγ, regularArc_image hγ, ?_⟩
  rcases hdet with hneg | heq | hpos
  · exact Or.inl (Or.inr (fun t ht => by
      rw [regularArc_determinant hγ V W hW ht]
      exact hneg t ht))
  · rcases hzero with hzero | hnonzero
    · right; right
      rintro z ⟨t, ht, rfl⟩
      change V.toFun (planeEquiv (γ t)) = 0
      rw [← hW, hzero (γ t) ⟨t, ht, rfl⟩, map_zero]
    · right; left
      intro t ht
      constructor
      · change V.toFun (planeEquiv (γ t)) ≠ 0
        rw [← hW]
        exact fun hz => hnonzero (γ t) ⟨t, ht, rfl⟩
          (planeEquiv.injective (by simpa using hz))
      · rw [regularArc_determinant hγ V W hW ht]
        exact heq t ht
  · exact Or.inl (Or.inl (fun t ht => by
      rw [regularArc_determinant hγ V W hW ht]
      exact hpos t ht))

theorem boundaryEvents_of_pieces {d a : ℕ} (A : PolynomialFieldFamily d a)
    (boundary : Space a → Set Plane) (B : ℕ)
    (c : Space a → ℕ) (piece : ∀ p, Fin (c p) → Set Plane)
    (hbound : ∀ p, c p ≤ B)
    (hcover : ∀ p z, z ∈ boundary p ↔ ∃ j, z ∈ piece p j)
    (hpiece : ∀ p j, (∃ z, piece p j = {z}) ∨
      ∃ arc : RegularBoundaryArc, arc.image = piece p j ∧
        (arc.Transverse (A.field p) ∨ arc.Tangent (A.field p) ∨
          ∀ z ∈ arc.image, (A.field p).toFun z = 0)) :
    Nonempty (BoundaryEvents A boundary (2 * B)) := by
  classical
  let P (p : Space a) := {j : Fin (c p) // ∃ z, piece p j = {z}}
  let Q (p : Space a) := {j : Fin (c p) // ¬ ∃ z, piece p j = {z}}
  have hp (p : Space a) (j : P p) : ∃ z, piece p j.val = {z} := j.property
  choose point hpoint using hp
  have hq (p : Space a) (j : Q p) :
      ∃ arc : RegularBoundaryArc, arc.image = piece p j.val ∧
        (arc.Transverse (A.field p) ∨ arc.Tangent (A.field p) ∨
          ∀ z ∈ arc.image, (A.field p).toFun z = 0) :=
    (hpiece p j.val).resolve_left j.property
  choose arc harc hclass using hq
  let ep (p : Space a) := (Fintype.equivFin (P p)).symm
  let eq (p : Space a) := (Fintype.equivFin (Q p)).symm
  refine ⟨{
    pointCount := fun p => Fintype.card (P p)
    arcCount := fun p => Fintype.card (Q p)
    point := fun p j => point p (ep p j)
    arc := fun p j => arc p (eq p j)
    bounded := ?_
    covers := ?_
    subset := ?_
    classification := fun p j => hclass p (eq p j) }⟩
  · intro p
    have hP : Fintype.card (P p) ≤ c p := by
      simpa [P] using Fintype.card_subtype_le (fun j : Fin (c p) => ∃ z, piece p j = {z})
    have hQ : Fintype.card (Q p) ≤ c p := by
      simpa [Q] using Fintype.card_subtype_le (fun j : Fin (c p) => ¬ ∃ z, piece p j = {z})
    have := hbound p
    omega
  · intro p C _ _ z hz
    obtain ⟨j, hj⟩ := (hcover p z).mp hz.2
    by_cases hjP : ∃ z, piece p j = {z}
    · left
      refine ⟨Fintype.equivFin (P p) ⟨j, hjP⟩, ?_⟩
      have he : ep p (Fintype.equivFin (P p) ⟨j, hjP⟩) = ⟨j, hjP⟩ :=
        (Fintype.equivFin (P p)).symm_apply_apply _
      change point p (ep p (Fintype.equivFin (P p) ⟨j, hjP⟩)) = z
      rw [he]
      exact (Set.mem_singleton_iff.mp ((hpoint p ⟨j, hjP⟩) ▸ hj)).symm
    · right
      apply mem_iUnion.mpr
      refine ⟨Fintype.equivFin (Q p) ⟨j, hjP⟩, ?_⟩
      rw [harc]
      simpa [eq] using hj
  · intro p j z hz
    apply (hcover p z).mpr
    exact ⟨(eq p j).val, (harc p (eq p j)) ▸ hz⟩

theorem frontier_planeFiber {a : ℕ} (R : Set (Space (a + 2))) (p : Space a) (z : Plane) :
    planeCoordinates z ∈ frontier (Preparation.planeFiber R p) ↔
      z ∈ frontier {w : Plane | Fin.append p (planeCoordinates w) ∈ R} := by
  change z ∈ planeEquiv.symm.toHomeomorph ⁻¹' frontier (Preparation.planeFiber R p) ↔ _
  rw [planeEquiv.symm.toHomeomorph.preimage_frontier]
  rfl

@[simp] theorem mem_planeEquiv_image (z : Plane) (B : Set (Preparation.Space 2)) :
    z ∈ planeEquiv '' B ↔ planeCoordinates z ∈ B := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [coordinates_planeEquiv]
  · intro hz
    exact ⟨planeCoordinates z, hz, planeEquiv_coordinates z⟩

theorem scalar_boundary_events_of_finiteness
    (hf : Preparation.UniformBoundaryFiberFiniteness)
    {d a : ℕ} {A : PolynomialFieldFamily d a} (S : ScalarCover A) :
    ∃ N : ℕ, Nonempty (BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N) := by
  classical
  let W : Space (a + 2) → Preparation.Space 2 :=
    fun x => ![MvPolynomial.eval x A.first, MvPolynomial.eval x A.second]
  have hW : ∀ p z, planeEquiv (W (Fin.append p z)) = (A.field p).toFun (planeEquiv z) := by
    intro p z
    change (MvPolynomial.eval (Fin.append p z) A.first,
      MvPolynomial.eval (Fin.append p z) A.second) = _
    simpa only [coordinates_planeEquiv] using (A.evaluation p (planeEquiv z)).symm
  have hWdef : ∀ j, Preparation.GloballySubanalyticOn univ (fun x => W x j) := by
    intro j
    fin_cases j
    · exact polynomial_definable A.first
    · exact polynomial_definable A.second
  obtain ⟨B, hB⟩ := hf a S.count 0 (fun i => (S.piece i).region)
    (fun i => Fin.elim0 i) W (fun i => (S.piece i).region_definable)
    (fun i => Fin.elim0 i) hWdef
  choose c piece hbound hcover _ hpiece using hB
  refine ⟨2 * B, boundaryEvents_of_pieces A _ B c
    (fun p j => planeEquiv '' piece p j) hbound ?_ ?_⟩
  · intro p z
    simp only [mem_ofPred_eq, mem_planeEquiv_image, ← hcover p (planeCoordinates z)]
    rw [S.boundary_actual]
    exact exists_congr (fun j => (frontier_planeFiber (S.piece j).region p z).symm)
  · intro p j
    exact boundaryPiece_representation (A.field p) (hW p) (hpiece p j)

#print axioms scalar_boundary_events_of_finiteness

end Hilbert16.BoundaryPassages

namespace Hilbert16.Blueprint.Packages

/-- Actual physical frontiers inherit the uniform prepared point and arc partition.
Source: 09-subdivision.tex:657–681. -/
theorem scalar_boundary_events_proof {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) :
    ∃ N : ℕ, Nonempty (BoundaryEvents A
      (fun p => {z | Fin.append p (planeCoordinates z) ∈ S.boundary}) N) :=
  BoundaryPassages.scalar_boundary_events_of_finiteness boundary_fiber_finiteness S

#print axioms scalar_boundary_events_proof

end Hilbert16.Blueprint.Packages
