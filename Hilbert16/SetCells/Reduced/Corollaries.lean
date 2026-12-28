import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Analytic.ChangeOrigin
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.Statements
import Hilbert16.SetCells.Reduced.Claims
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Main
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.RSets
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Consequences of the reduced-function induction

Every globally subanalytic set is defined by signs of reduced functions;
hence every definable subset of the line has finite frontier, and definable
functions on open sets are analytic off definable sets with empty interior.
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

/-- Polynomial functions are reduced. -/
theorem R_poly {m : ℕ} (hB : ReducedAlgebra (R m)) (q : MvPolynomial (Fin m) ℝ) :
    R m (fun x => MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hB.const a
  | add p q hp hq => simpa using hB.add _ _ hp hq
  | mul_X p i hp => simpa using hB.mul _ _ hp (hB.coord i)

/-- Clamping a reduced function to `[-1, 1]` keeps it reduced. -/
theorem R_clamp {m : ℕ} (hB : ReducedAlgebra (R m)) {f : Space m → ℝ} (hf : R m f) :
    R m (fun x => max (-1) (min 1 (f x))) := by
  classical
  have h := hB.ite (RSet.lt hB hf (hB.const (-1))) (hB.const (-1))
    (hB.ite (RSet.lt hB (hB.const 1) hf) (hB.const 1) hf)
  refine hB.congr h (fun x => ?_)
  simp only [mem_ofPred_eq]
  by_cases h1 : f x < -1
  · simp only [h1, ite_true]
    rw [min_eq_right (by linarith), max_eq_left h1.le]
  · by_cases h2 : 1 < f x
    · simp only [h1, h2, ite_true, ite_false]
      rw [min_eq_left h2.le, max_eq_right (by norm_num)]
    · simp only [h1, h2, ite_false]
      rw [min_eq_right (not_lt.mp h2), max_eq_right (not_lt.mp h1)]

theorem eval_bind₁_eq {m n : ℕ} (p : Fin n → MvPolynomial (Fin m) ℝ) (q : MvPolynomial (Fin n) ℝ)
    (x : Space m) : MvPolynomial.eval x (MvPolynomial.bind₁ p q) =
      MvPolynomial.eval (fun j => MvPolynomial.eval x (p j)) q :=
  MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℝ) x p q

/-- Preimages of globally subanalytic sets under polynomial maps are defined by
signs of reduced functions. -/
theorem rset_preimage {n : ℕ} {S : Set (Space n)} (hS : GloballySubanalytic S) :
    ∀ (m : ℕ) (p : Fin n → MvPolynomial (Fin m) ℝ),
      RSet (R m) {x : Space m | (fun j => MvPolynomial.eval x (p j)) ∈ S} := by
  induction hS with
  | polynomial q =>
      intro m p
      refine (RSet.pos (R_poly (reduced_all m).2 (MvPolynomial.bind₁ p q))).congr ?_
      ext x
      simp only [mem_ofPred_eq, eval_bind₁_eq]
  | @restrictedGraph k f hf =>
      intro m p
      have hB := (reduced_all m).2
      let g : Fin k → Space m → ℝ := fun i x =>
        max (-1) (min 1 (MvPolynomial.eval x (p (Fin.castSucc i))))
      have hg (i) : R m (g i) := R_clamp hB (R_poly hB _)
      have hgcube : ∀ x, (fun i => g i x) ∈ argumentCube k := by
        intro x i
        simp only [g, abs_le]
        constructor
        · exact le_max_left _ _
        · exact max_le (by norm_num) (min_le_left _ _)
      have hcl : IsClosed (argumentCube k) := by
        have : argumentCube k = ⋂ j, {w : Space k | |w j| ≤ 1} := by
          ext w; simp [argumentCube]
        rw [this]
        exact isClosed_iInter fun j => isClosed_le (continuous_abs.comp (continuous_apply j))
          continuous_const
      have hO : IsOpen {w : Space k | AnalyticAt ℝ f w} := isOpen_analyticAt ℝ f
      have hbdd : Bornology.IsBounded (range fun x i => g i x) := by
        refine isBounded_of_coord 1 ?_
        rintro _ ⟨x, rfl⟩ j
        exact hgcube x j
      have hrange : closure (range fun x i => g i x) ⊆ {w | AnalyticAt ℝ f w} := by
        refine (closure_minimal ?_ hcl).trans (fun w hw => hf w hw)
        rintro _ ⟨x, rfl⟩
        exact hgcube x
      have hh := (reduced_all m).1 k g hg hbdd f _ hO hrange (fun w hw => hw)
      have hcube : RSet (R m) {x : Space m | ∀ i : Fin k,
          |MvPolynomial.eval x (p (Fin.castSucc i))| ≤ 1} := by
        refine (RSet.iInter fun i => RSet.le hB (hB.abs (R_poly hB (p (Fin.castSucc i))))
          (hB.const 1)).congr ?_
        ext x
        simp
      refine (hcube.inter (RSet.zero (hB.sub (R_poly hB (p (Fin.last k))) hh))).congr ?_
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, sub_eq_zero, argumentCube]
      constructor
      · rintro ⟨hc, he⟩
        refine ⟨fun i => by simpa [Fin.init] using hc i, ?_⟩
        rw [he]
        congr 1
        funext i
        simp only [g, Fin.init]
        rw [min_eq_right (abs_le.mp (hc i)).2, max_eq_right (abs_le.mp (hc i)).1]
      · rintro ⟨hc, he⟩
        refine ⟨fun i => by simpa [Fin.init] using hc i, ?_⟩
        rw [he]
        congr 1
        funext i
        have hci : |MvPolynomial.eval x (p (Fin.castSucc i))| ≤ 1 := by simpa [Fin.init] using hc i
        simp only [g, Fin.init]
        rw [min_eq_right (abs_le.mp hci).2, max_eq_right (abs_le.mp hci).1]
  | compl hS ih =>
      intro m p
      exact (ih m p).compl.congr (by ext; simp)
  | inter hS hT ihS ihT =>
      intro m p
      exact ((ihS m p).inter (ihT m p)).congr (by ext; simp)
  | polynomialPreimage hS q ih =>
      intro m p
      refine (ih m (fun j => MvPolynomial.bind₁ p (q j))).congr ?_
      ext x
      simp only [mem_ofPred_eq, eval_bind₁_eq]
  | @projection k S' hS ih =>
      intro m p
      let p' : Fin (k + 1) → MvPolynomial (Fin (m + 1)) ℝ :=
        Fin.snoc (fun j => MvPolynomial.rename Fin.castSucc (p j)) (MvPolynomial.X (Fin.last m))
      have hp' (z : Space (m + 1)) : (fun j => MvPolynomial.eval z (p' j)) =
          (Fin.snoc (fun j => MvPolynomial.eval (Fin.init z) (p j)) (z (Fin.last m)) :
            Space (k + 1)) := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [p']
        · simp only [p', Fin.snoc_castSucc, MvPolynomial.eval_rename]
          rfl
      have h := rset_proj (reduced_all m).2 (ih (m + 1) p')
      refine h.congr ?_
      ext x
      simp only [mem_ofPred_eq, hp', Fin.init_snoc, Fin.snoc_last]

/-- Every globally subanalytic set is defined by signs of reduced functions:
atoms by claims `A` and `B`, complements and intersections directly,
projections by cylinders, polynomial preimages by composing the maps.
Source: refs/lion-rolin-1997-aif-1583.txt:205–210 and 866–880 (§§0.4, 1.0). -/
theorem rset_of_globallySubanalytic {n : ℕ} {S : Set (Space n)} (hS : GloballySubanalytic S) :
    RSet (R n) S := by
  refine (rset_preimage hS n (fun j => MvPolynomial.X j)).congr ?_
  ext x
  simp

/-- A sign-defined subset of the line has finite frontier: it is a finite union
of points and intervals with constant endpoints.
Source: refs/lion-rolin-1997-aif-1583.txt:205–210 (o-minimality from Theorem 1). -/
theorem oMinimalLine_of_reduced : OMinimal.OMinimalLine := by
  intro S hS
  classical
  let e : ℝ → Space 1 := fun t _ => t
  have h := rset_of_globallySubanalytic hS
  obtain ⟨m, D, hD, heq⟩ := exists_rcyl_union reducedAlgebra_zero h
  have hS' : S = ⋃ j, e ⁻¹' D j := by
    ext t
    have := congrArg (fun A : Set (Space 1) => e t ∈ A) heq
    simp only [mem_ofPred_eq, mem_iUnion, eq_iff_iff] at this
    simp only [mem_iUnion, mem_preimage]
    exact this
  have hinit (t : ℝ) : (Fin.init (e t) : Space 0) = 0 := Subsingleton.elim _ _
  have hlast (t : ℝ) : e t (Fin.last 0) = t := rfl
  have hpiece (j : Fin m) : (frontier (e ⁻¹' D j)).Finite := by
    obtain ⟨B, _, hshape⟩ := hD j
    by_cases hB : (0 : Space 0) ∈ B
    · rcases hshape with h | ⟨φ, _, h⟩ | ⟨φ, _, h⟩ | ⟨ψ, _, h⟩ | ⟨φ, ψ, _, _, hlt, h⟩
      · have : e ⁻¹' D j = univ := by
          ext t
          simp only [mem_preimage, h, mem_ofPred_eq, mem_univ, iff_true]
          rw [hinit]; exact hB
        rw [this, frontier_univ]; exact finite_empty
      · have : e ⁻¹' D j = {φ 0} := by
          ext t
          simp only [mem_preimage, h, mem_ofPred_eq, mem_singleton_iff]
          rw [hinit, hlast]; exact ⟨fun h' => h'.2, fun h' => ⟨hB, h'⟩⟩
        rw [this]
        exact (finite_singleton _).subset (frontier_subset_closure.trans closure_singleton.subset)
      · have : e ⁻¹' D j = Ioi (φ 0) := by
          ext t
          simp only [mem_preimage, h, mem_ofPred_eq, mem_Ioi]
          rw [hinit, hlast]; exact ⟨fun h' => h'.2, fun h' => ⟨hB, h'⟩⟩
        rw [this, frontier_Ioi]; exact finite_singleton _
      · have : e ⁻¹' D j = Iio (ψ 0) := by
          ext t
          simp only [mem_preimage, h, mem_ofPred_eq, mem_Iio]
          rw [hinit, hlast]; exact ⟨fun h' => h'.2, fun h' => ⟨hB, h'⟩⟩
        rw [this, frontier_Iio]; exact finite_singleton _
      · have : e ⁻¹' D j = Ioo (φ 0) (ψ 0) := by
          ext t
          simp only [mem_preimage, h, mem_ofPred_eq, mem_Ioo]
          rw [hinit, hlast]; exact ⟨fun h' => h'.2, fun h' => ⟨hB, h'⟩⟩
        rw [this, frontier_Ioo (hlt 0 hB)]; exact (finite_singleton _).insert _
    · have : e ⁻¹' D j = ∅ := by
        ext t
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        intro ht
        rcases hshape with h | ⟨φ, _, h⟩ | ⟨φ, _, h⟩ | ⟨ψ, _, h⟩ | ⟨φ, ψ, _, _, _, h⟩ <;>
          rw [h] at ht <;> simp only [mem_ofPred_eq] at ht <;> rw [hinit] at ht
        · exact hB ht
        · exact hB ht.1
        · exact hB ht.1
        · exact hB ht.1
        · exact hB ht.1
      rw [this, frontier_empty]; exact finite_empty
  rw [hS']
  refine (Set.finite_iUnion hpiece).subset ?_
  intro t ht
  rw [frontier, closure_iUnion_of_finite] at ht
  obtain ⟨hcl, hint⟩ := ht
  obtain ⟨j, hj⟩ := mem_iUnion.mp hcl
  refine mem_iUnion.mpr ⟨j, hj, fun hji => hint ?_⟩
  exact interior_mono (subset_iUnion (fun j => e ⁻¹' D j) j) hji

end Hilbert16.SetCells.Reduced
