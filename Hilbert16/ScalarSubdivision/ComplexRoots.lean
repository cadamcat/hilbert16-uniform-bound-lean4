import Mathlib.Analysis.Complex.Polynomial.Basic
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.PolynomialRoots
/-! # Definable complex polynomial root relations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

def complexAssignment {n : ℕ} (q : Space (n + 1 + 1)) : Fin (n + 1) → ℂ :=
  Fin.snoc (fun i => (q i.castSucc.castSucc : ℂ))
    ((q (Fin.last n).castSucc : ℂ) + (q (Fin.last (n + 1)) : ℂ) * Complex.I)

def realSlot {n : ℕ} (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1 + 1)) ℝ :=
  MvPolynomial.X i.castSucc

def imaginarySlot {n : ℕ} (i : Fin (n + 1)) : MvPolynomial (Fin (n + 1 + 1)) ℝ :=
  if i = Fin.last n then MvPolynomial.X (Fin.last (n + 1)) else 0

theorem complexAssignment_re {n : ℕ} (q : Space (n + 1 + 1)) (i : Fin (n + 1)) :
    (complexAssignment q i).re = MvPolynomial.eval q (realSlot i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [complexAssignment, realSlot]

theorem complexAssignment_im {n : ℕ} (q : Space (n + 1 + 1)) (i : Fin (n + 1)) :
    (complexAssignment q i).im = MvPolynomial.eval q (imaginarySlot i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [complexAssignment, imaginarySlot]

theorem complexEvaluation_polynomials {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    ∃ R I : MvPolynomial (Fin (n + 1 + 1)) ℝ, ∀ q : Space (n + 1 + 1),
      MvPolynomial.eval q R = (MvPolynomial.eval₂ Complex.ofRealHom (complexAssignment q) f).re ∧
      MvPolynomial.eval q I = (MvPolynomial.eval₂ Complex.ofRealHom (complexAssignment q) f).im := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨MvPolynomial.C c, 0, fun q => by simp⟩
  | add f g hf hg =>
    obtain ⟨Rf, If, hf⟩ := hf
    obtain ⟨Rg, Ig, hg⟩ := hg
    refine ⟨Rf + Rg, If + Ig, ?_⟩
    intro q
    simp only [MvPolynomial.eval_add, MvPolynomial.eval₂_add, Complex.add_re, Complex.add_im]
    rw [(hf q).1, (hf q).2, (hg q).1, (hg q).2]
    exact ⟨rfl, rfl⟩
  | mul_X f i hf =>
    obtain ⟨Rf, If, hf⟩ := hf
    refine ⟨Rf * realSlot i - If * imaginarySlot i,
      Rf * imaginarySlot i + If * realSlot i, ?_⟩
    intro q
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, map_sub,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Complex.mul_re, Complex.mul_im,
      complexAssignment_re, complexAssignment_im]
    rw [(hf q).1, (hf q).2]
    exact ⟨rfl, rfl⟩

def complexRootRelation {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Set (Space (n + 1 + 1)) :=
  {q | Fin.init (Fin.init q) ∈ polynomialNonzeroBase f ∧
    MvPolynomial.eval₂ Complex.ofRealHom (complexAssignment q) f = 0}

theorem complexRootRelation_definable {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) :
    GloballySubanalytic (complexRootRelation f) := by
  obtain ⟨R, I, hRI⟩ := complexEvaluation_polynomials f
  have hbase := (polynomialNonzeroBase_definable f).polynomialPreimage
    (fun i => MvPolynomial.X i.castSucc.castSucc)
  simp_rw [MvPolynomial.eval_X] at hbase
  have heq : complexRootRelation f =
      {q : Space (n + 1 + 1) | Fin.init (Fin.init q) ∈ polynomialNonzeroBase f ∧
        MvPolynomial.eval q R = 0 ∧ MvPolynomial.eval q I = 0} := by
    ext q
    simp only [complexRootRelation, mem_setOf_eq, (hRI q).1, (hRI q).2,
      Complex.ext_iff, Complex.zero_re, Complex.zero_im]
  rw [heq]
  exact hbase.inter ((globallySubanalytic_polynomial_eq R).inter
    (globallySubanalytic_polynomial_eq I))

#print axioms complexEvaluation_polynomials
#print axioms complexRootRelation_definable

theorem eval₂_fiberPolynomial_complex {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) (z : ℂ) :
    (fiberPolynomial f p).eval₂ Complex.ofRealHom z =
      MvPolynomial.eval₂ Complex.ofRealHom (Fin.snoc (fun i => (p i : ℂ)) z) f := by
  change (Polynomial.eval₂RingHom Complex.ofRealHom z)
    (MvPolynomial.eval₂ Polynomial.C _ f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (Polynomial.eval₂RingHom Complex.ofRealHom z).comp Polynomial.C =
      Complex.ofRealHom := by
    ext c
    simp
  have hg : (Polynomial.eval₂RingHom Complex.ofRealHom z) ∘
      Fin.snoc (fun i => Polynomial.C (p i)) Polynomial.X =
      Fin.snoc (fun i => (p i : ℂ)) z := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [hc, hg]

theorem finite_complexFiberRoots {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) (hp : p ∈ polynomialNonzeroBase f) :
    {z : ℂ | MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun i => (p i : ℂ)) z) f = 0}.Finite := by
  have hpmap : (fiberPolynomial f p).map Complex.ofRealHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofReal_injective).mpr hp
  have h := Polynomial.finite_setOfPred_isRoot hpmap
  simpa only [Polynomial.IsRoot, Polynomial.eval_map, eval₂_fiberPolynomial_complex] using h

theorem complexAssignment_snoc {n : ℕ} (p : Space n) (u v : ℝ) :
    complexAssignment (Fin.snoc (Fin.snoc p u) v) =
      Fin.snoc (fun i => (p i : ℂ)) ((u : ℂ) + (v : ℂ) * Complex.I) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [complexAssignment]

theorem mem_complexRootRelation_snoc {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (p : Space n) (u v : ℝ) :
    Fin.snoc (Fin.snoc p u) v ∈ complexRootRelation f ↔
      p ∈ polynomialNonzeroBase f ∧
        MvPolynomial.eval₂ Complex.ofRealHom
          (Fin.snoc (fun i => (p i : ℂ)) ((u : ℂ) + (v : ℂ) * Complex.I)) f = 0 := by
  simp only [complexRootRelation, mem_setOf_eq, Fin.init_snoc, complexAssignment_snoc]

theorem complexRootRelation_finite_fibers {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (q : Space (n + 1)) :
    {v : ℝ | Fin.snoc q v ∈ complexRootRelation f}.Finite := by
  classical
  let p := Fin.init q
  let u := q (Fin.last n)
  have hq : q = Fin.snoc p u := (Fin.snoc_init_self q).symm
  by_cases hp : p ∈ polynomialNonzeroBase f
  · have hfinite := finite_complexFiberRoots f p hp
    have hinj : Function.Injective (fun v : ℝ => (u : ℂ) + (v : ℂ) * Complex.I) := by
      intro v w h
      have hi := congrArg Complex.im h
      simpa using hi
    have hpre := hfinite.preimage hinj.injOn
    apply hpre.subset
    intro v hv
    have hmem : Fin.snoc (Fin.snoc p u) v ∈ complexRootRelation f := by
      simpa only [mem_setOf_eq, hq] using hv
    exact ((mem_complexRootRelation_snoc f p u v).mp hmem).2
  · have heq : {v : ℝ | Fin.snoc q v ∈ complexRootRelation f} = ∅ := by
      ext v
      simp only [mem_setOf_eq, hq, mem_complexRootRelation_snoc, hp, false_and,
        mem_empty_iff_false]
    rw [heq]
    exact finite_empty

theorem complexPolynomialImaginaryRootGraphs {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) :
    Nonempty (FiniteAnalyticGraphs (complexRootRelation f)) :=
  finiteAnalyticGraphs (complexRootRelation_definable f) (complexRootRelation_finite_fibers f)

#print axioms finite_complexFiberRoots
#print axioms complexRootRelation_finite_fibers
#print axioms complexPolynomialImaginaryRootGraphs

end Hilbert16.ScalarSubdivision
