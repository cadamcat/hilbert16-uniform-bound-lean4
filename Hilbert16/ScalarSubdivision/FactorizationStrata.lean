import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ComplexRootGraphs
import Hilbert16.ScalarSubdivision.ComplexRoots
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.PolynomialRoots
import Hilbert16.ScalarSubdivision.RootBranches
import Hilbert16.ScalarSubdivision.RootFactorization
/-! # Definable strata for exact denominator factorizations -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem complexCoefficientEvaluation_polynomials {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    ∃ R I : MvPolynomial (Fin n) ℝ, ∀ x : Space n,
      MvPolynomial.eval x R = (MvPolynomial.eval (fun i => (x i : ℂ)) f).re ∧
      MvPolynomial.eval x I = (MvPolynomial.eval (fun i => (x i : ℂ)) f).im := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c.re, MvPolynomial.C c.im, fun _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨Rf, If, hf⟩ := hf
    obtain ⟨Rg, Ig, hg⟩ := hg
    exact ⟨Rf + Rg, If + Ig, fun x => by simp [← (hf x).1, ← (hf x).2,
      ← (hg x).1, ← (hg x).2]⟩
  | mul_X f i hf =>
    obtain ⟨R, I, h⟩ := hf
    exact ⟨R * MvPolynomial.X i, I * MvPolynomial.X i, fun x => by
      simp [← (h x).1, ← (h x).2, Complex.mul_re, Complex.mul_im]⟩

theorem complexCoefficient_zero_definable {n : ℕ} (f : MvPolynomial (Fin n) ℂ) :
    GloballySubanalytic {x : Space n | MvPolynomial.eval (fun i => (x i : ℂ)) f = 0} := by
  obtain ⟨R, I, h⟩ := complexCoefficientEvaluation_polynomials f
  convert (globallySubanalytic_polynomial_eq R).inter (globallySubanalytic_polynomial_eq I) using 1
  ext x
  simp only [mem_setOf_eq, mem_inter_iff, (h x).1, (h x).2,
    Complex.ext_iff, Complex.zero_re, Complex.zero_im]

def factorizationPolynomial {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (q : ℕ) :
    MvPolynomial (Fin (n + (q + q) + 1 + 1)) ℂ :=
  MvPolynomial.rename
      (Fin.snoc (fun i => (Fin.castAdd (q + q) i).castSucc.castSucc)
        (Fin.last (n + (q + q) + 1)))
      (MvPolynomial.map Complex.ofRealHom f) -
    MvPolynomial.X (Fin.last (n + (q + q))).castSucc *
      ∏ i : Fin q,
        (MvPolynomial.X (Fin.last (n + (q + q) + 1)) -
          (MvPolynomial.X (Fin.natAdd n (Fin.castAdd q i)).castSucc.castSucc +
            MvPolynomial.X (Fin.natAdd n (Fin.natAdd q i)).castSucc.castSucc *
              MvPolynomial.C Complex.I))

theorem eval_factorizationPolynomial {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ)
    (q : ℕ) (y : Space (n + (q + q))) (b t : ℝ) :
    MvPolynomial.eval (fun i => ((Fin.snoc (Fin.snoc y b) t :
      Space (n + (q + q) + 1 + 1)) i : ℂ))
      (factorizationPolynomial f q) =
      MvPolynomial.eval₂ Complex.ofRealHom
        (Fin.snoc (fun i => (y (Fin.castAdd (q + q) i) : ℂ)) (t : ℂ)) f -
        (b : ℂ) * ∏ i : Fin q,
          ((t : ℂ) - ((y (Fin.natAdd n (Fin.castAdd q i)) : ℂ) +
            (y (Fin.natAdd n (Fin.natAdd q i)) : ℂ) * Complex.I)) := by
  let idx : Fin (n + 1) → Fin (n + (q + q) + 1 + 1) :=
    Fin.snoc (fun j => (Fin.castAdd (q + q) j).castSucc.castSucc)
      (Fin.last (n + (q + q) + 1))
  have hinput : (fun i : Fin (n + 1) => ((Fin.snoc (Fin.snoc y b) t :
        Space (n + (q + q) + 1 + 1))
        (idx i) : ℂ)) =
      Fin.snoc (fun i => (y (Fin.castAdd (q + q) i) : ℂ)) (t : ℂ) := by
    funext i
    exact Fin.lastCases (by simp [idx]) (fun j => by simp [idx]) i
  change MvPolynomial.eval _ (MvPolynomial.rename idx _ - _) = _
  simp only [map_sub, MvPolynomial.eval_rename,
    Function.comp_def, hinput, MvPolynomial.eval_map, MvPolynomial.eval_mul,
    MvPolynomial.eval_X, Fin.snoc_castSucc, Fin.snoc_last]
  congr 2
  change (MvPolynomial.eval₂Hom (RingHom.id ℂ) _)
      (∏ i : Fin q, _) = _
  rw [map_prod]
  simp only [MvPolynomial.coe_eval₂Hom, map_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, Fin.snoc_castSucc, Fin.snoc_last,
    RingHom.id_apply]

def factorizationRelation {n : ℕ} (f : MvPolynomial (Fin (n + 1)) ℝ) (q : ℕ) :
    Set (Space (n + (q + q))) :=
  {y | ∃ b : ℝ, b ≠ 0 ∧ ∀ t : ℝ,
    MvPolynomial.eval₂ Complex.ofRealHom
      (Fin.snoc (fun i => (y (Fin.castAdd (q + q) i) : ℂ)) (t : ℂ)) f =
      (b : ℂ) * ∏ i : Fin q,
        ((t : ℂ) - ((y (Fin.natAdd n (Fin.castAdd q i)) : ℂ) +
          (y (Fin.natAdd n (Fin.natAdd q i)) : ℂ) * Complex.I))}

theorem factorizationRelation_definable {n : ℕ}
    (f : MvPolynomial (Fin (n + 1)) ℝ) (q : ℕ) :
    GloballySubanalytic (factorizationRelation f q) := by
  have hzero := complexCoefficient_zero_definable (factorizationPolynomial f q)
  have hall := hzero.compl.projection.compl
  have hb := globallySubanalytic_polynomial_ne
    (MvPolynomial.X (Fin.last (n + (q + q))) :
      MvPolynomial (Fin (n + (q + q) + 1)) ℝ)
  have h := (hb.inter hall).projection
  convert h using 1
  ext y
  simp only [factorizationRelation, mem_setOf_eq, mem_inter_iff, mem_compl_iff,
    MvPolynomial.eval_X, Fin.snoc_last, not_exists, not_not, eval_factorizationPolynomial,
    sub_eq_zero]

#print axioms factorizationRelation_definable

theorem factorization_of_real_evaluations (P : Polynomial ℝ) {q : ℕ}
    (root : Fin q → ℂ) (b : ℝ) (hb : b ≠ 0)
    (h : ∀ t : ℝ, P.eval₂ Complex.ofRealHom (t : ℂ) =
      (b : ℂ) * ∏ i, ((t : ℂ) - root i)) :
    P ≠ 0 ∧ q = P.natDegree ∧
      P.map Complex.ofRealHom = Polynomial.C (P.leadingCoeff : ℂ) *
        ∏ i, (Polynomial.X - Polynomial.C (root i)) := by
  classical
  let Q : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (root i))
  have hQ : Q.Monic := Polynomial.monic_prod_X_sub_C root Finset.univ
  have heq : P.map Complex.ofRealHom = Polynomial.C (b : ℂ) * Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t, rfl⟩
    change (P.map Complex.ofRealHom).eval (t : ℂ) =
      (Polynomial.C (b : ℂ) * Q).eval (t : ℂ)
    rw [Polynomial.eval_map, h t, Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    change (∏ i, ((t : ℂ) - root i)) =
      (Polynomial.evalRingHom (t : ℂ)) (∏ i, (Polynomial.X - Polynomial.C (root i)))
    rw [map_prod]
    simp
  have hlead : (P.leadingCoeff : ℂ) = (b : ℂ) := by
    calc
      (P.leadingCoeff : ℂ) = (P.map Complex.ofRealHom).leadingCoeff := by
        simp [Polynomial.leadingCoeff_map]
      _ = (b : ℂ) := by rw [heq, hQ.leadingCoeff_C_mul]
  have hP : P ≠ 0 := by
    intro hzero
    have : (b : ℂ) = 0 := by simpa only [hzero, Polynomial.leadingCoeff_zero,
      Complex.ofReal_zero] using hlead.symm
    exact hb (Complex.ofReal_eq_zero.mp this)
  have hdeg : P.natDegree = q := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f := Complex.ofRealHom)
        Complex.ofReal_injective P,
      heq, Polynomial.natDegree_C_mul (by exact_mod_cast hb)]
    simp only [Q, Polynomial.natDegree_finsetProd_X_sub_C_eq_card,
      Finset.card_univ, Fintype.card_fin]
  exact ⟨hP, hdeg.symm, by rw [hlead]; exact heq⟩

def activeRootBase {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (j : RootFactorizationIndex G) : Set (Space n) :=
  {p | ∀ i, p ∈ G.base (j.2 i)}

def rootCoordinateTuple {n : ℕ} {f : MvPolynomial (Fin (n + 1)) ℝ}
    (G : ComplexAnalyticRootGraphs f) (j : RootFactorizationIndex G) :
    Fin (j.1.val + j.1.val) → Space n → ℝ :=
  Fin.append (fun i p => (G.value (j.2 i) p).re) (fun i p => (G.value (j.2 i) p).im)

theorem rootFactorizationBase_iff_relation {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (G : ComplexAnalyticRootGraphs f)
    (j : RootFactorizationIndex G) (p : Space n) :
    p ∈ rootFactorizationBase G j ↔ p ∈ activeRootBase G j ∧
      Fin.append p (fun i => rootCoordinateTuple G j i p) ∈ factorizationRelation f j.1.val := by
  let y : Space (n + (j.1.val + j.1.val)) :=
    Fin.append p (fun i => rootCoordinateTuple G j i p)
  have htuple (b t : ℝ) :
      (MvPolynomial.eval₂ Complex.ofRealHom
        (Fin.snoc (fun i => (p i : ℂ)) (t : ℂ)) f =
          (b : ℂ) * ∏ i, ((t : ℂ) - G.value (j.2 i) p)) ↔
      MvPolynomial.eval₂ Complex.ofRealHom
        (Fin.snoc (fun i => (y (Fin.castAdd (j.1.val + j.1.val) i) : ℂ)) (t : ℂ)) f =
        (b : ℂ) * ∏ i : Fin j.1.val,
          ((t : ℂ) - ((y (Fin.natAdd n (Fin.castAdd j.1.val i)) : ℂ) +
            (y (Fin.natAdd n (Fin.natAdd j.1.val i)) : ℂ) * Complex.I)) := by
    simp only [y, Fin.append_left, Fin.append_right, rootCoordinateTuple, Complex.re_add_im]
  constructor
  · intro hp
    refine ⟨hp.2.2.1, (fiberPolynomial f p).leadingCoeff,
      Polynomial.leadingCoeff_ne_zero.mpr hp.1, ?_⟩
    intro t
    exact (htuple _ t).mp (rootFactorizationBase_eval G j p hp (t : ℂ))
  · rintro ⟨hactive, b, hb, hvalues⟩
    have hvalues' (t : ℝ) : (fiberPolynomial f p).eval₂ Complex.ofRealHom (t : ℂ) =
        (b : ℂ) * ∏ i, ((t : ℂ) - G.value (j.2 i) p) := by
      rw [eval₂_fiberPolynomial_complex]
      exact (htuple b t).mpr (hvalues t)
    obtain ⟨hP, hdegree, hfactor⟩ := factorization_of_real_evaluations
      (fiberPolynomial f p) (fun i => G.value (j.2 i) p) b hb hvalues'
    exact ⟨hP, hdegree, hactive, hfactor⟩

theorem rootFactorizationBase_definable {n : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℝ} (G : ComplexAnalyticRootGraphs f)
    (j : RootFactorizationIndex G) : GloballySubanalytic (rootFactorizationBase G j) := by
  have hB : GloballySubanalytic (activeRootBase G j) :=
    globallySubanalytic_forall_fin _ (fun i => globallySubanalyticOn_domain
      (G.real_definable (j.2 i)))
  have hf (i : Fin (j.1.val + j.1.val)) :
      GloballySubanalyticOn (activeRootBase G j) (rootCoordinateTuple G j i) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [rootCoordinateTuple, Fin.append_left] using
        globallySubanalyticOn_mono (G.value_re_definable (j.2 k)) hB
        (fun _ hp => hp k)
    · simpa only [rootCoordinateTuple, Fin.append_right] using
        globallySubanalyticOn_mono (G.value_im_definable (j.2 k)) hB
        (fun _ hp => hp k)
  have h := globallySubanalytic_tuple_preimage hB (rootCoordinateTuple G j) hf
    (factorizationRelation_definable f j.1.val)
  convert h using 1
  ext p
  exact rootFactorizationBase_iff_relation G j p

#print axioms factorization_of_real_evaluations
#print axioms rootFactorizationBase_definable

end Hilbert16.ScalarSubdivision
