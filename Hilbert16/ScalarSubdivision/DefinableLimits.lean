import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
/-! # Definability of scalar limits by quantified neighborhoods -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Preparation
open scoped Topology

theorem globallySubanalytic_imp {n : ℕ} {S T : Set (Space n)}
    (hS : GloballySubanalytic S) (hT : GloballySubanalytic T) :
    GloballySubanalytic {x | x ∈ S → x ∈ T} := by
  classical
  convert globallySubanalytic_union hS.compl hT using 1
  ext x
  simp only [mem_setOf_eq, mem_union, mem_compl_iff]
  tauto

theorem globallySubanalytic_forall_last {n : ℕ} {S : Set (Space (n + 1))}
    (hS : GloballySubanalytic S) :
    GloballySubanalytic {x : Space n | ∀ t : ℝ, Fin.snoc x t ∈ S} := by
  classical
  convert hS.compl.projection.compl using 1
  ext x
  simp

/-- The graph of finite punctured limits of a definable scalar family. -/
theorem globallySubanalytic_limit_graph {n : ℕ} {f : Space (n + 1) → ℝ}
    (hf : GloballySubanalyticOn univ f) :
    GloballySubanalytic {q : Space (n + 1) |
      Tendsto (fun t => f (Fin.snoc (Fin.init q) t)) (𝓝[≠] (0 : ℝ))
        (𝓝 (q (Fin.last n)))} := by
  let yi : Fin (n + 1 + 1 + 1 + 1) := (Fin.last n).castSucc.castSucc.castSucc
  let ei : Fin (n + 1 + 1 + 1 + 1) := (Fin.last (n + 1)).castSucc.castSucc
  let di : Fin (n + 1 + 1 + 1 + 1) := (Fin.last (n + 1 + 1)).castSucc
  let ti : Fin (n + 1 + 1 + 1 + 1) := Fin.last (n + 1 + 1 + 1)
  let ψ : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1 + 1 + 1)) ℝ :=
    Fin.snoc (fun i => MvPolynomial.X i.castSucc.castSucc.castSucc.castSucc)
      (MvPolynomial.X ti)
  have heval (q : Space (n + 1 + 1 + 1 + 1)) :
      (fun i => MvPolynomial.eval q (ψ i)) =
        Fin.snoc (fun i => q i.castSucc.castSucc.castSucc.castSucc) (q ti) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ψ]
  have hcomp := globallySubanalyticOn_polynomial_preimage hf ψ
  simp only [heval, mem_univ, setOf_true] at hcomp
  let E : MvPolynomial (Fin (n + 1 + 1 + 1 + 1 + 1)) ℝ :=
    MvPolynomial.X ei.castSucc
  let Y : MvPolynomial (Fin (n + 1 + 1 + 1 + 1 + 1)) ℝ :=
    MvPolynomial.X yi.castSucc
  let V : MvPolynomial (Fin (n + 1 + 1 + 1 + 1 + 1)) ℝ :=
    MvPolynomial.X (Fin.last (n + 1 + 1 + 1 + 1))
  have herr := globallySubanalytic_tuple_preimage
    (globallySubanalytic_univ (n + 1 + 1 + 1 + 1))
    (fun _ : Fin 1 => fun q => f (Fin.snoc
      (fun i => q i.castSucc.castSucc.castSucc.castSucc) (q ti)))
    (fun _ => hcomp)
    ((GloballySubanalytic.polynomial (E + (V - Y))).inter
      (GloballySubanalytic.polynomial (E - (V - Y))))
  simp only [mem_univ, true_and, mem_inter_iff, mem_setOf_eq,
    E, V, Y, MvPolynomial.eval_add, map_sub, MvPolynomial.eval_X,
    Fin.append_right_eq_snoc, Fin.snoc_castSucc, Fin.snoc_last] at herr
  have hnear := (globallySubanalytic_polynomial_ne
    (MvPolynomial.X ti : MvPolynomial (Fin (n + 1 + 1 + 1 + 1)) ℝ)).inter
    ((GloballySubanalytic.polynomial (MvPolynomial.X di + MvPolynomial.X ti)).inter
      (GloballySubanalytic.polynomial (MvPolynomial.X di - MvPolynomial.X ti)))
  simp only [mem_inter_iff, mem_setOf_eq, MvPolynomial.eval_X,
    MvPolynomial.eval_add, map_sub] at hnear
  have htest := globallySubanalytic_forall_last (globallySubanalytic_imp hnear herr)
  have hdelta := ((GloballySubanalytic.polynomial
    (MvPolynomial.X (Fin.last (n + 1 + 1)) :
      MvPolynomial (Fin (n + 1 + 1 + 1)) ℝ)).inter htest).projection
  have hε := globallySubanalytic_imp
    (GloballySubanalytic.polynomial (MvPolynomial.X (Fin.last (n + 1)) :
      MvPolynomial (Fin (n + 1 + 1)) ℝ)) hdelta
  have hall := globallySubanalytic_forall_last hε
  simp only [mem_setOf_eq, mem_inter_iff, MvPolynomial.eval_X,
    yi, ei, di, ti, Fin.snoc_castSucc, Fin.snoc_last] at hall
  convert hall using 1
  ext q
  simp only [mem_setOf_eq, Fin.init_def]
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [mem_compl_iff, mem_singleton_iff, Real.dist_eq, sub_zero]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have hclose : |t| < δ := abs_lt.mpr ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
    have hsmall := abs_lt.mp (h ht.1 hclose)
    exact ⟨by linarith [hsmall.1], by linarith [hsmall.2]⟩
  · intro h ε hε
    obtain ⟨δ, hδ, h⟩ := h ε hε
    refine ⟨δ, hδ, fun t ht hclose => ?_⟩
    obtain ⟨htl, htr⟩ := abs_lt.mp hclose
    have hsmall := h t ⟨ht, by linarith, by linarith⟩
    exact abs_lt.mpr ⟨by linarith [hsmall.1], by linarith [hsmall.2]⟩

#print axioms globallySubanalytic_limit_graph

end Hilbert16.ScalarSubdivision
