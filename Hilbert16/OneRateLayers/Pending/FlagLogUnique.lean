import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
/-!
# Uniqueness of solutions of the triangular logarithm system
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m k : ℕ}

private lemma flagLogStep_eq_of_agree
    (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) (hfree : ∀ l, L (F.freeNode l) = lam l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i)
    (v : Fin m → ℂ) (i : Fin m)
    (hv : ∀ j : Fin m, i < j → v j = L j) :
    flagLogStep F B lam v i = L i := by
  unfold flagLogStep
  split_ifs with h
  · have hchoose : F.freeNode (Classical.choose h) = i := Classical.choose_spec h
    exact (hfree (Classical.choose h)).symm.trans (congrArg L hchoose)
  · rw [hdep i h]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ≤ i
    · have hzero : F.coefficient i j = 0 := F.triangular i j hj
      rw [hzero]
      simp
    · have hlt : i < j := lt_of_not_ge hj
      rw [hv j hlt]

private lemma flagLogStep_iterate_eq
    (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) (hfree : ∀ l, L (F.freeNode l) = lam l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i) :
    ∀ (d : ℕ) (i : Fin m), m ≤ d + i.val → (flagLogStep F B lam)^[d] 0 i = L i := by
  intro d
  induction d with
  | zero =>
    intro i hle
    omega
  | succ d ih =>
    intro i hle
    rw [Function.iterate_succ_apply']
    apply flagLogStep_eq_of_agree F B lam L hfree hdep
    intro j hj
    apply ih j
    omega

/-- Any solution of the triangular logarithm system is the computed one. -/
theorem flagLogVector_unique (F : FlagSignature m k) (B : ComplexSpace m) (lam : ComplexSpace k)
    (L : Fin m → ℂ) (hfree : ∀ l, L (F.freeNode l) = lam l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i) :
    L = flagLogVector F B lam := by
  funext i
  apply Eq.symm
  unfold flagLogVector
  apply flagLogStep_iterate_eq F B lam L hfree hdep
  omega

end Hilbert16.OneRateLayers
