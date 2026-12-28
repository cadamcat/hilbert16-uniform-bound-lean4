import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
/-!
# Real principal logarithms are the chart logarithms
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

private theorem triangular_iterates_agree_above_rank {I α : Type*}
    (rank : I → ℕ) (step : (I → α) → I → α)
    (hloc : ∀ f g i, (∀ j, rank j < rank i → f j = g j) → step f i = step g i)
    (u v : I → α) :
    ∀ r i, rank i = r → ∀ p q, r < p → r < q →
      (step^[p] u) i = (step^[q] v) i := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro i hir p q hp hq
    cases p with
    | zero => omega
    | succ p =>
      cases q with
      | zero => omega
      | succ q =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        apply hloc
        intro j hj
        have hjr : rank j < r := by rw [← hir]; exact hj
        exact ih (rank j) hjr j rfl p q (by omega) (by omega)

private theorem flagLogStep_local {m k : ℕ} (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) (f g : Fin m → ℂ) (i : Fin m)
    (hfg : ∀ j, m - 1 - j.val < m - 1 - i.val → f j = g j) :
    flagLogStep F B lam f i = flagLogStep F B lam g i := by
  classical
  unfold flagLogStep
  by_cases hfree : i ∈ Set.range F.freeNode
  · simp [hfree]
  · simp only [dif_neg hfree]
    apply congrArg (fun z : ℂ => z + B i)
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hji : j ≤ i
    · rw [F.triangular i j hji]
      simp
    · have hij : i < j := lt_of_not_ge hji
      have hrank : m - 1 - j.val < m - 1 - i.val := by omega
      rw [hfg j hrank]

private theorem flagLogVector_unique_local (F : FlagSignature m k)
    (B : ComplexSpace m) (lam : ComplexSpace k) (L : Fin m → ℂ)
    (hfree : ∀ l, L (F.freeNode l) = lam l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      L i = ∑ j, (F.coefficient i j : ℂ) * Complex.exp (L j) + B i) :
    L = flagLogVector F B lam := by
  classical
  let T : (Fin m → ℂ) → Fin m → ℂ := flagLogStep F B lam
  have hloc : ∀ f g i, (∀ j, m - 1 - j.val < m - 1 - i.val → f j = g j) →
      T f i = T g i := by
    intro f g i hfg
    exact flagLogStep_local F B lam f g i hfg
  have hfix : T L = L := by
    funext i
    by_cases hi : i ∈ Set.range F.freeNode
    · rcases Set.mem_range.mp hi with ⟨l, rfl⟩
      have hfreeNode : F.freeNode l ∈ Set.range F.freeNode := ⟨l, rfl⟩
      calc
        flagLogStep F B lam L (F.freeNode l) = lam l := by
          simp [flagLogStep, hfreeNode]
        _ = L (F.freeNode l) := (hfree l).symm
    · simpa [T, flagLogStep, hi] using (hdep i hi).symm
  have hiter : ∀ d, T^[d] L = L := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      funext i
      rw [Function.iterate_succ_apply', ih]
      exact congrFun hfix i
  funext i
  change L i = (T^[m] (0 : Fin m → ℂ)) i
  have hstable : (T^[m] (0 : Fin m → ℂ)) i = (T^[m] L) i :=
    triangular_iterates_agree_above_rank (fun j : Fin m => m - 1 - j.val)
      T hloc 0 L (m - 1 - i.val) i rfl m m (by omega) (by omega)
  calc
    L i = (T^[m] L) i := by rw [hiter m]
    _ = (T^[m] (0 : Fin m → ℂ)) i := hstable.symm

/- Proof sketch. Use the logarithms of the positive real scales as a solution of the triangular logarithm system. The free equations follow from `C.free_identity` after splitting `x` as `Fin.append t S`, and `Complex.ofReal_log`. The dependent equations follow from `C.dependency`, `Complex.exp_ofReal`, positivity of the scales, and `E.real_agreement`. A finite triangular iteration argument identifies this solution with `flagLogVector`. -/
/-- At a complexified real packet point the real principal logarithms are the real logarithms of the chart scales. -/
theorem flagLogarithms_real (E : FlagChartExtension C) {V : Set (Space k)}
    (hV : V ⊆ C.freeDomain) {x : Space (n + k)} (hx : x ∈ flagRealDomain E V) (i : Fin m) :
    flagLogarithms E none (complexify x) i = (Real.log (C.scale x i) : ℂ) := by
  classical
  let t : Space n := fun j => x (Fin.castAdd k j)
  let S : Space k := fun j => x (Fin.natAdd n j)
  have ht : t ∈ Metric.ball b E.radius := hx.1
  have htD : t ∈ C.ordinaryDomain :=
    E.ball_inside (Metric.ball_subset_closedBall ht)
  have hS : S ∈ C.freeDomain := hV hx.2
  have happ : Fin.append t S = x := Fin.append_castAdd_natAdd
  have hscale_pos : ∀ j, 0 < C.scale x j := by
    intro j
    simpa [happ] using C.positive t htD S hS j
  have hfree_scale : ∀ l, C.scale x (F.freeNode l) = S l := by
    intro l
    simpa [happ] using C.free_identity t htD S hS l
  have hbackground : E.background (complexOrdinaryPart (complexify x)) =
      complexify (C.background t) := by
    funext j
    change E.background (complexify t) j = (C.background t j : ℂ)
    exact E.real_agreement t ht j
  have hfree : ∀ l,
      (fun j => (Real.log (C.scale x j) : ℂ)) (F.freeNode l) =
        flagFreeLog (F := F) (n := n) none (complexify x) l := by
    intro l
    change (Real.log (C.scale x (F.freeNode l)) : ℂ) =
      Complex.log (complexify x (Fin.natAdd n l))
    have hSl : 0 < S l := by
      rw [← hfree_scale l]
      exact hscale_pos (F.freeNode l)
    rw [hfree_scale l]
    exact Complex.ofReal_log hSl.le
  have hdep : ∀ j, j ∉ Set.range F.freeNode →
      (fun q => (Real.log (C.scale x q) : ℂ)) j =
        ∑ q, (F.coefficient j q : ℂ) *
          Complex.exp ((Real.log (C.scale x q) : ℝ) : ℂ) +
          E.background (complexOrdinaryPart (complexify x)) j := by
    intro j hj
    have hdepR : Real.log (C.scale x j) =
        ∑ q, F.coefficient j q * C.scale x q + C.background t j := by
      simpa [happ] using C.dependency t htD S hS j hj
    have hexp (q : Fin m) :
        Complex.exp ((Real.log (C.scale x q) : ℝ) : ℂ) = (C.scale x q : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log (hscale_pos q)]
    calc
      (Real.log (C.scale x j) : ℂ) =
          ((∑ q, F.coefficient j q * C.scale x q + C.background t j : ℝ) : ℂ) :=
        congrArg (fun z : ℝ => (z : ℂ)) hdepR
      _ = ∑ q, (F.coefficient j q : ℂ) *
            Complex.exp ((Real.log (C.scale x q) : ℝ) : ℂ) +
            E.background (complexOrdinaryPart (complexify x)) j := by
        rw [hbackground]
        simp_rw [hexp]
        push_cast
        rfl
  have hvec := flagLogVector_unique_local F
    (E.background (complexOrdinaryPart (complexify x)))
    (flagFreeLog (F := F) (n := n) none (complexify x))
    (fun j => (Real.log (C.scale x j) : ℂ)) hfree hdep
  change flagLogVector F (E.background (complexOrdinaryPart (complexify x)))
    (flagFreeLog none (complexify x)) i = (Real.log (C.scale x i) : ℂ)
  exact (congrFun hvec i).symm

end Hilbert16.OneRateLayers
