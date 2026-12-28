import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagBoundedCombination
import Hilbert16.Retest.FlagInsertion
/-!
# Dependent nodes along a retest
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

private theorem bounded_flag_combination_eq_zero_local (D : RealFlagCoordinates F n b)
    (v : Space m) (M : ℝ)
    (h : ∀ᶠ q in atTop, |∑ j, v j * D.scale (D.reference q) j| ≤ M) : v = 0 := by
  classical
  by_contra hvzero
  have hnonzero : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    apply hvzero
    funext j
    exact h j
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hnonzero
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := S.min' hSne
  have hi : v i ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hbefore : ∀ j, j < i → v j = 0 := by
    intro j hj
    by_contra hjv
    exact absurd (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv⟩))
      (not_le.mpr hj)
  have hscale_pos : ∀ q j, 0 < D.scale (D.reference q) j := by
    intro q j
    rw [← congrFun (D.reference_scale q) j]
    exact D.flag.positive q j
  have hdiv : Tendsto (fun q => D.scale (D.reference q) i) atTop atTop := by
    have heq : (fun q => D.scale (D.reference q) i) = fun q => D.flag.scale q i := by
      funext q
      exact (congrFun (D.reference_scale q) i).symm
    rw [heq]
    exact D.flag.diverges i
  have hratio : ∀ j, i < j →
      Tendsto (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i)
        atTop (𝓝 0) := by
    intro j hij
    have heq :
        (fun q => D.scale (D.reference q) j / D.scale (D.reference q) i) =
          fun q => D.flag.scale q j / D.flag.scale q i := by
      funext q
      rw [← congrFun (D.reference_scale q) j, ← congrFun (D.reference_scale q) i]
    rw [heq]
    exact D.flag.hierarchy i j hij
  have hterm : ∀ j : Fin m,
      Tendsto (fun q => v j * D.scale (D.reference q) j / D.scale (D.reference q) i)
        atTop (𝓝 (if j = i then v i else 0)) := by
    intro j
    rcases lt_trichotomy j i with hji | rfl | hij
    · simpa [hbefore j hji, ne_of_lt hji] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have heq :
          (fun q => v i * D.scale (D.reference q) i / D.scale (D.reference q) i) =
            fun _ : ℕ => v i := by
        funext q
        exact mul_div_cancel_right₀ (v i) (ne_of_gt (hscale_pos q i))
      simpa [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => v i) atTop (𝓝 (v i)))
    · simpa [ne_of_gt hij, mul_div_assoc] using (hratio j hij).const_mul (v j)
  have hsum : Tendsto (fun q => ∑ j,
      v j * D.scale (D.reference q) j / D.scale (D.reference q) i)
      atTop (𝓝 (∑ j, if j = i then v i else 0)) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have hnorm : Tendsto
      (fun q => (∑ j, v j * D.scale (D.reference q) j) / D.scale (D.reference q) i)
      atTop (𝓝 (v i)) := by
    have heq :
        (fun q => (∑ j, v j * D.scale (D.reference q) j) / D.scale (D.reference q) i) =
          fun q => ∑ j, v j * D.scale (D.reference q) j / D.scale (D.reference q) i := by
      funext q
      calc
        _ = (∑ j, v j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [div_eq_mul_inv]
        _ = ∑ j, (v j * D.scale (D.reference q) j) *
            (D.scale (D.reference q) i)⁻¹ := by rw [Finset.sum_mul]
        _ = _ := by simp only [div_eq_mul_inv]
    rw [heq]
    simpa using hsum
  have hsmall : Tendsto
      (fun q => (∑ j, v j * D.scale (D.reference q) j) / D.scale (D.reference q) i)
      atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (h.mono fun q hq => (abs_le.mp hq).1)
      (h.mono fun q hq => (abs_le.mp hq).2)
      hdiv
  exact hi (tendsto_nhds_unique hsmall hnorm).symm

private theorem inserted_scale_sum (R : RetestCoordinates D D') (c : Space m)
    (G : Fin m' → ℝ) :
    ∑ j', exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c)) j' * G j' =
      ∑ j, c j * G (R.oldNode j) := by
  classical
  let inserted := exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
  let image : Finset (Fin m') := Finset.univ.image (R.oldNode : Fin m → Fin m')
  have hzero : ∀ j' ∈ Finset.univ, j' ∉ image → inserted j' * G j' = 0 := by
    intro j' _ hj'
    have hnot : j' ∉ Set.range R.oldNode := by
      rintro ⟨j, hj⟩
      exact hj' (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
    rw [show inserted j' = 0 from R.exponent_zero_elsewhere c j' hnot, zero_mul]
  have hsum : (∑ j', inserted j' * G j') =
      ∑ j' ∈ image, inserted j' * G j' := by
    symm
    exact Finset.sum_subset (Finset.subset_univ image) hzero
  rw [hsum]
  have hinj : Set.InjOn (R.oldNode : Fin m → Fin m')
      (↑(Finset.univ : Finset (Fin m))) :=
    fun a _ b _ h => R.oldNode.injective h
  rw [Finset.sum_image hinj]
  refine Finset.sum_congr rfl ?_
  intro j _
  change exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))
      (R.oldNode j) * G (R.oldNode j) = _
  rw [R.exponent_coordinates]

private theorem retest_dependency_at (R : RetestCoordinates D D') (i : Fin m)
    (hi : i ∉ Set.range F.freeNode) (hi' : R.oldNode i ∉ Set.range F'.freeNode)
    (x : Space (n' + k')) (hx : x ∈ R.domain) :
    Real.log (D'.scale x (R.oldNode i)) =
        (∑ j', exponentCoordinates m' (R.insertion.map
          (exponentOfCoordinates m (F.coefficient i))) j' * D'.scale x j') +
          D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i ∧
      Real.log (D'.scale x (R.oldNode i)) =
        (∑ j', F'.coefficient (R.oldNode i) j' * D'.scale x j') +
          D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i) := by
  let oldOrdinary : Space n := fun l => R.oldCoordinates x (Fin.castAdd k l)
  let oldFree : Space k := fun l => R.oldCoordinates x (Fin.natAdd n l)
  let newOrdinary : Space n' := fun l => x (Fin.castAdd k' l)
  let newFree : Space k' := fun l => x (Fin.natAdd n' l)
  have hold : R.oldCoordinates x ∈ D.domain := R.old_admissible x hx
  change oldOrdinary ∈ D.ordinaryDomain ∧ oldFree ∈ D.freeDomain at hold
  have hnew : x ∈ D'.domain := R.domain_inside hx
  change newOrdinary ∈ D'.ordinaryDomain ∧ newFree ∈ D'.freeDomain at hnew
  have happendOld : Fin.append oldOrdinary oldFree = R.oldCoordinates x := by
    ext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp [oldOrdinary, oldFree, Fin.append_left, Fin.append_right]
  have happendNew : Fin.append newOrdinary newFree = x := by
    ext j
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j <;>
      simp [newOrdinary, newFree, Fin.append_left, Fin.append_right]
  have holdDep := D.dependency oldOrdinary hold.1 oldFree hold.2 i hi
  have hnewDep := D'.dependency newOrdinary hnew.1 newFree hnew.2 (R.oldNode i) hi'
  rw [happendOld] at holdDep
  rw [happendNew] at hnewDep
  rw [R.exact_scales x hx i] at holdDep
  have hsum :
      (∑ j, F.coefficient i j * D.scale (R.oldCoordinates x) j) =
        ∑ j', exponentCoordinates m' (R.insertion.map
          (exponentOfCoordinates m (F.coefficient i))) j' * D'.scale x j' := by
    calc
      _ = ∑ j, F.coefficient i j * D'.scale x (R.oldNode j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [R.exact_scales x hx j]
      _ = _ := (inserted_scale_sum R (F.coefficient i) (D'.scale x)).symm
  rw [hsum] at holdDep
  exact ⟨holdDep, hnewDep⟩

/- Proof sketch. For `x ∈ R.domain`, write the old point as `Fin.append t S` with `t, S` its ordinary and free parts (`Fin.append_left/right` reshaping) and apply `D.dependency` there (`R.old_admissible`) and `D'.dependency` at `x` (`R.domain_inside`). By `R.exact_scales` both logarithms are `log (D'.scale x (oldNode i))`, and the old sum is `∑_{i'} ι(F_i)_{i'} D'.scale x i'` (`R.exponent_coordinates`, `R.exponent_zero_elsewhere`). Hence `∑ (F'_{oldNode i} - ι F_i)_{i'} D'.scale x i'` is bounded by the two background bounds (`background_bounded`); at the reference points (`R.reference_domain`) `flag_bounded_combination_eq_zero` gives equality of the rows, and then of the backgrounds. -/
/-- A retest keeps the logarithm formula of a dependent node: its new row is the inserted old row and the backgrounds agree on the retest domain. Source: `07-regular.tex:652–665`; `05-elimination.tex:100–182`. -/
theorem retest_scale_row (R : RetestCoordinates D D') (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    (hi' : R.oldNode i ∉ Set.range F'.freeNode) :
    F'.coefficient (R.oldNode i) =
        exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (F.coefficient i))) ∧
      ∀ x ∈ R.domain, D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i =
        D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i) := by
  classical
  let inserted : Space m' :=
    exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (F.coefficient i)))
  let difference : Space m' := fun j' => F'.coefficient (R.oldNode i) j' - inserted j'
  let M := D.backgroundBound + D'.backgroundBound
  have hbound : ∀ x ∈ R.domain,
      |∑ j', difference j' * D'.scale x j'| ≤ M := by
    intro x hx
    obtain ⟨holdDep, hnewDep⟩ := retest_dependency_at R i hi hi' x hx
    have holdSize :
        |D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i| ≤
          D.backgroundBound := by
      calc
        _ = ‖D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ ‖D.background (fun l => R.oldCoordinates x (Fin.castAdd k l))‖ :=
          norm_le_pi_norm _ _
        _ ≤ D.backgroundBound := D.background_bounded _
          (by
            have hold := R.old_admissible x hx
            change (fun l => R.oldCoordinates x (Fin.castAdd k l)) ∈ D.ordinaryDomain ∧
              (fun l => R.oldCoordinates x (Fin.natAdd n l)) ∈ D.freeDomain at hold
            exact hold.1)
    have hnewSize :
        |D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i)| ≤
          D'.backgroundBound := by
      calc
        _ = ‖D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i)‖ := by
          rw [Real.norm_eq_abs]
        _ ≤ ‖D'.background (fun l => x (Fin.castAdd k' l))‖ :=
          norm_le_pi_norm _ _
        _ ≤ D'.backgroundBound := D'.background_bounded _
          (by
            have hnew := R.domain_inside hx
            change (fun l => x (Fin.castAdd k' l)) ∈ D'.ordinaryDomain ∧
              (fun l => x (Fin.natAdd n' l)) ∈ D'.freeDomain at hnew
            exact hnew.1)
    have hsumDiff :
        (∑ j', difference j' * D'.scale x j') =
          (∑ j', F'.coefficient (R.oldNode i) j' * D'.scale x j') -
            (∑ j', inserted j' * D'.scale x j') := by
      calc
        _ = ∑ j', (F'.coefficient (R.oldNode i) j' * D'.scale x j' -
            inserted j' * D'.scale x j') := by
          apply Finset.sum_congr rfl
          intro j' _
          dsimp [difference]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib]
    have hbackground :
        (∑ j', difference j' * D'.scale x j') =
          D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i -
            D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i) := by
      dsimp [difference, inserted, M] at *
      rw [hsumDiff]
      linarith [holdDep, hnewDep]
    calc
      _ = |D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i -
          D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i)| := by
        rw [hbackground]
      _ ≤ |D.background (fun l => R.oldCoordinates x (Fin.castAdd k l)) i| +
          |D'.background (fun l => x (Fin.castAdd k' l)) (R.oldNode i)| := abs_sub _ _
      _ ≤ M := by dsimp [M]; exact add_le_add holdSize hnewSize
  have hzero : difference = 0 := by
    apply bounded_flag_combination_eq_zero_local D' difference M
    filter_upwards [R.reference_domain] with q hq
    exact hbound _ hq
  have hrow : F'.coefficient (R.oldNode i) = inserted := by
    funext j'
    have hj := congrFun hzero j'
    dsimp [difference] at hj
    exact sub_eq_zero.mp hj
  refine ⟨hrow, ?_⟩
  intro x hx
  obtain ⟨holdDep, hnewDep⟩ := retest_dependency_at R i hi hi' x hx
  have hsum :
      (∑ j', exponentCoordinates m' (R.insertion.map
        (exponentOfCoordinates m (F.coefficient i))) j' * D'.scale x j') =
        ∑ j', F'.coefficient (R.oldNode i) j' * D'.scale x j' := by
    exact congrArg (fun c : Space m' => ∑ j', c j' * D'.scale x j') hrow.symm
  rw [hsum] at holdDep
  linarith [holdDep, hnewDep]

end Hilbert16.OneRateLayers
