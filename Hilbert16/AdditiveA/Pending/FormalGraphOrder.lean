import Hilbert16.AdditiveA.FormalGraph
import Hilbert16.AdditiveA.Pending.FormalGraphAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
/-! # The truncation residual vanishes to the truncation order -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set
open Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma taylorComp_coeff_congr_right
    {q p p' : FormalMultilinearSeries ℂ ℂ ℂ} {n : ℕ}
    (hp : ∀ i ≤ n, p i = p' i) :
    q.taylorComp p n = q.taylorComp p' n := by
  classical
  ext
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply]
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  congr 1
  funext m
  exact hp (c.partSize m) (c.partSize_le m)

private lemma iteratedDeriv_comp_eq_of_jets {f p q : ℂ → ℂ} {n : ℕ}
    (hf : ContDiffAt ℂ (n : WithTop ℕ∞) f (p 0))
    (hp : ContDiffAt ℂ (n : WithTop ℕ∞) p 0)
    (hq : ContDiffAt ℂ (n : WithTop ℕ∞) q 0)
    (hpq : p 0 = q 0)
    (hjet : ∀ i ≤ n, iteratedDeriv i p 0 = iteratedDeriv i q 0) :
    iteratedDeriv n (fun h => f (p h)) 0 = iteratedDeriv n (fun h => f (q h)) 0 := by
  have hpseries : ∀ i ≤ n, ftaylorSeries ℂ p 0 i = ftaylorSeries ℂ q 0 i := by
    intro i hi
    change iteratedFDeriv ℂ i p 0 = iteratedFDeriv ℂ i q 0
    ext
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hjet i hi]
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
  have hc₁ := iteratedFDeriv_comp (n := (n : WithTop ℕ∞))
    (g := f) (f := p) hf hp (i := n) (by simp)
  have hfq : ContDiffAt ℂ (n : WithTop ℕ∞) f (q 0) := by
    simpa [hpq] using hf
  have hc₂ := iteratedFDeriv_comp (n := (n : WithTop ℕ∞))
    (g := f) (f := q) hfq hq (i := n) (by simp)
  change (iteratedFDeriv ℂ n (f ∘ p) 0) (fun _ => (1 : ℂ)) =
    (iteratedFDeriv ℂ n (f ∘ q) 0) (fun _ => (1 : ℂ))
  rw [hc₁, hc₂]
  rw [hpq]
  exact congrArg (fun T => T (fun _ => 1))
    (taylorComp_coeff_congr_right (q := ftaylorSeries ℂ f (q 0))
      (p := ftaylorSeries ℂ p 0) (p' := ftaylorSeries ℂ q 0) hpseries)

private lemma iteratedDeriv_congr_nhds {f g : ℂ → ℂ} {x : ℂ} {n : ℕ}
    (hfg : f =ᶠ[𝓝 x] g) : iteratedDeriv n f x = iteratedDeriv n g x := by
  have hfg' : f =ᶠ[𝓝[univ] x] g := hfg.filter_mono (by simp)
  have hval : f x = g x := hfg.eq_of_nhds
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  change (iteratedFDerivWithin ℂ n f univ x) (fun _ => 1) =
    (iteratedFDerivWithin ℂ n g univ x) (fun _ => 1)
  exact congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin n => ℂ) ℂ =>
    T (fun _ => 1))
    (hfg'.iteratedFDerivWithin_eq (𝕜 := ℂ) hval n)

private lemma deriv_mul_of_differentiableAt {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    deriv (fun y => f y * g y) x = f x * deriv g x + deriv f x * g x := by
  have h := ContinuousLinearMap.fderiv_of_bilinear
    (B := ContinuousLinearMap.mul ℂ ℂ) hf hg
  change (fderiv ℂ (fun y => (ContinuousLinearMap.mul ℂ ℂ) (f y) (g y)) x) 1 = _
  rw [h]
  change f x * (fderiv ℂ g x) 1 + (fderiv ℂ f x) 1 * g x = _
  simp only [deriv]

private lemma iteratedDeriv_add_of_analytic {f g : ℂ → ℂ} {x : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    iteratedDeriv n (fun y => f y + g y) x = iteratedDeriv n f x + iteratedDeriv n g x := by
  induction n generalizing f g x with
  | zero => simp [iteratedDeriv]
  | succ n ih =>
      have hfTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f x := hf.contDiffAt
      have hgTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) g x := hg.contDiffAt
      have hderiv : deriv (fun y => f y + g y) =ᶠ[𝓝 x]
          (fun y => deriv f y + deriv g y) := by
        filter_upwards [hfTop.eventually (by simp), hgTop.eventually (by simp)] with y hfy hgy
        have hdf := hfy.differentiableAt (by simp)
        have hdg := hgy.differentiableAt (by simp)
        change (fderiv ℂ (f + g) y) 1 =
          (fderiv ℂ f y) 1 + (fderiv ℂ g y) 1
        rw [fderiv_add hdf hdg]
        simp
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
      rw [iteratedDeriv_congr_nhds (n := n) hderiv]
      exact ih hf.deriv hg.deriv

private lemma iteratedDeriv_const_smul_of_analytic {f : ℂ → ℂ} {x c : ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f x) :
    iteratedDeriv n (fun y => c • f y) x = c • iteratedDeriv n f x := by
  induction n generalizing f x with
  | zero => simp [iteratedDeriv]
  | succ n ih =>
      have hfTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f x := hf.contDiffAt
      have hcTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun y => c • f y) x :=
        (hf.const_smul (c := c)).contDiffAt
      have hderiv : deriv (fun y => c • f y) =ᶠ[𝓝 x] (fun y => c • deriv f y) := by
        filter_upwards [hfTop.eventually (by simp), hcTop.eventually (by simp)] with y hfy hcy
        have hdf := hfy.differentiableAt (by simp)
        change (fderiv ℂ (c • f) y) 1 = c • (fderiv ℂ f y) 1
        rw [fderiv_const_smul hdf c]
        simp
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      rw [iteratedDeriv_congr_nhds (n := n) hderiv]
      exact ih hf.deriv

private lemma iteratedDeriv_id_mul_of_analytic {f : ℂ → ℂ} (n : ℕ)
    (hf : AnalyticAt ℂ f 0) :
    iteratedDeriv n (fun h => h * f h) 0 =
      if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) f 0 := by
  induction n generalizing f with
  | zero => simp [iteratedDeriv]
  | succ n ih =>
      have hfTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) f 0 := hf.contDiffAt
      have hprodTop : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun h => h * f h) 0 :=
        (analyticAt_id.mul hf).contDiffAt
      have hderiv : deriv (fun h => h * f h) =ᶠ[𝓝 0]
          (fun h => f h + h * deriv f h) := by
        filter_upwards [hfTop.eventually (by simp), hprodTop.eventually (by simp)] with h hfh hprod
        have hdf := hfh.differentiableAt (by simp)
        have hid : DifferentiableAt ℂ id h := differentiableAt_id
        have hd := deriv_mul_of_differentiableAt hid hdf
        calc
          deriv (fun z => z * f z) h = h * deriv f h + deriv id h * f h := hd
          _ = f h + h * deriv f h := by
            rw [show deriv id h = 1 by simp]
            ring
      rw [iteratedDeriv_succ', iteratedDeriv_congr_nhds (n := n) hderiv]
      have hmulAnalytic : AnalyticAt ℂ (fun h : ℂ => h * deriv f h) 0 := by
        change AnalyticAt ℂ (id * deriv f) 0
        exact analyticAt_id.mul hf.deriv
      rw [iteratedDeriv_add_of_analytic n hf hmulAnalytic]
      rw [ih hf.deriv]
      cases n with
      | zero => simp [iteratedDeriv]
      | succ m =>
          rw [show (m + 1 : ℕ) - 1 = m by omega, ← iteratedDeriv_succ']
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          push_cast
          ring

private lemma deriv_pow_formula (m : ℕ) :
    deriv (fun z : ℂ => z ^ m) = fun z => (m : ℂ) * z ^ (m - 1) := by
  induction m with
  | zero =>
      funext z
      simp [deriv]
  | succ m ih =>
      funext z
      have hpow : (fun z : ℂ => z ^ (m + 1)) = fun z => z ^ m * id z := by
        funext y
        rw [pow_succ]
        simp
      rw [hpow]
      have hid : DifferentiableAt ℂ id z := differentiableAt_id
      have hp : DifferentiableAt ℂ (fun y : ℂ => y ^ m) z := by fun_prop
      rw [deriv_mul_of_differentiableAt (f := fun y : ℂ => y ^ m) (g := id) hp hid]
      rw [ih]
      simp only [deriv, id_eq]
      rw [fderiv_id]
      simp only [ContinuousLinearMap.id_apply]
      cases m with
      | zero => simp
      | succ m =>
          rw [show (m + 1 : ℕ) - 1 = m by omega]
          rw [pow_succ]
          push_cast
          ring

private lemma iteratedDeriv_pow_zero (n m : ℕ) :
    iteratedDeriv n (fun z : ℂ => z ^ m) 0 = if n = m then (m.factorial : ℂ) else 0 := by
  induction n generalizing m with
  | zero =>
      cases m <;> simp [iteratedDeriv]
  | succ n ih =>
      cases m with
      | zero => simp [iteratedDeriv_succ', iteratedDeriv_const]
      | succ m =>
          rw [iteratedDeriv_succ', deriv_pow_formula]
          rw [show (m + 1 : ℕ) - 1 = m by omega]
          have hpoly : AnalyticAt ℂ (fun z : ℂ => z ^ m) 0 := by
            exact (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow m
          rw [show (fun z : ℂ => (↑(m + 1) : ℂ) * z ^ m) =
              (fun z => (↑(m + 1) : ℂ) • z ^ m) by
            funext z
            simp [smul_eq_mul]]
          push_cast
          rw [iteratedDeriv_const_smul_of_analytic (x := 0) n (c := (m + 1 : ℂ)) hpoly]
          rw [ih]
          simp [Nat.factorial_succ, Nat.succ_eq_add_one, Nat.succ_ne_zero]

private lemma iteratedDeriv_left_const_mul_pow_zero (n m : ℕ) (c : ℂ) :
    iteratedDeriv n (fun z : ℂ => c * z ^ m) 0 =
      if n = m then c * (m.factorial : ℂ) else 0 := by
  have hpoly : AnalyticAt ℂ (fun z : ℂ => z ^ m) 0 := by
    exact (analyticAt_id (𝕜 := ℂ) (z := (0 : ℂ))).pow m
  have h := iteratedDeriv_const_smul_of_analytic (x := 0) n hpoly (c := c)
  simpa [smul_eq_mul, iteratedDeriv_pow_zero] using h

private lemma analyticAt_finset_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℂ → ℂ) (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 := by
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) 0)
  | @insert a s ha ih =>
      have hrest : ∀ b ∈ s, AnalyticAt ℂ (f b) 0 := fun b hb =>
        hf b (Finset.mem_insert_of_mem hb)
      have heq : (fun z => ∑ i ∈ insert a s, f i z) =
          (fun z => f a z + ∑ i ∈ s, f i z) := by
        funext z
        rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add (ih hrest)

private lemma iteratedDeriv_finset_sum_of_analytic {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℂ → ℂ) (n : ℕ)
    (hf : ∀ a ∈ s, AnalyticAt ℂ (f a) 0) :
    iteratedDeriv n (fun z => ∑ i ∈ s, f i z) 0 =
      ∑ i ∈ s, iteratedDeriv n (f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp [iteratedDeriv]
  | @insert a s ha ih =>
      have hrest : ∀ b ∈ s, AnalyticAt ℂ (f b) 0 := fun b hb =>
        hf b (Finset.mem_insert_of_mem hb)
      have hsum : AnalyticAt ℂ (fun z => ∑ i ∈ s, f i z) 0 :=
        analyticAt_finset_sum s f hrest
      have heq : (fun z => ∑ i ∈ insert a s, f i z) =
          (fun z => f a z + ∑ i ∈ s, f i z) := by
        funext z
        rw [Finset.sum_insert ha]
      rw [heq]
      rw [iteratedDeriv_add_of_analytic n (hf a (Finset.mem_insert_self a s)) hsum]
      rw [ih hrest]
      rw [Finset.sum_insert ha]

private lemma formalGraphTrunc_analyticAt (S : AdditiveASpec) (J : ℕ)
    (Y : FormalPoint S) : AnalyticAt ℂ (formalGraphTrunc S J Y) 0 := by
  unfold formalGraphTrunc
  fun_prop

private lemma iteratedDeriv_finite_polynomial (c : ℕ → ℂ) (J n : ℕ) :
    iteratedDeriv n (fun h : ℂ => ∑ j ∈ Finset.range J, c j * h ^ j) 0 =
      if n < J then (n.factorial : ℂ) * c n else 0 := by
  classical
  have hterms : ∀ j ∈ Finset.range J,
      AnalyticAt ℂ (fun h : ℂ => c j * h ^ j) 0 := by
    intro j hj
    fun_prop
  rw [iteratedDeriv_finset_sum_of_analytic (Finset.range J)
    (fun j h => c j * h ^ j) n hterms]
  have hcoeff :
      (∑ j ∈ Finset.range J,
        c j * (if n = j then (j.factorial : ℂ) else 0)) =
        if n < J then (n.factorial : ℂ) * c n else 0 := by
    by_cases hn : n < J
    · rw [if_pos hn]
      have hmem : n ∈ Finset.range J := Finset.mem_range.mpr hn
      rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro j hj hne
        simp [Ne.symm hne]
      · intro hnot
        exact (hnot hmem).elim
    · rw [if_neg hn]
      apply Finset.sum_eq_zero
      intro j hj
      have hne : n ≠ j := by
        intro h
        subst j
        exact hn (Finset.mem_range.mp hj)
      simp [hne]
  calc
    (∑ j ∈ Finset.range J,
      iteratedDeriv n (fun h : ℂ => c j * h ^ j) 0) =
        ∑ j ∈ Finset.range J,
          c j * (if n = j then (j.factorial : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [iteratedDeriv_left_const_mul_pow_zero]
      by_cases h : n = j <;> simp [h]
    _ = if n < J then (n.factorial : ℂ) * c n else 0 := hcoeff

private lemma formalGraphTrunc_iteratedDeriv (S : AdditiveASpec) (J n : ℕ)
    (Y : FormalPoint S) :
    iteratedDeriv n (formalGraphTrunc S J Y) 0 =
      if n < J then (n.factorial : ℂ) * formalGraph S n Y else 0 := by
  change iteratedDeriv n (fun h : ℂ =>
    ∑ j ∈ Finset.range J, formalGraph S j Y * h ^ j) 0 = _
  exact iteratedDeriv_finite_polynomial (fun j => formalGraph S j Y) J n

private lemma formalGraphState_fst_eq_trunc (S : AdditiveASpec) (j : ℕ)
    (Y : FormalPoint S) (h : ℂ) :
    (formalGraphState S j).1 Y h = formalGraphTrunc S (j + 1) Y h := by
  induction j with
  | zero => simp [formalGraphState, formalGraphTrunc, formalGraph]
  | succ j ih =>
      simp only [formalGraphState, formalGraphStep]
      rw [ih]
      simp [formalGraphTrunc, formalGraph, formalGraphState, formalGraphStep,
        Finset.sum_range_succ]

private lemma formalGraphTrunc_zero (S : AdditiveASpec) (J : ℕ)
    (Y : FormalPoint S) : formalGraphTrunc S J Y 0 = 0 := by
  classical
  unfold formalGraphTrunc
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hj0 : j = 0
  · subst j
    simp [formalGraph, formalGraphState]
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    rw [zero_pow (Nat.ne_of_gt hjpos)]
    simp

private lemma formalField_analyticAt_zero (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρS : ρ₀ ≤ S.profileRadius) (hηS : η₀ ≤ S.parameterRadius)
    {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    AnalyticAt ℂ (formalField S Y) 0 := by
  let Z : ComplexSpace (S.slow.count + 1) :=
    fun i => Y (Fin.castAdd S.ordinaryDimension i)
  let X : ComplexSpace S.slow.count :=
    fun i => Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 i))
  let η : ComplexSpace S.ordinaryDimension :=
    fun i => Y (Fin.natAdd (S.slow.count + 1) i)
  have hZ : ‖Z‖ < ρ₀ := by simpa [Z] using hY.1
  have hXle : ‖X‖ ≤ ‖Z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg Z)]
    intro i
    exact norm_le_pi_norm Z (Fin.castAdd 1 i)
  have hX : ‖X‖ < S.profileRadius := lt_of_le_of_lt hXle (lt_of_lt_of_le hZ hρS)
  have hη₀' : ‖η - complexify S.parameterCenter‖ < η₀ := by
    simpa [η] using hY.2
  have hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hη₀' hηS
  have hzero : ‖(0 : ℂ)‖ < S.stateRadius := by
    simpa using S.stateRadius_positive
  have hdom : formalFieldArgs S Y 0 ∈ S.field.domain := by
    have h := S.larger_room X 0 η hX hzero hη
    simpa [formalFieldArgs, X, η] using h
  have hmap : AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v) 0 := by
    apply AnalyticAt.pi
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      refine Fin.addCases ?_ ?_ j
      · intro k
        change AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v
          (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 k))) 0
        simpa only [formalFieldArgs, Fin.append_left] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ =>
            Y (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 k))) 0)
      · intro k
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        change AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v
          (Fin.castAdd S.ordinaryDimension (Fin.natAdd S.slow.count 0))) 0
        simp only [formalFieldArgs, Fin.append_left, Fin.append_right]
        change AnalyticAt ℂ (fun x : ℂ => x) 0
        exact analyticAt_id
    · intro j
      change AnalyticAt ℂ (fun v : ℂ => formalFieldArgs S Y v
        (Fin.natAdd (S.slow.count + 1) j)) 0
      simpa only [formalFieldArgs, Fin.append_right] using
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ =>
          Y (Fin.natAdd (S.slow.count + 1) j)) 0)
  have hfield := S.field.analytic (formalFieldArgs S Y 0) hdom
  change AnalyticAt ℂ (fun v : ℂ => S.field.value (formalFieldArgs S Y v)) 0
  exact hfield.comp hmap

private lemma formalDiagonal_ne_zero_of_room (S : AdditiveASpec) {ρ₀ η₀ : ℝ}
    (hρ1 : ρ₀ ≤ 1 / 2) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    formalDiagonal S Y ≠ 0 := by
  let Z : ComplexSpace (S.slow.count + 1) :=
    fun i => Y (Fin.castAdd S.ordinaryDimension i)
  let z : ℂ := Y (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count))
  have hZ : ‖Z‖ < ρ₀ := by simpa [Z] using hY.1
  have hz : ‖z‖ < 1 := by
    have hcoord : ‖z‖ ≤ ‖Z‖ := norm_le_pi_norm Z (Fin.last S.slow.count)
    exact lt_of_le_of_lt hcoord (lt_of_lt_of_le hZ (by linarith))
  have hone : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hzval : z = -1 := by linear_combination h
    have hznorm : ‖z‖ = 1 := by simp [hzval]
    exact (ne_of_lt hz) hznorm
  have hsign : (S.sign : ℂ) ≠ 0 := by
    rcases S.sign_choice with h | h <;> simp [h]
  change (S.sign : ℂ) * (1 + z) ≠ 0
  exact mul_ne_zero hsign hone

private lemma formalForcing_trunc_eq_state {S : AdditiveASpec} {J n : ℕ}
    {Y : FormalPoint S} (hfield : AnalyticAt ℂ (formalField S Y) 0)
    (hnJ : n + 1 ≤ J) :
    formalForcing S (formalGraphTrunc S J) n Y =
      formalForcing S (fun Y' h => (formalGraphState S n).1 Y' h) n Y := by
  have hqfun : (fun h => (formalGraphState S n).1 Y h) = formalGraphTrunc S (n + 1) Y := by
    funext h
    exact formalGraphState_fst_eq_trunc S n Y h
  have hp0 : formalGraphTrunc S J Y 0 = 0 := formalGraphTrunc_zero S J Y
  have hq0 : formalGraphTrunc S (n + 1) Y 0 = 0 := formalGraphTrunc_zero S (n + 1) Y
  have hpA : AnalyticAt ℂ (formalGraphTrunc S J Y) 0 := formalGraphTrunc_analyticAt S J Y
  have hqA : AnalyticAt ℂ (formalGraphTrunc S (n + 1) Y) 0 :=
    formalGraphTrunc_analyticAt S (n + 1) Y
  have hpC : ContDiffAt ℂ (n : WithTop ℕ∞) (formalGraphTrunc S J Y) 0 := hpA.contDiffAt
  have hqC : ContDiffAt ℂ (n : WithTop ℕ∞) (formalGraphTrunc S (n + 1) Y) 0 := hqA.contDiffAt
  have hfC : ContDiffAt ℂ (n : WithTop ℕ∞) (formalField S Y) 0 := hfield.contDiffAt
  have hjet : ∀ i ≤ n,
      iteratedDeriv i (formalGraphTrunc S J Y) 0 =
        iteratedDeriv i (formalGraphTrunc S (n + 1) Y) 0 := by
    intro i hi
    rw [formalGraphTrunc_iteratedDeriv S J i Y,
      formalGraphTrunc_iteratedDeriv S (n + 1) i Y]
    have hiJ : i < J := lt_of_le_of_lt hi (by omega)
    have hin : i < n + 1 := Nat.lt_succ_of_le hi
    simp [hiJ, hin]
  have hcomp := iteratedDeriv_comp_eq_of_jets
    (f := formalField S Y) (p := formalGraphTrunc S J Y)
    (q := formalGraphTrunc S (n + 1) Y) (n := n)
    (by simpa [hp0] using hfC) hpC hqC (by rw [hp0, hq0]) hjet
  have hqcomp : (fun h => formalField S Y ((formalGraphState S n).1 Y h)) =
      (fun h => formalField S Y (formalGraphTrunc S (n + 1) Y h)) := by
    funext h
    exact congrArg (formalField S Y) (congrFun hqfun h)
  unfold formalForcing
  change (iteratedDeriv n (fun h => formalField S Y (formalGraphTrunc S J Y h)) 0 /
    (n.factorial : ℂ)) =
      (iteratedDeriv n
        (fun h => formalField S Y ((formalGraphState S n).1 Y h)) 0 / (n.factorial : ℂ))
  rw [hqcomp]
  exact congrArg (fun z : ℂ => z / (n.factorial : ℂ)) hcomp

/- Proof sketch. Write `P_J = formalGraphTrunc S J Y` (`P_0 = 0`, `P_{k+1} = P_k + a_k h ^ k`,
and `(formalGraphState S k).1 Y = P_{k+1} Y` by induction, with `a_0 = 0`). The `k`-th
`h`-Taylor coefficient of the residual is, for `k = 0`, `-diag a_0 = 0`, and for `1 ≤ k < J`,
`(D a_{k-1} - (k-1) a_{k-1}) - diag a_k - [h^{k-1}] g (P_J)`. Since `P_J - P_k = O (h ^ k)`,
`g (P_J) - g (P_k) = (P_J - P_k) ∫₀¹ g' (P_k + t (P_J - P_k)) dt = O (h ^ k)`, so
`[h^{k-1}] g (P_J) = formalForcing S P_k (k-1) Y`, and the recursion defining `a_k`
(`formalGraphStep`, `diag ≠ 0` as `‖Z‖ < 1/2`) makes the coefficient zero. Taylor coefficients
of the analytic function `h ↦ residual` at `0` are `iteratedDeriv k / k!`. -/
/-- The residual of the truncation of order `J` has vanishing `h`-derivatives
of all orders below `J` at `h = 0`. -/
theorem formal_graph_residual_order (S : AdditiveASpec) {ρ₀ η₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (hρS : ρ₀ ≤ S.profileRadius) (hρ1 : ρ₀ ≤ 1 / 2) (hη₀ : 0 < η₀)
    (hηS : η₀ ≤ S.parameterRadius) (J : ℕ) {Y : FormalPoint S} (hY : Y ∈ formalRoom S ρ₀ η₀) :
    ∀ k < J, iteratedDeriv k (formalGraphResidual S J Y) 0 = 0 := by
  intro k hk
  cases k with
  | zero => simp [formalGraphResidual, formalGraphTrunc_zero]
  | succ n =>
      have hnJ : n + 1 < J := by omega
      have hfield := formalField_analyticAt_zero S hρS hηS hY
      let b : ℕ → ℂ := fun j =>
        formalEuler S (formalGraph S j) Y - (j : ℂ) * formalGraph S j Y
      have hBanalytic :
          AnalyticAt ℂ (fun h : ℂ => ∑ j ∈ Finset.range J, b j * h ^ j) 0 := by
        apply analyticAt_finset_sum
        intro j hj
        fun_prop
      have hfirstEq :
          (fun h : ℂ => ∑ j ∈ Finset.range J, h ^ (j + 1) * b j) =
            (fun h => h * ∑ j ∈ Finset.range J, b j * h ^ j) := by
        funext h
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have hfirst :
          iteratedDeriv (n + 1)
            (fun h : ℂ => ∑ j ∈ Finset.range J, h ^ (j + 1) * b j) 0 =
              ((n + 1).factorial : ℂ) * b n := by
        rw [hfirstEq]
        rw [iteratedDeriv_id_mul_of_analytic (n + 1) hBanalytic]
        have hpos : n + 1 ≠ 0 := by omega
        simp only [if_neg hpos]
        rw [show (n + 1 : ℕ) - 1 = n by omega]
        rw [iteratedDeriv_finite_polynomial b J n]
        have hnlt : n < J := by omega
        simp only [if_pos hnlt]
        have hfact : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ n
        rw [hfact]
        push_cast
        ring
      have htruncA : AnalyticAt ℂ (formalGraphTrunc S J Y) 0 :=
        formalGraphTrunc_analyticAt S J Y
      have hdiagTerm :
          iteratedDeriv (n + 1)
            (fun h : ℂ => formalDiagonal S Y * formalGraphTrunc S J Y h) 0 =
              formalDiagonal S Y *
                ((n + 1).factorial : ℂ) * formalGraph S (n + 1) Y := by
        have hmul :
            (fun h : ℂ => formalDiagonal S Y * formalGraphTrunc S J Y h) =
              (fun h => formalDiagonal S Y • formalGraphTrunc S J Y h) := by
          funext h
          simp [smul_eq_mul]
        rw [hmul]
        rw [iteratedDeriv_const_smul_of_analytic (n + 1) htruncA]
        rw [formalGraphTrunc_iteratedDeriv]
        simp [hnJ, smul_eq_mul, mul_assoc]
      have hQanalytic :
          AnalyticAt ℂ (fun h : ℂ => formalField S Y (formalGraphTrunc S J Y h)) 0 := by
        have hzero := formalGraphTrunc_zero S J Y
        have hout : AnalyticAt ℂ (formalField S Y) (formalGraphTrunc S J Y 0) := by
          rw [hzero]
          exact hfield
        have hcomp := hout.comp htruncA
        simpa [Function.comp_def] using hcomp
      have hnonlin :
          iteratedDeriv (n + 1)
            (fun h : ℂ => h * formalField S Y (formalGraphTrunc S J Y h)) 0 =
              ((n + 1).factorial : ℂ) * formalForcing S (formalGraphTrunc S J) n Y := by
        rw [iteratedDeriv_id_mul_of_analytic (n + 1) hQanalytic]
        have hpos : n + 1 ≠ 0 := by omega
        simp only [if_neg hpos]
        rw [show (n + 1 : ℕ) - 1 = n by omega]
        unfold formalForcing
        have hfact : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ n
        rw [hfact]
        have hfact0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        field_simp [hfact0]
        push_cast
        ring
      have hforcing := formalForcing_trunc_eq_state (S := S) (J := J) (n := n)
        (Y := Y) hfield (by omega)
      have hdiag : formalDiagonal S Y ≠ 0 :=
        formalDiagonal_ne_zero_of_room S hρ1 hY
      have hrec :
          formalDiagonal S Y * formalGraph S (n + 1) Y =
            formalEuler S (formalGraph S n) Y - (n : ℂ) * formalGraph S n Y -
              formalForcing S (fun Y' h => (formalGraphState S n).1 Y' h) n Y := by
        change formalDiagonal S Y *
            ((formalDiagonal S Y)⁻¹ *
              (formalEuler S (formalGraphState S n).2 Y -
                (n : ℂ) * (formalGraphState S n).2 Y -
                formalForcing S (formalGraphState S n).1 n Y)) = _
        rw [← mul_assoc, mul_inv_cancel₀ hdiag, one_mul]
        rfl
      have hbalance :
          b n = formalDiagonal S Y * formalGraph S (n + 1) Y +
            formalForcing S (fun Y' h => (formalGraphState S n).1 Y' h) n Y := by
        dsimp [b]
        rw [hrec]
        ring
      have hcancel :
          b n - formalDiagonal S Y * formalGraph S (n + 1) Y -
              formalForcing S (formalGraphTrunc S J) n Y = 0 := by
        rw [hforcing, hbalance]
        ring
      let A : ℂ → ℂ := fun h => ∑ j ∈ Finset.range J, h ^ (j + 1) * b j
      let B : ℂ → ℂ := fun h => formalDiagonal S Y * formalGraphTrunc S J Y h
      let C : ℂ → ℂ := fun h => h * formalField S Y (formalGraphTrunc S J Y h)
      have hAanalytic : AnalyticAt ℂ A 0 := by
        have hEqA : A = fun h => h * ∑ j ∈ Finset.range J, b j * h ^ j := by
          dsimp [A]
          exact hfirstEq
        rw [hEqA]
        exact analyticAt_id.mul hBanalytic
      have hBanalytic' : AnalyticAt ℂ B 0 := by
        change AnalyticAt ℂ (fun h : ℂ => formalDiagonal S Y * formalGraphTrunc S J Y h) 0
        exact analyticAt_const.mul htruncA
      have hCanalytic : AnalyticAt ℂ C 0 := by
        change AnalyticAt ℂ (fun h : ℂ => h * formalField S Y (formalGraphTrunc S J Y h)) 0
        exact analyticAt_id.mul hQanalytic
      have hres : formalGraphResidual S J Y = fun h => A h + ((-1 : ℂ) • B h + (-1 : ℂ) • C h) := by
        funext h
        simp [A, B, C, b, formalGraphResidual, sub_eq_add_neg, smul_eq_mul]
        ring
      have hnegB : AnalyticAt ℂ (fun h => (-1 : ℂ) • B h) 0 :=
        hBanalytic'.const_smul (c := (-1 : ℂ))
      have hnegC : AnalyticAt ℂ (fun h => (-1 : ℂ) • C h) 0 :=
        hCanalytic.const_smul (c := (-1 : ℂ))
      let N : ℂ → ℂ := fun h => (-1 : ℂ) • B h + (-1 : ℂ) • C h
      have hNanalytic : AnalyticAt ℂ N 0 := by
        have hsum := hnegB.add hnegC
        have heq : (fun h => (-1 : ℂ) • B h) + (fun h => (-1 : ℂ) • C h) = N := by
          funext h
          rfl
        rw [heq] at hsum
        exact hsum
      rw [hres]
      change iteratedDeriv (n + 1) (fun h => A h + N h) 0 = _
      rw [iteratedDeriv_add_of_analytic (n + 1) hAanalytic hNanalytic]
      change iteratedDeriv (n + 1) A 0 +
        iteratedDeriv (n + 1) (fun h => (-1 : ℂ) • B h + (-1 : ℂ) • C h) 0 = _
      rw [iteratedDeriv_add_of_analytic (n + 1) hnegB hnegC]
      rw [iteratedDeriv_const_smul_of_analytic (n + 1) hBanalytic' (c := (-1 : ℂ))]
      rw [iteratedDeriv_const_smul_of_analytic (n + 1) hCanalytic (c := (-1 : ℂ))]
      simp only [smul_eq_mul, neg_one_mul]
      rw [hfirst, hdiagTerm, hnonlin]
      linear_combination ((n + 1).factorial : ℂ) * hcancel

end Hilbert16.AdditiveA
