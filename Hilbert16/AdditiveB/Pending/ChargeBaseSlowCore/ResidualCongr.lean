import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainConnected
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.LateralDomainMono
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ChargeBaseSlowCore.GeomProfileCongr
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveExtendedPolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.TransformConstantZero
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-! # Independence of the residual coefficients from the frozen inner modulus -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The polygon cut out by `additivePolygon` is open: each defining condition is a strict
inequality between continuous functions of the point. -/
private theorem graphCongr_polygon_isOpen (factor slope obstacle tilt q R : ℝ) (upper : Bool) :
    IsOpen (additivePolygon factor slope obstacle tilt q R upper) := by
  unfold additivePolygon
  have h1 : IsOpen {w : ℂ | -factor * R < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < factor * R} := isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | |w.im| < slope * (factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub (continuous_abs.comp Complex.continuous_re)))
  have h4 : IsOpen {w : ℂ | obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)} := by
    cases upper
    · exact isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        (continuous_neg.comp Complex.continuous_im)
    · exact isOpen_lt
        (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
        Complex.continuous_im
  exact h1.inter (h2.inter (h3.inter h4))

/-- The extended lateral domain is open: the polygon and the two vertex disks are open. -/
private theorem graphCongr_domain_isOpen (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    IsOpen (G.domain upper q R) := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact ((graphCongr_polygon_isOpen _ _ _ _ _ _ _).union Metric.isOpen_ball).union Metric.isOpen_ball

/-- The origin is not in the extended lateral domain: the polygon needs `obstacle * q < 0`
there, and the vertex disks lie at distance `factor * R > 32` from it. -/
private theorem graphCongr_domain_ne_zero (G : AdditiveLateralGeometry) (upper : Bool) {q R : ℝ}
    (hq : G.threshold < q) (hR : 4 * q < R) {w : ℂ} (hw : w ∈ G.domain upper q R) : w ≠ 0 := by
  have hq1 : 1 < q := lt_trans G.threshold_large hq
  have hR4 : 4 < R := by linarith
  have hFR : 8 * 4 < G.factor * R := mul_lt_mul'' G.factor_large hR4 (by norm_num) (by norm_num)
  intro hw0
  subst hw0
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon at hw
  rcases hw with (hP | hB) | hB
  · have h := hP.2.2.2
    simp only [Complex.zero_re, Complex.zero_im, abs_zero, mul_zero, sub_zero, neg_zero,
      ite_self] at h
    nlinarith [G.obstacle_positive, mul_pos G.obstacle_positive (show (0 : ℝ) < q by linarith)]
  · rw [Metric.mem_ball, dist_zero_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < G.factor * R by linarith)] at hB
    linarith [G.vertexRadius_small]
  · rw [Metric.mem_ball, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < G.factor * R by linarith)] at hB
    linarith [G.vertexRadius_small]

/-- The vertex where the graph vanishes lies in the extended lateral domain. -/
private theorem graphCongr_vertex_mem (G : AdditiveLateralGeometry) (sgn : ℝ) (upper : Bool)
    (q R : ℝ) :
    ((if sgn = -1 then -(G.factor * R) else G.factor * R : ℝ) : ℂ) ∈ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  split_ifs
  · rw [Complex.ofReal_neg]
    exact Or.inl (Or.inr (Metric.mem_ball_self G.vertexRadius_positive))
  · exact Or.inr (Metric.mem_ball_self G.vertexRadius_positive)


/-- Coefficients of a finite fast polynomial: the given array at total degree
at most the cutoff, zero above it. -/
private theorem finiteFastPolynomial_coeff_aux {n : ℕ} (N : ℕ) (c : (Fin n → ℕ) → ℂ)
    (m : Fin n →₀ ℕ) :
    (finiteFastPolynomial N c).coeff m = if (∑ i, m i) ≤ N then c (fun i => m i) else 0 := by
  classical
  let Sf : Finset (Fin n → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μ => (∑ i, (μ i).val) ≤ N)
  let e (μ : Fin n → Fin (N + 1)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => (μ i).val)
  change (∑ μ ∈ Sf, MvPolynomial.monomial (e μ) (c (fun i => (μ i).val))).coeff m = _
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hN : (∑ i, m i) ≤ N
  · rw [ite_eq_left hN]
    have hmcoord (i : Fin n) : m i ≤ N := by
      calc
        m i ≤ ∑ j : Fin n, m j :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
        _ ≤ N := hN
    let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hmcoord i)⟩
    have hmem : μm ∈ Sf := by
      simp only [Sf, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [μm] using hN
    have hexp : e μm = m := by
      ext i
      simp [e, μm, Finsupp.equivFunOnFinite]
    have huniq {μ : Fin n → Fin (N + 1)} (he : e μ = m) : μ = μm := by
      funext i
      apply Fin.ext
      have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
      simpa [e, Finsupp.equivFunOnFinite, μm] using hi
    rw [Finset.sum_eq_single μm]
    · simp [hexp, μm]
    · intro μ hμ hne
      have hnot : e μ ≠ m := fun he => hne (huniq he)
      simp [hnot]
    · intro hnot
      exact (hnot hmem).elim
  · rw [ite_eq_right hN]
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμN : (∑ i, (μ i).val) ≤ N := by
      simpa [Sf] using hμ
    have hnot : e μ ≠ m := by
      intro he
      have hcoord (i : Fin n) : (μ i).val = m i := by
        have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
        simpa [e, Finsupp.equivFunOnFinite] using hi
      have hsum : (∑ i : Fin n, (μ i).val) = ∑ i, m i :=
        Finset.sum_congr rfl (fun i _ => hcoord i)
      rw [hsum] at hμN
      exact hN hμN
    simp [hnot]

/-- The variable map that keeps the first `n` variables and substitutes `T`
for the last variable. -/
private def lastVariableSubst {n : ℕ} (T : MvPolynomial (Fin n) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
  if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else T

/-- Restriction of a multi-index to the first `n` variables. -/
private def restrictLast {n : ℕ} (ν : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin n => ν (Fin.castAdd 1 i))

private theorem restrictLast_apply {n : ℕ} (ν : Fin (n + 1) →₀ ℕ) (i : Fin n) :
    restrictLast ν i = ν (Fin.castAdd 1 i) := rfl

/-- Powers of two polynomials whose coefficients agree strictly below total
degree `N` have coefficients that agree strictly below total degree `N`:
every antidiagonal summand of a degree-`< N` index has degree `< N`. -/
private theorem coeff_pow_agree {n : ℕ} (T T' : MvPolynomial (Fin n) ℂ) (N : ℕ)
    (h : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b) :
    ∀ (k : ℕ) (a : Fin n →₀ ℕ), (∑ i, a i) < N → (T ^ k).coeff a = (T' ^ k).coeff a := by
  intro k
  induction k with
  | zero =>
      intro a _
      simp [MvPolynomial.coeff_one]
  | succ k ih =>
      intro a ha
      rw [pow_succ, MvPolynomial.coeff_mul, pow_succ, MvPolynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hpadd : p.1 + p.2 = a := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsum : (∑ i : Fin n, a i) = (∑ i : Fin n, p.1 i) + (∑ i : Fin n, p.2 i) := by
        conv_lhs => rw [← hpadd]
        simp [Finsupp.add_apply, Finset.sum_add_distrib]
      have h1 : (∑ i : Fin n, p.1 i) < N := by omega
      have h2 : (∑ i : Fin n, p.2 i) < N := by omega
      rw [ih p.1 h1, h p.2 h2]

/-- The substitution of `T` for the last variable sends a monomial of the
extended ring to the monomial restricted to the first `n` variables times a
power of `T`. -/
private theorem eval₂_lastSubst_monomial_aux {n : ℕ} (T : MvPolynomial (Fin n) ℂ)
    {ν : Fin (n + 1) →₀ ℕ} {c : ℂ} :
    MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) (MvPolynomial.monomial ν c)
      = MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n) := by
  classical
  have hcast : ∀ i : Fin n, Fin.castAdd 1 i = Fin.castSucc i := fun _ => rfl
  have hrestrict : ∀ i : Fin n, ν (Fin.castSucc i) = restrictLast ν i := fun i =>
    (congrArg ν (hcast i)).trans (restrictLast_apply ν i)
  have hmon : MvPolynomial.monomial (restrictLast ν) c
      = MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ restrictLast ν i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype (restrictLast ν)
      (fun i e => MvPolynomial.X i ^ e) (fun _ => by simp)]
  have hsub1 : ∀ j : Fin n, lastVariableSubst T (Fin.castSucc j) = MvPolynomial.X j := by
    intro j
    simp only [lastVariableSubst]
    rw [dite_eq_left (show (Fin.castSucc j).val < n from j.isLt)]
    exact congrArg MvPolynomial.X (Fin.ext rfl)
  have hsub2 : lastVariableSubst T (Fin.last n) = T := by
    simp only [lastVariableSubst]
    rw [dite_eq_right (by simp : ¬((Fin.last n).val < n))]
  have hsplit : (∏ i : Fin (n + 1), lastVariableSubst T i ^ ν i)
      = (∏ j : Fin n, MvPolynomial.X j ^ restrictLast ν j) * T ^ ν (Fin.last n) := by
    rw [Fin.prod_univ_castSucc, hsub2]
    simp only [hsub1, hrestrict]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) (MvPolynomial.monomial ν c)
        = MvPolynomial.C c * (ν.prod fun i k => lastVariableSubst T i ^ k) :=
      MvPolynomial.eval₂Hom_monomial MvPolynomial.C (lastVariableSubst T) ν c
    _ = MvPolynomial.C c * ∏ i : Fin (n + 1), lastVariableSubst T i ^ ν i := by
      rw [Finsupp.prod_fintype ν (fun i k => lastVariableSubst T i ^ k) (fun _ => by simp)]
    _ = MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n) := by
      rw [hsplit, hmon, mul_assoc]

/-- The coefficient at `m` of one substituted monomial agrees for `T` and
`T'`: if the restricted index is below `m` the remaining index has total
degree `< N`, where `T` and `T'` agree; otherwise the restricted index is
zero and the monomial of `F` is pure-last, so its coefficient vanishes. -/
private theorem coeff_monomial_lastSubst_agree {n : ℕ} (T T' : MvPolynomial (Fin n) ℂ)
    (N : ℕ) (m : Fin n →₀ ℕ) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ)
    (hc : (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 → c = 0)
    (hT : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b)
    (hm : (∑ i, m i) = N) :
    (MvPolynomial.monomial (restrictLast ν) c * T ^ ν (Fin.last n)).coeff m
      = (MvPolynomial.monomial (restrictLast ν) c * T' ^ ν (Fin.last n)).coeff m := by
  classical
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  by_cases hf : restrictLast ν ≤ m
  · rw [ite_eq_left hf, ite_eq_left hf]
    by_cases hdeg : (∑ i : Fin n, (m - restrictLast ν) i) < N
    · rw [coeff_pow_agree T T' N hT (ν (Fin.last n)) (m - restrictLast ν) hdeg]
    · have hpt : ∀ i : Fin n, (m - restrictLast ν) i + restrictLast ν i = m i := fun i =>
        tsub_add_cancel_of_le (Finsupp.le_def.mp hf i)
      have hadd : (∑ i : Fin n, (m - restrictLast ν) i) + (∑ i : Fin n, restrictLast ν i)
          = (∑ i : Fin n, m i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => hpt i)
      have hz : (∑ i : Fin n, restrictLast ν i) = 0 := by omega
      have hp : (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 := by
        rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => (restrictLast_apply ν i).symm)]
        exact hz
      rw [hc hp, zero_mul, zero_mul]
  · rw [ite_eq_right hf, ite_eq_right hf]

/-- The coefficient of the substitution of `T` for the last variable depends
only on the coefficients of `T` of total degree below `N = ∑ m`, away from
the pure-last monomials of `F`, whose coefficients vanish. -/
private theorem eval₂_lastSubst_coeff_congr_aux {n : ℕ} (F : MvPolynomial (Fin (n + 1)) ℂ)
    (T T' : MvPolynomial (Fin n) ℂ) (m : Fin n →₀ ℕ) (N : ℕ)
    (hpure : ∀ ν : Fin (n + 1) →₀ ℕ, (∑ i : Fin n, ν (Fin.castAdd 1 i)) = 0 → F.coeff ν = 0)
    (hT : ∀ b : Fin n →₀ ℕ, (∑ i, b i) < N → T.coeff b = T'.coeff b)
    (hm : (∑ i, m i) = N) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T) F).coeff m
      = (MvPolynomial.eval₂Hom MvPolynomial.C (lastVariableSubst T') F).coeff m := by
  classical
  rw [MvPolynomial.as_sum F, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun ν hν => ?_)
  rw [eval₂_lastSubst_monomial_aux T, eval₂_lastSubst_monomial_aux T']
  exact coeff_monomial_lastSubst_agree T T' N m ν (F.coeff ν) (hpure ν) hT hm


/- A derivative in the last coordinate, at a point of an open set where the function vanishes
whenever the earlier coordinates are zero, is zero: the affine line in that direction preserves
the earlier coordinates and meets the open set in a neighbourhood of the base point. -/
private lemma fderiv_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (f : (Fin (n + 1) → ℂ) → ℂ) {Y : Fin (n + 1) → ℂ}
    (hY : Y ∈ U) (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0)
    (hf : ∀ Z, Z ∈ U → (∀ i : Fin n, Z (Fin.castAdd 1 i) = 0) → f Z = 0) :
    fderiv ℂ f Y (Pi.single (Fin.last n) 1) = 0 := by
  by_cases hd : DifferentiableAt ℂ f Y
  · let v : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    let line : ℂ → Fin (n + 1) → ℂ := fun s => Y + s • v
    let L : ℂ →L[ℂ] (Fin (n + 1) → ℂ) := ContinuousLinearMap.toSpanSingleton ℂ v
    have hlineContinuous : Continuous line := by
      have hlineEq : line = fun s => Y + L s := by
        funext s
        simp [line, L, v, ContinuousLinearMap.toSpanSingleton_apply]
      rw [hlineEq]
      exact continuous_const.add L.continuous
    let V : Set ℂ := {s | line s ∈ U}
    have hV : IsOpen V := hU.preimage hlineContinuous
    have hV0 : (0 : ℂ) ∈ V := by
      change line 0 ∈ U
      simpa [line] using hY
    have hlineFast : ∀ s i, line s (Fin.castAdd 1 i) = 0 := by
      intro s i
      have hne : Fin.castAdd 1 i ≠ Fin.last n := Fin.castSucc_ne_last i
      simp [line, v, hfast i, hne]
    have hEq : EqOn (fun s => f (line s)) (fun _ : ℂ => (0 : ℂ)) V := by
      intro s hs
      exact hf (line s) hs (hlineFast s)
    have hderivZero : deriv (fun s => f (line s)) 0 = 0 := by
      rw [← derivWithin_of_isOpen hV hV0]
      rw [derivWithin_congr hEq (hEq hV0)]
      simp
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add Y
    have hd' : HasFDerivAt f (fderiv ℂ f Y) (line 0) := by
      simpa [line] using hd.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => f (line s))
        ((fderiv ℂ f Y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := f) (f := line) (x := (0 : ℂ)) hd' hlineHas)
    have hformula : deriv (fun s => f (line s)) 0 =
        fderiv ℂ f Y (Pi.single (Fin.last n) 1) := by
      rw [deriv, hcomp.fderiv]
      simp [L, v]
    rw [hformula] at hderivZero
    exact hderivZero
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/- Iterated profile derivatives along a word that uses only the last coordinate vanish on the
fast-zero slice, by induction on the word. -/
private lemma complexProfileJet_last_zero_of_fast_slice {n : ℕ}
    (U : Set (Fin (n + 1) → ℂ)) (hU : IsOpen U)
    (w : List (Fin (n + 1))) (hw : ∀ i ∈ w, i = Fin.last n)
    (f : (Fin (n + 1) → ℂ) → ℂ)
    (hf : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → f Y = 0)
    {Y : Fin (n + 1) → ℂ} (hY : Y ∈ U)
    (hfast : ∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) :
    complexProfileJet w f Y = 0 := by
  induction w generalizing Y hY hfast with
  | nil =>
      simpa [complexProfileJet] using hf Y hY hfast
  | cons i rest ih =>
      have hi : i = Fin.last n := hw i (by simp)
      subst i
      simp only [complexProfileJet]
      apply fderiv_last_zero_of_fast_slice U hU (complexProfileJet rest f) hY hfast
      intro Z hZ hZfast
      exact ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)) hZ hZfast

/- Proof sketch. `S.zero_fast`: `G(X, 0, 0, z) = 0` for `‖X‖ < S.profileRadius`,
`‖z - S.stateCenter‖ < S.stateRadius` and ordinary slots in the parameter ball. At `x` in the
domain these hold for `X` the profiles (`hroom`), all `z` near `x.2` (strict state bound,
`hr`) and the ordinary slots (`hη`). So the function `y ↦ additiveBFieldValue … x (fast y) (x.2 + y last)`
vanishes on a neighbourhood of `0` intersected with `{y | fast y = 0}`. A multi-index `α` with
`α (Fin.castAdd 1 i) = 0` for all `i` differentiates only in the last coordinate; its jet at `0`
is the iterated derivative of the zero function of the last coordinate (the word consists of
`Fin.last` only; `complexProfileJet` of a function vanishing near `0` along that line: show by
induction on the word that the jet restricted to the line `{fast = 0}` is the jet of the
restriction, which is `0`). -/

/-! ### Residual coefficients: independence from the inner modulus -/

/-- The Taylor coefficients of the field in the state increment alone vanish, because the field
vanishes when both fast arguments vanish. Source: `06-additive.tex:62–79,252–256`. -/
private theorem residual_taylor_pure {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) {q R : ℝ} (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius upper q R)
    (α : Fin (S.left.count + S.right.count + 1) → ℕ) (hα : ∀ i, α (Fin.castAdd 1 i) = 0) :
    additiveBFieldTaylor T.geometry S upper q R x α = 0 := by
  let n : ℕ := S.left.count + S.right.count
  let profiles : ComplexSpace (S.slow.count + 1) :=
    lateralSlowProfiles T.geometry S.slow upper q R x.1
  let X : ComplexSpace S.slow.count := fun i => profiles (Fin.castAdd 1 i)
  let ηη : ComplexSpace S.ordinaryDimension :=
    fun i => x.1.2.2 (Fin.natAdd (S.slow.count + 1) i)
  have hprofiles : ‖profiles‖ < S.profileRadius :=
    lt_of_lt_of_le (T.profile_room upper q R x hq hR hx) (min_le_left _ _)
  have hXnorm : ‖X‖ < S.profileRadius := by
    refine lt_of_le_of_lt ?_ hprofiles
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg profiles)).2 ?_
    intro i
    simpa [X] using norm_le_pi_norm profiles (Fin.castAdd 1 i)
  have hx' := hx
  simp only [additiveBParameterDomain, Set.mem_ofPred_eq] at hx'
  obtain ⟨_, _, hbox, hstate⟩ := hx'
  simp only [radialProfileBox, Set.mem_ofPred_eq] at hbox
  obtain ⟨_, hparam⟩ := hbox
  have hηηlt : ‖ηη - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le (by simpa [ηη] using hparam) T.parameterRadius_small.le
  have hstateS : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius :=
    lt_of_lt_of_le hstate (by linarith [T.stateRadius_small, S.stateRadius_positive])
  let U : Set (Fin (n + 1) → ℂ) :=
    {Y | ‖x.2 + Y (Fin.last n) - (S.stateCenter : ℂ)‖ < S.stateRadius}
  have hU : IsOpen U := by
    have hEq : U =
        (fun Y : Fin (n + 1) → ℂ => x.2 + Y (Fin.last n)) ⁻¹'
          Metric.ball (S.stateCenter : ℂ) S.stateRadius := by
      ext Y
      simp only [U, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    rw [hEq]
    exact Metric.isOpen_ball.preimage
      (continuous_const.add (continuous_apply (Fin.last n)))
  have h0 : (0 : Fin (n + 1) → ℂ) ∈ U := by
    simpa [U, Pi.zero_apply, add_zero] using hstateS
  let g : (Fin (n + 1) → ℂ) → ℂ := fun Y =>
    additiveBFieldValue T.geometry S upper q R x
      (fun i => Y (Fin.castAdd 1 i)) (x.2 + Y (Fin.last n))
  have hg : ∀ Y, Y ∈ U → (∀ i : Fin n, Y (Fin.castAdd 1 i) = 0) → g Y = 0 := by
    intro Y hY hfast
    have hLeft : (fun i : Fin S.left.count =>
        Y (Fin.castAdd 1 (Fin.castAdd S.right.count i))) = 0 := by
      funext i
      exact hfast (Fin.castAdd S.right.count i)
    have hRight : (fun i : Fin S.right.count =>
        Y (Fin.castAdd 1 (Fin.natAdd S.left.count i))) = 0 := by
      funext i
      exact hfast (Fin.natAdd S.left.count i)
    have hz : ‖x.2 + Y (Fin.last n) - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [U] using hY
    unfold g additiveBFieldValue
    rw [hLeft, hRight]
    exact S.zero_fast X (x.2 + Y (Fin.last n)) ηη hXnorm hz hηηlt
  have hα' : ∀ i : Fin (n + 1), i ≠ Fin.last n → α i = 0 := by
    intro i hi
    obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last hi
    rw [← hj]
    exact hα j
  let word : List (Fin (n + 1)) :=
    (List.finRange (n + 1)).flatMap (fun i => List.replicate (α i) i)
  have hword : ∀ i, i ∈ word → i = Fin.last n := by
    intro i hi
    rcases List.mem_flatMap.mp hi with ⟨j, _, hij⟩
    have hij' : i = j := List.eq_of_mem_replicate hij
    have hpos : α j ≠ 0 := (List.mem_replicate.mp hij).1
    have hj' : j = Fin.last n := by
      by_contra hne
      exact hpos (hα' j hne)
    exact hij'.trans hj'
  have hjet : complexProfileJet word g 0 = 0 :=
    complexProfileJet_last_zero_of_fast_slice U hU word hword g hg h0 (by intro i; simp)
  have happ (Y : Fin (n + 1) → ℂ) : Fin.append Y (0 : Fin 0 → ℂ) = Y := by
    rw [show (0 : Fin 0 → ℂ) = Fin.elim0 from Subsingleton.elim _ _, Fin.append_elim0]
    simp
  have hfun : (fun Y : Fin (n + 1) → ℂ =>
      additiveBFieldValue T.geometry S upper q R x
        (fun i => (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.castAdd 1 i))
        (x.2 + (Fin.append Y (0 : Fin 0 → ℂ)) (Fin.last n))) = g := by
    funext Y
    rw [happ Y]
  unfold additiveBFieldTaylor profileTaylorCoefficient
  rw [hfun, hjet]
  simp only [zero_div]

/-- The field Taylor coefficients at two points agree when the slow profiles, the ordinary
slots and the states agree. The field reads the point only through these data. -/
private theorem residual_taylor_congr (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool)
    {q₁ q₂ R : ℝ} {x₁ x₂ : AdditiveBPoint S}
    (hprof : lateralSlowProfiles G S.slow upper q₁ R x₁.1 = lateralSlowProfiles G S.slow upper q₂ R x₂.1)
    (hord : ∀ i : Fin S.ordinaryDimension,
      x₁.1.2.2 (Fin.natAdd (S.slow.count + 1) i) = x₂.1.2.2 (Fin.natAdd (S.slow.count + 1) i))
    (hstate : x₁.2 = x₂.2) :
    additiveBFieldTaylor G S upper q₁ R x₁ = additiveBFieldTaylor G S upper q₂ R x₂ := by
  have hval : ∀ (fast : ComplexSpace (S.left.count + S.right.count)) (v : ℂ),
      additiveBFieldValue G S upper q₁ R x₁ fast v = additiveBFieldValue G S upper q₂ R x₂ fast v := by
    intro fast v
    unfold additiveBFieldValue
    have e1 : (fun i : Fin S.slow.count => lateralSlowProfiles G S.slow upper q₁ R x₁.1 (Fin.castAdd 1 i)) =
        (fun i => lateralSlowProfiles G S.slow upper q₂ R x₂.1 (Fin.castAdd 1 i)) :=
      funext fun i => congrFun hprof _
    have e2 : (fun i : Fin S.ordinaryDimension => x₁.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
        (fun i => x₂.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) := funext hord
    rw [e1, e2]
  unfold additiveBFieldTaylor
  simp only [hval, hstate]

/-- The composed coefficient of `μ` at two points depends only on the transform coefficients of
smaller total fast degree, when the Taylor coefficients of the field with zero fast part vanish.
Source: `06-additive.tex:252–256,268–272,373–379`. -/
private theorem residual_composition_congr (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) {q₁ q₂ R : ℝ} (t₁ t₂ : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S)
    {x₁ x₂ : AdditiveBPoint S}
    (hpure₁ : ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ,
      (∀ i, α (Fin.castAdd 1 i) = 0) → additiveBFieldTaylor G S upper q₁ R x₁ α = 0)
    (hF : additiveBFieldTaylor G S upper q₁ R x₁ = additiveBFieldTaylor G S upper q₂ R x₂)
    (hlow : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → t₁ ν x₁ = t₂ ν x₂) :
    additiveBCompositionCoefficient G S upper q₁ R t₁ μ x₁ =
      additiveBCompositionCoefficient G S upper q₂ R t₂ μ x₂ := by
  classical
  have hunfold : ∀ (q : ℝ) (x : AdditiveBPoint S) (u : AdditiveResidualCoefficients S),
      additiveBCompositionCoefficient G S upper q R u μ x =
        (MvPolynomial.eval₂Hom MvPolynomial.C
            (fun i : Fin (S.left.count + S.right.count + 1) =>
              if h : i.val < S.left.count + S.right.count then MvPolynomial.X ⟨i.val, h⟩
              else finiteFastPolynomial (additiveFastDegree μ) (fun ν => u ν x))
            (finiteFastPolynomial (additiveFastDegree μ)
              (additiveBFieldTaylor G S upper q R x))).coeff
          (Finsupp.equivFunOnFinite.symm μ) := fun q x u => rfl
  rw [hunfold q₁ x₁ t₁, hunfold q₂ x₂ t₂, ← hF]
  have hT : ∀ b : Fin (S.left.count + S.right.count) →₀ ℕ,
      (∑ i, b i) < additiveFastDegree μ →
      (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t₁ ν x₁)).coeff b
        = (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t₂ ν x₂)).coeff b := by
    intro b hb
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos (le_of_lt hb), if_pos (le_of_lt hb)]
    exact hlow (fun i => b i) hb
  have hpureF : ∀ ν : Fin (S.left.count + S.right.count + 1) →₀ ℕ,
      (∑ i : Fin (S.left.count + S.right.count), ν (Fin.castAdd 1 i)) = 0 →
      (finiteFastPolynomial (additiveFastDegree μ)
        (additiveBFieldTaylor G S upper q₁ R x₁)).coeff ν = 0 := by
    intro ν hν
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    by_cases hle : (∑ i, ν i) ≤ additiveFastDegree μ
    · rw [if_pos hle]
      refine hpure₁ (fun i => ν i) (fun i => ?_)
      have h0i : ν (Fin.castAdd 1 i) = 0 := by
        have hle1 : ν (Fin.castAdd 1 i) ≤ ∑ j : Fin (S.left.count + S.right.count),
            ν (Fin.castAdd 1 j) :=
          Finset.single_le_sum (f := fun j : Fin (S.left.count + S.right.count) =>
            ν (Fin.castAdd 1 j)) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      exact h0i
    · rw [if_neg hle]
  exact Hilbert16.AdditiveB.eval₂_lastSubst_coeff_congr_aux
    (finiteFastPolynomial (additiveFastDegree μ) (additiveBFieldTaylor G S upper q₁ R x₁))
    (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t₁ ν x₁))
    (finiteFastPolynomial (additiveFastDegree μ) (fun ν => t₂ ν x₂))
    (Finsupp.equivFunOnFinite.symm μ) (additiveFastDegree μ) hpureF hT
    (by simp [additiveFastDegree])

private lemma fastDegree_pos_of_ne_zero {n : ℕ} {ν : Fin n → ℕ} (h : ν ≠ 0) :
    0 < additiveFastDegree ν := by
  by_contra h0
  have heq : additiveFastDegree ν = 0 := Nat.le_zero.mp (not_lt.mp h0)
  apply h
  funext i
  have : ν i ≤ additiveFastDegree ν :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [heq] at this
  simpa using Nat.le_zero.mp this

/-- The drift product of `μ` at two points depends only on the coefficients of smaller total fast
degree, when neither the transformation nor the drift has a constant term.
Source: `06-additive.tex:262–272`. -/
private theorem residual_drift_congr (S : AdditiveBSpec) (t₁ t₂ c₁ c₂ : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) {x₁ x₂ : AdditiveBPoint S}
    (h0₁ : ∀ y : AdditiveBPoint S, t₁ 0 y = 0) (h0₂ : ∀ y : AdditiveBPoint S, t₂ 0 y = 0)
    (hc0₁ : ∀ y : AdditiveBPoint S, c₁ 0 y = 0) (hc0₂ : ∀ y : AdditiveBPoint S, c₂ 0 y = 0)
    (hu : x₁.2 = x₂.2)
    (ht : ∀ ν, additiveFastDegree ν < additiveFastDegree μ →
      (fun w => t₁ ν (x₁.1, w)) =ᶠ[nhds x₂.2] (fun w => t₂ ν (x₂.1, w)))
    (hc : ∀ ν, additiveFastDegree ν < additiveFastDegree μ → c₁ ν x₁ = c₂ ν x₂) :
    additiveBDriftProduct S t₁ c₁ μ x₁ = additiveBDriftProduct S t₂ c₂ μ x₂ := by
  classical
  unfold additiveBDriftProduct
  rw [hu, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq => ?_
  obtain ⟨p, q⟩ := pq
  have hpqEq : p + q = Finsupp.equivFunOnFinite.symm μ :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
  have hsum : ∀ i, p i + q i = μ i := by
    intro i
    rw [← Finsupp.add_apply, hpqEq]
    rfl
  have hp_le : ∀ i, p i ≤ μ i := fun i => by
    calc p i ≤ p i + q i := Nat.le_add_right (p i) (q i)
    _ = μ i := hsum i
  have hq_le : ∀ i, q i ≤ μ i := fun i => by
    calc q i ≤ p i + q i := Nat.le_add_left (q i) (p i)
    _ = μ i := hsum i
  have hpN : (∑ i, p i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hp_le i
  have hqN : (∑ i, q i) ≤ additiveFastDegree μ := by
    unfold additiveFastDegree
    exact Finset.sum_le_sum fun i _ => hq_le i
  have hsum_deg : additiveFastDegree (fun i => p i) + additiveFastDegree (fun i => q i) =
      additiveFastDegree μ := by
    unfold additiveFastDegree
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hsum i
  simp only [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff, if_pos hpN, if_pos hqN]
  by_cases hp0 : (fun i => p i) = 0
  · have hpt₁ : (fun w => t₁ (fun i => p i) (x₁.1, w)) = fun _ => (0 : ℂ) := by
      funext w
      have : (fun i => p i) = 0 := hp0
      rw [this]
      exact h0₁ _
    have hpt₂ : (fun w => t₂ (fun i => p i) (x₂.1, w)) = fun _ => (0 : ℂ) := by
      funext w
      have : (fun i => p i) = 0 := hp0
      rw [this]
      exact h0₂ _
    have hd₁ : deriv (fun w => t₁ (fun i => p i) (x₁.1, w)) x₂.2 = 0 := by
      rw [hpt₁, deriv_const]
    have hd₂ : deriv (fun w => t₂ (fun i => p i) (x₂.1, w)) x₂.2 = 0 := by
      rw [hpt₂, deriv_const]
    rw [hd₁, hd₂, zero_mul, zero_mul]
  · by_cases hq0 : (fun i => q i) = 0
    · have hqc₁ : c₁ (fun i => q i) x₁ = 0 := by
        have : (fun i => q i) = 0 := hq0
        rw [this]
        exact hc0₁ x₁
      have hqc₂ : c₂ (fun i => q i) x₂ = 0 := by
        have : (fun i => q i) = 0 := hq0
        rw [this]
        exact hc0₂ x₂
      rw [hqc₁, hqc₂, mul_zero, mul_zero]
    · have hp_deg_pos : 0 < additiveFastDegree (fun i => p i) := fastDegree_pos_of_ne_zero hp0
      have hq_deg_pos : 0 < additiveFastDegree (fun i => q i) := fastDegree_pos_of_ne_zero hq0
      have hp_lt : additiveFastDegree (fun i => p i) < additiveFastDegree μ := by omega
      have hq_lt : additiveFastDegree (fun i => q i) < additiveFastDegree μ := by omega
      have hderiv_eq : deriv (fun w => t₁ (fun i => p i) (x₁.1, w)) x₂.2 =
          deriv (fun w => t₂ (fun i => p i) (x₂.1, w)) x₂.2 :=
        (ht (fun i => p i) hp_lt).deriv_eq
      have hc_eq : c₁ (fun i => q i) x₁ = c₂ (fun i => q i) x₂ := hc (fun i => q i) hq_lt
      rw [hderiv_eq, hc_eq]

/-- Gronwall along segments: a solution of a linear ODE with a coefficient bounded on a ball, which
vanishes at the centre, vanishes on the ball. -/
private theorem residual_ode_zero_ball {δ L : ℂ → ℂ} {ζ₀ : ℂ} {r K : ℝ}
    (hd : ∀ w ∈ Metric.ball ζ₀ r, HasDerivAt δ (L w * δ w) w)
    (hK : ∀ w ∈ Metric.ball ζ₀ r, ‖L w‖ ≤ K)
    (h0 : δ ζ₀ = 0) : ∀ w ∈ Metric.ball ζ₀ r, δ w = 0 := by
  intro w hw
  set d : ℂ := w - ζ₀ with hd_def
  set f : ℝ → ℂ := fun t => δ (ζ₀ + (t : ℂ) * d) with hf_def
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ζ₀ + (t : ℂ) * d) d t := by
    intro t
    simpa using ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add ζ₀
  have hdn : ‖d‖ < r := by
    rw [hd_def, ← dist_eq_norm]
    exact Metric.mem_ball.1 hw
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ζ₀ + (t : ℂ) * d ∈ Metric.ball ζ₀ r := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg d, ht.1, ht.2]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt f (L (ζ₀ + (t : ℂ) * d) * f t * d) t := by
    intro t ht
    have h : HasDerivAt (fun t : ℝ => δ (ζ₀ + (t : ℂ) * d))
        (L (ζ₀ + (t : ℂ) * d) * δ (ζ₀ + (t : ℂ) * d) * d) t :=
      (hd _ (hmem t ht)).comp t (hline t)
    exact h
  have hcont : ContinuousOn f (Icc 0 1) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  have hf' : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt f (L (ζ₀ + (t : ℂ) * d) * f t * d) (Ici t) t :=
    fun t ht => (hderiv t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖L (ζ₀ + (t : ℂ) * d) * f t * d‖ ≤ (K * ‖d‖) * ‖f t‖ + 0 := by
    intro t ht
    have hK' := hK _ (hmem t (Ico_subset_Icc_self ht))
    rw [add_zero, norm_mul, norm_mul]
    have h1 : ‖L (ζ₀ + (t : ℂ) * d)‖ * ‖f t‖ ≤ K * ‖f t‖ :=
      mul_le_mul_of_nonneg_right hK' (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg d)
    linarith [h2, show (K * ‖d‖) * ‖f t‖ = K * ‖f t‖ * ‖d‖ by ring]
  have ha : ‖f 0‖ ≤ 0 := by
    simp [hf_def, h0]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := f)
    (f' := fun t => L (ζ₀ + (t : ℂ) * d) * f t * d) (δ := 0) (K := K * ‖d‖) (ε := 0) (a := 0) (b := 1)
    hcont hf' ha hbound
  have h1 := hgr 1 ⟨zero_le_one, le_refl _⟩
  rw [sub_zero, gronwallBound_ε0_δ0] at h1
  have hf1 : f 1 = δ w := by
    simp only [hf_def, hd_def, Complex.ofReal_one, one_mul, add_sub_cancel]
  have := norm_le_zero_iff.1 h1
  rw [← hf1]
  exact this

/-- Uniqueness for a linear ODE on a preconnected set: a solution that vanishes at one point
vanishes on the whole set, when the coefficient is locally bounded. -/
private theorem residual_uniqueness {δ L : ℂ → ℂ} {U : Set ℂ} (hpre : IsPreconnected U)
    (hδ : ∀ w ∈ U, HasDerivAt δ (L w * δ w) w)
    (hL : ∀ ζ₀ ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, Metric.ball ζ₀ r ⊆ U ∧
      ∀ w ∈ Metric.ball ζ₀ r, ‖L w‖ ≤ K)
    {v : ℂ} (hv : v ∈ U) (hv0 : δ v = 0) : ∀ w ∈ U, δ w = 0 := by
  have hopen : IsOpen {w | w ∈ U ∧ δ w = 0} := by
    rw [Metric.isOpen_iff]
    rintro ζ₀ ⟨hζ₀U, hζ₀0⟩
    obtain ⟨r, hr, K, hball, hK⟩ := hL ζ₀ hζ₀U
    refine ⟨r, hr, fun w hw => ⟨hball hw, ?_⟩⟩
    exact residual_ode_zero_ball (fun w' hw' => hδ w' (hball hw')) hK hζ₀0 w hw
  have hcl : closure {w | w ∈ U ∧ δ w = 0} ∩ U ⊆ {w | w ∈ U ∧ δ w = 0} := by
    rintro ζ ⟨hcl, hζU⟩
    refine ⟨hζU, ?_⟩
    by_contra hne
    have hcont : ContinuousAt δ ζ := (hδ ζ hζU).continuousAt
    have hev : ∀ᶠ w in nhds ζ, δ w ≠ 0 := hcont.eventually_ne hne
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.1 hcl {w | δ w ≠ 0} hev
    exact hw1 hw2.2
  have hsub := hpre.subset_of_closure_inter_subset hopen ⟨v, hv, hv, hv0⟩ hcl
  intro w hw
  exact (hsub hw).2

/-- Vertices of the lateral domain. -/
private theorem residual_vertex_pos (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    ((G.factor * R : ℝ) : ℂ) ∈ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  exact Or.inr (Metric.mem_ball_self G.vertexRadius_positive)

private theorem residual_vertex_neg (G : AdditiveLateralGeometry) (upper : Bool) (q R : ℝ) :
    ((-(G.factor * R) : ℝ) : ℂ) ∈ G.domain upper q R := by
  unfold AdditiveLateralGeometry.domain additiveExtendedPolygon
  rw [Complex.ofReal_neg]
  exact Or.inl (Or.inr (Metric.mem_ball_self G.vertexRadius_positive))


/-- One step of the induction on the total fast degree: if the two residual families agree in
all smaller fast degrees (transform and drift), then they agree in degree `μ`, at every inner
clock of the larger modulus and every state in the disk. Balanced `μ`: the transforms vanish and
the drifts are the compositions. Imbalanced `μ`: the drifts vanish and the difference of the
transforms solves a linear ODE in the clock with a locally bounded coefficient, which vanishes at
the zero-data vertex. -/
private theorem residual_step {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀)
    (h₂ : T.geometry.threshold < q₂) (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂)
    {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ T.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ T.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀)
    (hprof : ∀ ζ ∈ T.geometry.domain upper q₂ R₀,
      lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles T.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    (μ : AdditiveFastIndex S)
    (hlow : ∀ ν : AdditiveFastIndex S, additiveFastDegree ν < additiveFastDegree μ →
      ∀ ζ ∈ T.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        T.transformCoefficient upper q₁ R₀ ν ((z₁, ζ, a₁), u) =
            T.transformCoefficient upper q₂ R₀ ν ((z₂, ζ, a₂), u) ∧
          T.driftCoefficient upper q₁ R₀ ν ((z₁, ζ, a₁), u) =
            T.driftCoefficient upper q₂ R₀ ν ((z₂, ζ, a₂), u)) :
    ∀ ζ ∈ T.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      T.transformCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) =
          T.transformCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) ∧
        T.driftCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) =
          T.driftCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) := by
  classical
  have hU_open : IsOpen (T.geometry.domain upper q₂ R₀) :=
    graphCongr_domain_isOpen T.geometry upper q₂ R₀
  have hU_pre : IsPreconnected (T.geometry.domain upper q₂ R₀) :=
    Hilbert16.AdditiveA.isPreconnected_lateralDomain T.geometry upper h₂ h₂R
  have hball_open : IsOpen {u : ℂ | ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius} :=
    isOpen_lt (by fun_prop) continuous_const
  have hmem₁ : ∀ ζ ∈ T.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ((z₁, ζ, a₁), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q₁ R₀ :=
    fun ζ hζ u hu => ⟨hz₁, (Hilbert16.AdditiveA.lateralDomain_mono T.geometry upper hq).1 hζ, ha₁, hu⟩
  have hmem₂ : ∀ ζ ∈ T.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ((z₂, ζ, a₂), u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q₂ R₀ :=
    fun ζ hζ u hu => ⟨hz₂, hζ, ha₂, hu⟩
  have hpure : ∀ (q : ℝ) (x : AdditiveBPoint S), T.geometry.threshold < q → 4 * q < R₀ →
      x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius upper q R₀ →
      ∀ α : Fin (S.left.count + S.right.count + 1) → ℕ, (∀ i, α (Fin.castAdd 1 i) = 0) →
        additiveBFieldTaylor T.geometry S upper q R₀ x α = 0 :=
    fun q x hq' hR' hx α hα => residual_taylor_pure T upper hq' hR' hx α hα
  have h0t₁ : ∀ y : AdditiveBPoint S, T.transformCoefficient upper q₁ R₀ 0 y = 0 :=
    fun y => T.transform_constant_zero upper q₁ R₀ y
  have h0t₂ : ∀ y : AdditiveBPoint S, T.transformCoefficient upper q₂ R₀ 0 y = 0 :=
    fun y => T.transform_constant_zero upper q₂ R₀ y
  have hzero_drift : ∀ (q : ℝ) (y : AdditiveBPoint S), T.driftCoefficient upper q R₀ 0 y = 0 :=
    fun q y => T.drift_support upper q R₀ 0 y (Or.inl (by simp [additiveLeftCharge]))
  -- composition coefficients agree at every point of the domain and every state
  have hcompEq : ∀ ζ' ∈ T.geometry.domain upper q₂ R₀, ∀ u' : ℂ, ‖u' - (S.stateCenter : ℂ)‖ < T.stateRadius →
      additiveBCompositionCoefficient T.geometry S upper q₁ R₀ (T.transformCoefficient upper q₁ R₀) μ
          ((z₁, ζ', a₁), u') =
        additiveBCompositionCoefficient T.geometry S upper q₂ R₀ (T.transformCoefficient upper q₂ R₀) μ
          ((z₂, ζ', a₂), u') := by
    intro ζ' hζ' u' hu'
    exact residual_composition_congr T.geometry S upper (T.transformCoefficient upper q₁ R₀)
      (T.transformCoefficient upper q₂ R₀) μ
      (hpure q₁ _ h₁ h₁R (hmem₁ ζ' hζ' u' hu'))
      (residual_taylor_congr T.geometry S upper (hprof ζ' hζ') (fun i => hord i) rfl)
      (fun ν hν => (hlow ν hν ζ' hζ' u' hu').1)
  -- drift products agree at every point of the domain and every state
  have hdrEq : ∀ ζ' ∈ T.geometry.domain upper q₂ R₀, ∀ u' : ℂ, ‖u' - (S.stateCenter : ℂ)‖ < T.stateRadius →
      additiveBDriftProduct S (T.transformCoefficient upper q₁ R₀) (T.driftCoefficient upper q₁ R₀) μ
          ((z₁, ζ', a₁), u') =
        additiveBDriftProduct S (T.transformCoefficient upper q₂ R₀) (T.driftCoefficient upper q₂ R₀) μ
          ((z₂, ζ', a₂), u') := by
    intro ζ' hζ' u' hu'
    refine residual_drift_congr S _ _ _ _ μ (x₁ := ((z₁, ζ', a₁), u')) (x₂ := ((z₂, ζ', a₂), u'))
      h0t₁ h0t₂ (hzero_drift q₁) (hzero_drift q₂) rfl (fun ν hν => ?_)
      (fun ν hν => (hlow ν hν ζ' hζ' u' hu').2)
    exact Filter.eventually_of_mem (hball_open.mem_nhds hu')
      (fun u'' hu'' => (hlow ν hν ζ' hζ' u'' hu'').1)
  intro ζ hζ u hu
  by_cases himb : additiveImbalance S μ = 0
  · -- balanced: the transforms vanish and the drifts are the compositions
    have hd₁ : T.driftCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) =
        additiveBCompositionCoefficient T.geometry S upper q₁ R₀ (T.transformCoefficient upper q₁ R₀) μ
          ((z₁, ζ, a₁), u) := by
      rw [T.drift_equation upper q₁ R₀ μ ((z₁, ζ, a₁), u) h₁ h₁R (hmem₁ ζ hζ u hu), if_pos himb]
    have hd₂ : T.driftCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) =
        additiveBCompositionCoefficient T.geometry S upper q₂ R₀ (T.transformCoefficient upper q₂ R₀) μ
          ((z₂, ζ, a₂), u) := by
      rw [T.drift_equation upper q₂ R₀ μ ((z₂, ζ, a₂), u) h₂ h₂R (hmem₂ ζ hζ u hu), if_pos himb]
    refine ⟨?_, ?_⟩
    · rw [T.transform_balanced upper q₁ R₀ μ ((z₁, ζ, a₁), u) himb,
        T.transform_balanced upper q₂ R₀ μ ((z₂, ζ, a₂), u) himb]
    · rw [hd₁, hd₂]
      exact hcompEq ζ hζ u hu
  · -- imbalanced: the drifts vanish and the transforms solve a linear ODE
    have hdr₁ : T.driftCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) = 0 := by
      rw [T.drift_equation upper q₁ R₀ μ ((z₁, ζ, a₁), u) h₁ h₁R (hmem₁ ζ hζ u hu), if_neg himb]
    have hdr₂ : T.driftCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) = 0 := by
      rw [T.drift_equation upper q₂ R₀ μ ((z₂, ζ, a₂), u) h₂ h₂R (hmem₂ ζ hζ u hu), if_neg himb]
    refine ⟨?_, by rw [hdr₁, hdr₂]⟩
    -- the difference of the transforms along the clock
    have hδ : ∀ w ∈ T.geometry.domain upper q₂ R₀,
        HasDerivAt (fun w => T.transformCoefficient upper q₁ R₀ μ ((z₁, w, a₁), u) -
            T.transformCoefficient upper q₂ R₀ μ ((z₂, w, a₂), u))
          ((-((additiveImbalance S μ : ℂ) * (1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀
              (z₁, w, a₁) (Fin.last S.slow.count)) + (additiveFastPower S μ : ℂ) / w)) *
            (T.transformCoefficient upper q₁ R₀ μ ((z₁, w, a₁), u) -
              T.transformCoefficient upper q₂ R₀ μ ((z₂, w, a₂), u))) w := by
      intro w hw
      have hd₁ := T.transform_equation upper q₁ R₀ μ ((z₁, w, a₁), u) h₁ h₁R himb (hmem₁ w hw u hu)
      have hd₂ := T.transform_equation upper q₂ R₀ μ ((z₂, w, a₂), u) h₂ h₂R himb (hmem₂ w hw u hu)
      have hc := hcompEq w hw u hu
      have hdp := hdrEq w hw u hu
      have hZ : lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, w, a₁) (Fin.last S.slow.count) =
          lateralSlowProfiles T.geometry S.slow upper q₂ R₀ (z₂, w, a₂) (Fin.last S.slow.count) :=
        congrFun (hprof w hw) _
      dsimp only at hd₁ hd₂
      convert hd₁.sub hd₂ using 1
      rw [hc, hdp, hZ]
      ring
    -- a bounded coefficient near every point of the domain
    have hL : ∀ ζ₀ ∈ T.geometry.domain upper q₂ R₀, ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ,
        Metric.ball ζ₀ r ⊆ T.geometry.domain upper q₂ R₀ ∧
        ∀ w ∈ Metric.ball ζ₀ r,
          ‖-((additiveImbalance S μ : ℂ) * (1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀
              (z₁, w, a₁) (Fin.last S.slow.count)) + (additiveFastPower S μ : ℂ) / w)‖ ≤ K := by
      intro ζ₀ hζ₀
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU_open ζ₀ hζ₀
      have hn : 0 < ‖ζ₀‖ := norm_pos_iff.2 (graphCongr_domain_ne_zero T.geometry upper h₂ h₂R hζ₀)
      have hr : 0 < min ε (‖ζ₀‖ / 2) := lt_min hε (by linarith)
      refine ⟨min ε (‖ζ₀‖ / 2), hr,
        ‖(additiveImbalance S μ : ℂ)‖ * (5 / 4) + ‖(additiveFastPower S μ : ℂ)‖ / (‖ζ₀‖ / 2),
        fun w hw => hball (Metric.ball_subset_ball (min_le_left _ _) hw), ?_⟩
      intro w hw
      have hwU : w ∈ T.geometry.domain upper q₂ R₀ :=
        hball (Metric.ball_subset_ball (min_le_left _ _) hw)
      have hwn : ‖ζ₀‖ / 2 ≤ ‖w‖ := by
        have h1 : ‖w - ζ₀‖ < ‖ζ₀‖ / 2 := by
          have := Metric.mem_ball.1 hw
          rw [dist_eq_norm] at this
          exact lt_of_lt_of_le this (min_le_right _ _)
        have h2 := norm_sub_norm_le ζ₀ w
        rw [norm_sub_rev] at h2
        linarith
      have hp := T.profile_room upper q₁ R₀ ((z₁, w, a₁), u) h₁ h₁R (hmem₁ w hwU u hu)
      dsimp only at hp
      have hZ : ‖lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, w, a₁) (Fin.last S.slow.count)‖ ≤ 1 / 4 :=
        (norm_le_pi_norm _ _).trans (hp.le.trans (min_le_right _ _))
      have hZ1 : ‖1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, w, a₁) (Fin.last S.slow.count)‖ ≤ 5 / 4 := by
        calc ‖1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, w, a₁) (Fin.last S.slow.count)‖
            ≤ ‖(1 : ℂ)‖ + ‖lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, w, a₁) (Fin.last S.slow.count)‖ :=
              norm_add_le _ _
          _ ≤ 5 / 4 := by rw [norm_one]; linarith
      rw [norm_neg]
      calc ‖(additiveImbalance S μ : ℂ) * (1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀
              (z₁, w, a₁) (Fin.last S.slow.count)) + (additiveFastPower S μ : ℂ) / w‖
          ≤ ‖(additiveImbalance S μ : ℂ) * (1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀
              (z₁, w, a₁) (Fin.last S.slow.count))‖ + ‖(additiveFastPower S μ : ℂ) / w‖ := norm_add_le _ _
        _ = ‖(additiveImbalance S μ : ℂ)‖ * ‖1 + lateralSlowProfiles T.geometry S.slow upper q₁ R₀
              (z₁, w, a₁) (Fin.last S.slow.count)‖ + ‖(additiveFastPower S μ : ℂ)‖ / ‖w‖ := by
            rw [norm_mul, norm_div]
        _ ≤ ‖(additiveImbalance S μ : ℂ)‖ * (5 / 4) + ‖(additiveFastPower S μ : ℂ)‖ / (‖ζ₀‖ / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hZ1 (norm_nonneg _))
              (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hwn)
    -- the zero-data vertex lies in the domain and the difference vanishes there
    have hvU : ((if 0 < additiveImbalance S μ then -(T.geometry.factor * R₀) else
        T.geometry.factor * R₀ : ℝ) : ℂ) ∈ T.geometry.domain upper q₂ R₀ := by
      split_ifs
      · exact residual_vertex_neg T.geometry upper q₂ R₀
      · exact residual_vertex_pos T.geometry upper q₂ R₀
    have hb₁ := T.boundary upper q₁ R₀ μ z₁ a₁ u h₁ h₁R himb hz₁ ha₁ hu
    have hb₂ := T.boundary upper q₂ R₀ μ z₂ a₂ u h₂ h₂R himb hz₂ ha₂ hu
    have hv0 : T.transformCoefficient upper q₁ R₀ μ ((z₁, ((if 0 < additiveImbalance S μ then
        -(T.geometry.factor * R₀) else T.geometry.factor * R₀ : ℝ) : ℂ), a₁), u) -
        T.transformCoefficient upper q₂ R₀ μ ((z₂, ((if 0 < additiveImbalance S μ then
        -(T.geometry.factor * R₀) else T.geometry.factor * R₀ : ℝ) : ℂ), a₂), u) = 0 := by
      rw [hb₁, hb₂, sub_zero]
    have key := residual_uniqueness hU_pre hδ hL hvU hv0 ζ hζ
    exact sub_eq_zero.1 key

/-- Two residual transformations' coefficient families at the same outer modulus but different frozen inner moduli `q₁ ≤ q₂` (and
inner clocks), at points that see the same slow profiles and ordinary parameters, agree on the smaller domain, for every fast index,
state and kind (transform and drift).
Proof sketch. Induction on the total fast degree `|μ|` (strong induction; the statement for all `μ` of degree `< k`).
Transform coefficients: balanced ones are `0` (`transform_balanced`); for imbalanced `μ`, on `U := G.domain upper q₂ R₀` (open,
preconnected: `AdditiveA.isPreconnected_lateralDomain`, contained in the domain of `q₁`: `AdditiveA.lateralDomain_mono`) both solve
`t' = F_μ(ζ) - (imb (1 + Z) + p/ζ) t` (`transform_equation`) where the composition coefficient and the drift product of index `μ` are the
same polynomial in the coefficients of lower degree (equal by induction), in `t(μ)` itself linearly with a coefficient built from the field
Taylor coefficients (`additiveBFieldTaylor`, which read only the profiles `hprof`, the ordinary slots `hord` and the state), and the
diagonal `Z` is a profile; so the difference `δ` solves a homogeneous linear ODE `δ' = λ(ζ) δ` with `λ` analytic on `U`. The set where
`δ = 0` is clopen in `U` (local uniqueness: `δ(ζ) = δ(ζ₀) exp (∫ λ)` on segments) and contains the vertex
`(if 0 < imb then -factor R₀ else factor R₀)`, where both vanish (`boundary`; the vertex disk is in the domain). Drift coefficients by
`drift_equation` (the composition coefficient of balanced `μ` is a polynomial in transform coefficients of degree `≤ |μ|`, equal).
Source: `06-additive.tex:247–281,365–415`. -/
theorem residual_moduli_congr {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (upper : Bool)
    {q₁ q₂ R₀ : ℝ} (h₁ : T.geometry.threshold < q₁) (h₁R : 4 * q₁ < R₀) (h₂ : T.geometry.threshold < q₂)
    (h₂R : 4 * q₂ < R₀) (hq : q₁ ≤ q₂) {z₁ z₂ : ℂ} {a₁ a₂ : ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hz₁ : z₁ ∈ T.geometry.innerRoom upper q₁ R₀) (hz₂ : z₂ ∈ T.geometry.innerRoom upper q₂ R₀)
    (ha₁ : a₁ ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀)
    (ha₂ : a₂ ∈ radialProfileBox S.slow (complexify S.parameterCenter) T.profileRadius T.parameterRadius R₀)
    (hprof : ∀ ζ ∈ T.geometry.domain upper q₂ R₀,
      lateralSlowProfiles T.geometry S.slow upper q₁ R₀ (z₁, ζ, a₁) =
        lateralSlowProfiles T.geometry S.slow upper q₂ R₀ (z₂, ζ, a₂))
    (hord : ∀ i : Fin S.ordinaryDimension,
      a₁ (Fin.natAdd (S.slow.count + 1) i) = a₂ (Fin.natAdd (S.slow.count + 1) i))
    (μ : AdditiveFastIndex S) {u : ℂ} (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    ∀ ζ ∈ T.geometry.domain upper q₂ R₀,
      T.transformCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) = T.transformCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) ∧
        T.driftCoefficient upper q₁ R₀ μ ((z₁, ζ, a₁), u) = T.driftCoefficient upper q₂ R₀ μ ((z₂, ζ, a₂), u) := by
  have hcore : ∀ k : ℕ, ∀ ν : AdditiveFastIndex S, additiveFastDegree ν < k →
      ∀ ζ ∈ T.geometry.domain upper q₂ R₀, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        T.transformCoefficient upper q₁ R₀ ν ((z₁, ζ, a₁), u) =
            T.transformCoefficient upper q₂ R₀ ν ((z₂, ζ, a₂), u) ∧
          T.driftCoefficient upper q₁ R₀ ν ((z₁, ζ, a₁), u) =
            T.driftCoefficient upper q₂ R₀ ν ((z₂, ζ, a₂), u) := by
    intro k
    induction k with
    | zero => intro ν hν; exact absurd hν (Nat.not_lt_zero _)
    | succ k ih =>
      intro ν hν
      by_cases hlt : additiveFastDegree ν < k
      · exact ih ν hlt
      · have hkeq : additiveFastDegree ν = k := by omega
        exact residual_step T upper h₁ h₁R h₂ h₂R hq hz₁ hz₂ ha₁ ha₂ hprof hord ν
          (fun ν' hν' => ih ν' (by omega))
  intro ζ hζ
  exact hcore (additiveFastDegree μ + 1) μ (Nat.lt_succ_self _) ζ hζ u hu


end Hilbert16.AdditiveB
