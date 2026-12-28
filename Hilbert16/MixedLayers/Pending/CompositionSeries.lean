import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# State compositions are power series substitutions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem mixedStateTaylorPolynomial_finSucc_coeff (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (N j : ℕ)
    (m : Fin (S.left.count + S.right.count) →₀ ℕ) :
    (((MvPolynomial.finSuccEquiv ℂ (S.left.count + S.right.count))
      (MvPolynomial.rename (finRotate (S.left.count + S.right.count + 1))
        (mixedStateTaylorPolynomial S F N))).coeff j).coeff m =
      if Finsupp.degree m + j ≤ N then
        iteratedDeriv j (F (⇑m)) 0 / (j.factorial : ℂ) else 0 := by
  classical
  let n := S.left.count + S.right.count
  let e := finRotate (n + 1)
  let d := Finsupp.mapDomain e.symm (m.cons j)
  have hdrot : d.mapDomain e = m.cons j := by
    ext i
    simp [d, Finsupp.mapDomain_equiv_apply]
  have hfast (i : Fin n) : d (Fin.castAdd 1 i) = m i := by
    have hrot : e (Fin.castAdd 1 i) = i.succ := by
      have hi : Fin.castAdd 1 i = ⟨i.val, by omega⟩ := by
        apply Fin.ext
        rfl
      rw [hi]
      have hh := finRotate_of_lt (n := n) (k := i.val) i.isLt
      apply Fin.ext
      exact congrArg Fin.val hh
    simp [d, Finsupp.mapDomain_equiv_apply, hrot, Finsupp.cons]
  have hstate : d (Fin.last n) = j := by
    have hrot : e (Fin.last n) = 0 := by simp [e]
    simp [d, Finsupp.mapDomain_equiv_apply, hrot, Finsupp.cons]
  have hddegree : Finsupp.degree d = Finsupp.degree m + j := by
    calc
      Finsupp.degree d = Finsupp.degree (m.cons j) := by simp [d, Finsupp.degree_mapDomain]
      _ = Finsupp.degree m + j := by
        rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
        simp [Finsupp.cons, Fin.sum_univ_succ, add_comm]
  have hfastFun : (fun i : Fin n => d (Fin.castAdd 1 i)) = ⇑m := funext hfast
  have hjoint : (mixedStateTaylorPolynomial S F N).coeff d =
      if Finsupp.degree m + j ≤ N then
        iteratedDeriv j (F (⇑m)) 0 / (j.factorial : ℂ) else 0 := by
    rw [mixedStateTaylorPolynomial, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    rw [← Finsupp.degree_eq_sum d, hddegree]
    simp only [n] at hstate hfastFun ⊢
    rw [hstate, hfastFun]
  rw [MvPolynomial.finSuccEquiv_coeff_coeff]
  rw [← hdrot, MvPolynomial.coeff_rename_mapDomain (f := e) e.injective]
  exact hjoint

private theorem finiteFastProduct_coeff {n : ℕ} (N j : ℕ)
    (a φ : (Fin n → ℕ) → ℂ) (hφ0 : MvPowerSeries.constantCoeff (ser φ) = 0)
    (d : Fin n →₀ ℕ) (hd : Finsupp.degree d ≤ N) :
    (finiteFastPolynomial (N - j) a * finiteFastPolynomial N φ ^ j).coeff d =
      MvPowerSeries.coeff d (ser a * ser φ ^ j) := by
  classical
  have hP : finiteFastPolynomial N φ = MvPowerSeries.truncTotal (N + 1) (ser φ) := by
    ext e
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    simp [ser, MvPowerSeries.coeff_apply, Finsupp.degree_eq_sum]
  have hpow (e : Fin n →₀ ℕ) (he : Finsupp.degree e ≤ N) :
      (finiteFastPolynomial N φ ^ j).coeff e =
        MvPowerSeries.coeff e (ser φ ^ j) := by
    rw [hP]
    exact MvPowerSeries.coeff_truncTotal_pow (p := ser φ) (n := N + 1) (x := e)
      (m := j) (Nat.lt_succ_of_le he)
  rw [MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rcases x with ⟨u, v⟩
  have huv : u + v = d := by simpa [Finset.mem_antidiagonal] using hx
  have hdeg : Finsupp.degree u + Finsupp.degree v = Finsupp.degree d := by
    simpa only [map_add] using congrArg Finsupp.degree huv
  have hu : Finsupp.degree u ≤ N := by omega
  have hv : Finsupp.degree v ≤ N := by omega
  have hpv := hpow v hv
  by_cases hju : Finsupp.degree u ≤ N - j
  · rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    rw [ite_eq_left (by simpa [Finsupp.degree_eq_sum] using hju), hpv]
    simp [ser, MvPowerSeries.coeff_apply]
  · have hvj : Finsupp.degree v < j := by omega
    have hzero : MvPowerSeries.coeff v (ser φ ^ j) = 0 :=
      MvPowerSeries.coeff_of_lt_order
        (lt_of_lt_of_le (Nat.cast_lt.mpr hvj)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero j hφ0))
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    rw [ite_eq_right (by simpa [Finsupp.degree_eq_sum] using hju), hpv]
    simp [hzero, ser, MvPowerSeries.coeff_apply]

private theorem coeff_seriesProduct_pow_zero {n : ℕ} {f : StateSeries n}
    {φ : FastSeries n} (hφ : MvPowerSeries.constantCoeff φ = 0)
    {d : Fin n →₀ ℕ} {m : ℕ} (hd : Finsupp.degree d < m) :
    MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) = 0 := by
  have hpow : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have horder : (m : ℕ∞) ≤ (PowerSeries.coeff m f * φ ^ m).order := by
    calc
      (m : ℕ∞) = 0 + m := by simp
      _ ≤ (PowerSeries.coeff m f).order + (φ ^ m).order := add_le_add bot_le hpow
      _ ≤ (PowerSeries.coeff m f * φ ^ m).order := MvPowerSeries.le_order_mul
  exact MvPowerSeries.coeff_of_lt_order
    (lt_of_lt_of_le (Nat.cast_lt.mpr hd) horder)

private theorem coeff_vcomp_of_le_zeroConst {n : ℕ} {f : StateSeries n}
    {φ : FastSeries n} (hφ : MvPowerSeries.constantCoeff φ = 0)
    {d : Fin n →₀ ℕ} {D : ℕ} (hD : additiveFastDegree (⇑d) ≤ D) :
    MvPowerSeries.coeff d (vcomp f φ) =
      ∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
  classical
  let deg := additiveFastDegree (⇑d)
  let s := Finset.range (deg + 1)
  let t := Finset.range (D + 1)
  have hst : s ⊆ t := Finset.range_mono (Nat.add_le_add_right hD 1)
  have hdeg : Finsupp.degree d = deg := by
    rw [Finsupp.degree_eq_sum]
    rfl
  calc
    MvPowerSeries.coeff d (vcomp f φ) =
        ∑ m ∈ s, MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
      change (vcomp f φ) d = _
      rfl
    _ = ∑ m ∈ t, MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
      apply Finset.sum_subset hst
      intro m hm hms
      have hlt : Finsupp.degree d < m := by
        have hnot : ¬ m < deg + 1 := by simpa [s] using hms
        have hlt' : deg < m := by omega
        rw [hdeg]
        exact hlt'
      exact coeff_seriesProduct_pow_zero hφ hlt

/- Proof sketch. Put `N = additiveFastDegree μ`. Unfold `mixedStateComposition`,
`mixedStateTaylorPolynomial`: it is the coefficient at `μ` of
`eval₂Hom C g (∑_{(κ, j), |κ| + j ≤ N} monomial (κ, j) (T κ j))` with `g` the fast variables and
`P = finiteFastPolynomial N φ` for the state; that is `∑ T κ j X^κ P^j` (`map_sum`,
`eval₂Hom_monomial`). `P` has zero constant term (`hφ0`) and agrees with `ser φ` in degrees
`≤ N`, so `(X^κ P^j).coeff μ = coeff μ (X^κ (ser φ)^j)`, which vanishes unless `κ ≤ μ` and
`j ≤ N - |κ|`. Hence the value is `∑_{j ≤ N} coeff μ (ser (T · j) * (ser φ)^j)`, i.e.
`coeff_vcomp_of_le` with `D = N` (constant term of `ser φ` is `φ 0 = 0`). -/
/-- A state composition with a zero-constant substitute is a power series substitution. -/
theorem mixedStateComposition_eq_cf (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    {φ : MixedFastIndex S → ℂ} (hφ0 : φ 0 = 0) (μ : MixedFastIndex S) :
    mixedStateComposition S F φ μ = cf (vcomp (taylorSeries F) (ser φ)) μ := by
  classical
  let n := S.left.count + S.right.count
  let N := additiveFastDegree μ
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm μ
  let P := finiteFastPolynomial N φ
  let T := mixedStateTaylorPolynomial S F N
  let rot := finRotate (n + 1)
  let q : Polynomial (MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename rot T)
  let g : Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
  let fL : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C g
  let fR : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (Polynomial.evalRingHom P).comp
      ((MvPolynomial.finSuccEquiv ℂ n).toRingHom.comp
        (MvPolynomial.rename rot).toRingHom)
  have hmap : fL = fR := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [fL, fR, MvPolynomial.finSuccEquiv_apply, Polynomial.evalRingHom]
    · intro i
      by_cases hi : i.val < n
      · let k : Fin n := ⟨i.val, hi⟩
        have hik : i = Fin.castAdd 1 k := by
          apply Fin.ext
          rfl
        rw [hik]
        have hrot : rot (Fin.castAdd 1 k) = k.succ := by
          apply Fin.ext
          have hk : Fin.castAdd 1 k = ⟨k.val, by omega⟩ := by
            apply Fin.ext
            rfl
          rw [hk]
          exact congrArg Fin.val (finRotate_of_lt (n := n) (k := k.val) k.isLt)
        simp [fL, fR, g, rot, hrot, MvPolynomial.finSuccEquiv_X_succ]
      · have hi' : i = Fin.last n := by
          apply Fin.ext
          have hv : i.val = n :=
            Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi)
          simpa using hv
        subst i
        have hrot : rot (Fin.last n) = 0 := by simp [rot]
        simp [fL, fR, g, rot, hrot, MvPolynomial.finSuccEquiv_X_zero]
  have hEval : fL T = Polynomial.eval P q := by
    simpa [fL, fR, q, rot, Polynomial.evalRingHom] using
      congrArg (fun f : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin n) ℂ => f T) hmap
  have hcomposition : mixedStateComposition S F φ μ = (Polynomial.eval P q).coeff d := by
    simpa [mixedStateComposition, n, N, P, T, d, g, fL] using
      congrArg (fun p : MvPolynomial (Fin n) ℂ => p.coeff d) hEval
  have hqpoint (j : ℕ) (m : Fin n →₀ ℕ) :
      (q.coeff j).coeff m =
        if Finsupp.degree m + j ≤ N then
          iteratedDeriv j (F (⇑m)) 0 / (j.factorial : ℂ) else 0 := by
    simpa [q, n] using mixedStateTaylorPolynomial_finSucc_coeff S F N j m
  have hq (j : ℕ) (hj : j ≤ N) :
      q.coeff j = finiteFastPolynomial (N - j)
        (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)) := by
    ext m
    rw [hqpoint, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    have hdeg : Finsupp.degree m = ∑ i, m i := Finsupp.degree_eq_sum m
    by_cases h : Finsupp.degree m + j ≤ N
    · have h' : ∑ i, m i ≤ N - j := by rw [← hdeg]; omega
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ ∑ i, m i ≤ N - j := by
        intro hm
        apply h
        rw [hdeg]
        omega
      rw [ite_eq_right h, ite_eq_right h']
  have hqzero (j : ℕ) (hj : N < j) : q.coeff j = 0 := by
    ext m
    rw [hqpoint]
    have hfalse : ¬ Finsupp.degree m + j ≤ N := by omega
    simp [hfalse]
  have hqdeg : q.natDegree ≤ N :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hqzero j (by omega))
  have hqdeg' : q.natDegree < N + 1 := Nat.lt_succ_of_le hqdeg
  have hφ : MvPowerSeries.constantCoeff (ser φ) = 0 := by
    change MvPowerSeries.coeff (0 : Fin n →₀ ℕ) (ser φ) = 0
    simpa [MvPowerSeries.coeff_apply, ser] using hφ0
  have hdfunction : ⇑d = μ := by
    ext i
    rfl
  have hdEq : Finsupp.degree d = N := by
    unfold N
    rw [Finsupp.degree_eq_sum, hdfunction]
    rfl
  have hd : Finsupp.degree d ≤ N := hdEq.le
  rw [hcomposition, Polynomial.eval_eq_sum_range' hqdeg' P]
  rw [MvPolynomial.coeff_sum]
  have hD : additiveFastDegree (⇑d) ≤ N := by
    rw [hdfunction]
  rw [cf, coeff_vcomp_of_le_zeroConst hφ (D := N) hD]
  simp only [taylorSeries, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [hq j hjN]
  exact finiteFastProduct_coeff N j
    (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)) φ hφ d hd

end Hilbert16.MixedLayers
