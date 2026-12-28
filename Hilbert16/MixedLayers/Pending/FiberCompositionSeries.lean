import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.CompositionCongr
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Fiber compositions are joint power series substitutions
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. As for `mixedStateComposition_eq_cf` (`Pending/CompositionSeries.lean`), in
`n + 1` variables with `N = m + additiveFastDegree μ`: unfold `mixedFiberComposition`,
`mixedStateTaylorPolynomial`, `mixedFiberPolynomial`. The Taylor polynomial is
`∑ T κ j X^κ v^j` (fast monomials `X^κ` in the first `n` joint variables); substituting
`v := P` with `P = finiteFastPolynomial N (fiber array)`, which has zero constant term
(`hφ0`) and agrees with `fiberSer φ t` in joint degrees `≤ N`, the coefficient at
`(μ, m)` is `∑_{j ≤ N} coeff (μ, m) (liftF (ser (T · j)) * (fiberSer φ t)^j)`, i.e.
`coeff_vcomp_of_le` with `D = N` (`additiveFastDegree` of the joint index is `m + |μ|`). -/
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

private theorem rename_finiteFastProduct_coeff (S : MixedSpec) (N j : ℕ)
    (a : MixedFastIndex S → ℂ) {φ : MixedFastIndex S → ℂ} (hφ0 : φ 0 = 0)
    (t : ℕ → MixedFastIndex S → ℂ) (d : Fin (S.left.count + S.right.count + 1) →₀ ℕ)
    (hd : Finsupp.degree d ≤ N) :
    ((MvPolynomial.rename (Fin.castAdd 1) (finiteFastPolynomial (N - j) a)) *
      (mixedFiberPolynomial S φ t N) ^ j).coeff d =
        MvPowerSeries.coeff d (liftF (ser a) * (fiberSer φ t) ^ j) := by
  classical
  let n := S.left.count + S.right.count
  let P := mixedFiberPolynomial S φ t N
  let Ψ := fiberSer φ t
  have hInj : Function.Injective (Fin.castAdd 1 : Fin n → Fin (n + 1)) := by
    intro x y hxy
    apply Fin.ext
    simpa using congrArg Fin.val hxy
  have hNotRange : Fin.last n ∉ Set.range (Fin.castAdd 1 : Fin n → Fin (n + 1)) := by
    rintro ⟨i, hi⟩
    have hval := congrArg Fin.val hi
    simp only [Fin.val_last, Fin.val_castAdd] at hval
    omega
  have hP : P = MvPowerSeries.truncTotal (N + 1) Ψ := by
    ext e
    dsimp only [P, mixedFiberPolynomial]
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      MvPowerSeries.coeff_truncTotal_eq_ite]
    simp [Ψ, fiberSer, ser, MvPowerSeries.coeff_apply, Finsupp.degree_eq_sum]
  have hpow (e : Fin (n + 1) →₀ ℕ) (he : Finsupp.degree e ≤ N) :
      (P ^ j).coeff e = MvPowerSeries.coeff e (Ψ ^ j) := by
    rw [hP]
    exact MvPowerSeries.coeff_truncTotal_pow (p := Ψ) (n := N + 1) (x := e)
      (m := j) (Nat.lt_succ_of_le he)
  have hΨ0 : MvPowerSeries.constantCoeff Ψ = 0 := constantCoeff_fiberSer hφ0 t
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
  · by_cases hu0 : u (Fin.last n) = 0
    · let p : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => u (Fin.castAdd 1 i))
      have hp_map : p.mapDomain (Fin.castAdd 1) = u := by
        ext k
        refine Fin.lastCases ?_ (fun i => ?_) k
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hNotRange]
          exact hu0.symm
        · rw [show i.castSucc = Fin.castAdd 1 i from rfl]
          rw [Finsupp.mapDomain_apply_of_injective hInj]
          simp [p]
      have hpdeg : Finsupp.degree p = Finsupp.degree u := by
        calc
          Finsupp.degree p = Finsupp.degree (p.mapDomain (Fin.castAdd 1)) := by
            simp [Finsupp.degree_mapDomain]
          _ = Finsupp.degree u := by rw [hp_map]
      have hcoeffA : (MvPolynomial.rename (Fin.castAdd 1) (finiteFastPolynomial (N - j) a)).coeff u =
          a (fun i => u (Fin.castAdd 1 i)) := by
        have h1 : (MvPolynomial.rename (Fin.castAdd 1) (finiteFastPolynomial (N - j) a)).coeff u =
            (finiteFastPolynomial (N - j) a).coeff p := by
          conv_lhs => rw [← hp_map]
          exact MvPolynomial.coeff_rename_mapDomain (Fin.castAdd 1) hInj _ p
        rw [h1, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
        have hdeg_le : Finsupp.degree p ≤ N - j := by rwa [hpdeg]
        have hp_sum : (∑ i, p i) ≤ N - j := by rwa [← Finsupp.degree_eq_sum]
        rw [ite_eq_left hp_sum]
        have hp_coe : ⇑p = fun i => u (Fin.castAdd 1 i) := rfl
        rw [hp_coe]
      have hcoeffSer : MvPowerSeries.coeff u (liftF (ser a)) = a (fun i => u (Fin.castAdd 1 i)) := by
        have h_cf : MvPowerSeries.coeff u (liftF (ser a)) = cf (liftF (ser a)) (⇑u) := by simp [cf]
        rw [h_cf, cf_liftF]
        rw [ite_eq_left (show (⇑u) (Fin.last n) = 0 from hu0)]
        simp [cf_ser]
      rw [hcoeffA, hcoeffSer, hpv]
    · have hcoeffA : (MvPolynomial.rename (Fin.castAdd 1) (finiteFastPolynomial (N - j) a)).coeff u = 0 := by
        apply MvPolynomial.coeff_rename_eq_zero
        intro p' hp'
        have hval : (p'.mapDomain (Fin.castAdd 1)) (Fin.last n) = u (Fin.last n) :=
          congrArg (fun w : Fin (n + 1) →₀ ℕ => w (Fin.last n)) hp'
        rw [Finsupp.mapDomain_of_notMem_range _ _ hNotRange] at hval
        exact False.elim (hu0 hval.symm)
      have hcoeffSer : MvPowerSeries.coeff u (liftF (ser a)) = 0 := by
        have h_cf : MvPowerSeries.coeff u (liftF (ser a)) = cf (liftF (ser a)) (⇑u) := by simp [cf]
        rw [h_cf, cf_liftF]
        rw [ite_eq_right (show ¬ (⇑u) (Fin.last n) = 0 from hu0)]
      rw [hcoeffA, hcoeffSer, zero_mul, zero_mul]
  · have hvj : Finsupp.degree v < j := by omega
    have hzero : MvPowerSeries.coeff v (Ψ ^ j) = 0 :=
      MvPowerSeries.coeff_of_lt_order
        (lt_of_lt_of_le (Nat.cast_lt.mpr hvj)
          (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero j hΨ0))
    have hpv0 : (P ^ j).coeff v = 0 := by rw [hpv, hzero]
    rw [hpv0, hzero, mul_zero, mul_zero]

/-- A fiber composition is the coefficient of a joint power series substitution. -/
theorem mixedFiberComposition_eq_cf (S : MixedSpec) (F : MixedFastIndex S → ℂ → ℂ)
    {φ : MixedFastIndex S → ℂ} (hφ0 : φ 0 = 0) (t : ℕ → MixedFastIndex S → ℂ) (m : ℕ)
    (μ : MixedFastIndex S) :
    mixedFiberComposition S F φ t m μ =
      cf (vcomp (liftS (taylorSeries F)) (fiberSer φ t)) (Fin.append μ (fun _ : Fin 1 => m)) := by
  classical
  let n := S.left.count + S.right.count
  let N := m + additiveFastDegree μ
  let ν := Fin.append μ (fun _ : Fin 1 => m)
  let d : Fin (n + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm ν
  let P := mixedFiberPolynomial S φ t N
  let T := mixedStateTaylorPolynomial S F N
  let rot := finRotate (n + 1)
  let q : Polynomial (MvPolynomial (Fin n) ℂ) :=
    MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.rename rot T)
  let emb : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ :=
    (MvPolynomial.rename (Fin.castAdd 1)).toRingHom
  let Q : Polynomial (MvPolynomial (Fin (n + 1)) ℂ) :=
    q.map emb
  let g : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := fun i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, Nat.lt_succ_of_lt h⟩ else P
  let fL : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ :=
    MvPolynomial.eval₂Hom MvPolynomial.C g
  let fR : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ :=
    (Polynomial.evalRingHom P).comp
      ((Polynomial.mapRingHom emb).comp
        ((MvPolynomial.finSuccEquiv ℂ n).toRingHom.comp
          (MvPolynomial.rename rot).toRingHom))
  have hmap : fL = fR := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [fL, fR, MvPolynomial.finSuccEquiv_apply, Polynomial.evalRingHom,
        Polynomial.map_C, emb]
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
        simp [fL, fR, g, rot, hrot, emb, MvPolynomial.finSuccEquiv_X_succ,
          Polynomial.map_C, Polynomial.eval_C, MvPolynomial.rename_X]
      · have hi' : i = Fin.last n := by
          apply Fin.ext
          have hv : i.val = n :=
            Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt hi)
          simpa using hv
        subst i
        have hrot : rot (Fin.last n) = 0 := by simp [rot]
        simp [fL, fR, g, rot, hrot, emb, MvPolynomial.finSuccEquiv_X_zero,
          Polynomial.map_X, Polynomial.eval_X]
  have hEval : fL T = Polynomial.eval P Q := by
    simpa [fL, fR, Q, q, rot, emb, Polynomial.evalRingHom] using
      congrArg (fun f : MvPolynomial (Fin (n + 1)) ℂ →+* MvPolynomial (Fin (n + 1)) ℂ => f T) hmap
  have hcomposition : mixedFiberComposition S F φ t m μ = (Polynomial.eval P Q).coeff d := by
    simpa [mixedFiberComposition, n, N, ν, P, T, d, g, fL] using
      congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ => p.coeff d) hEval
  have hqpoint (j : ℕ) (m' : Fin n →₀ ℕ) :
      (q.coeff j).coeff m' =
        if Finsupp.degree m' + j ≤ N then
          iteratedDeriv j (F (⇑m')) 0 / (j.factorial : ℂ) else 0 := by
    simpa [q, n] using mixedStateTaylorPolynomial_finSucc_coeff S F N j m'
  have hq (j : ℕ) (hj : j ≤ N) :
      q.coeff j = finiteFastPolynomial (N - j)
        (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)) := by
    ext m'
    rw [hqpoint, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    have hdeg : Finsupp.degree m' = ∑ i, m' i := Finsupp.degree_eq_sum m'
    by_cases h : Finsupp.degree m' + j ≤ N
    · have h' : ∑ i, m' i ≤ N - j := by rw [← hdeg]; omega
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ ∑ i, m' i ≤ N - j := by
        intro hm'
        apply h
        rw [hdeg]
        omega
      rw [ite_eq_right h, ite_eq_right h']
  have hqzero (j : ℕ) (hj : N < j) : q.coeff j = 0 := by
    ext m'
    rw [hqpoint]
    have hfalse : ¬ Finsupp.degree m' + j ≤ N := by omega
    simp [hfalse]
  have hqdeg : q.natDegree ≤ N :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => hqzero j (by omega))
  have hQdeg : Q.natDegree ≤ N := le_trans Polynomial.natDegree_map_le hqdeg
  have hQdeg' : Q.natDegree < N + 1 := Nat.lt_succ_of_le hQdeg
  have hdfunction : ⇑d = ν := by
    ext i
    rfl
  have hdEq : Finsupp.degree d = N := by
    unfold N
    rw [Finsupp.degree_eq_sum, hdfunction]
    rw [Fin.sum_univ_castSucc]
    have hcast : (fun i : Fin n => ν (Fin.castSucc i)) = μ := append_castAdd μ m
    have hlast : ν (Fin.last n) = m := append_last μ m
    rw [hcast, hlast, add_comm]
    rfl
  have hd : Finsupp.degree d ≤ N := hdEq.le
  have hD : additiveFastDegree (⇑d) ≤ N := by
    change (∑ i, d i) ≤ N
    rw [← Finsupp.degree_eq_sum d]
    exact hd
  have hΨ0 : MvPowerSeries.constantCoeff (fiberSer φ t) = 0 :=
    constantCoeff_fiberSer hφ0 t
  rw [hcomposition, Polynomial.eval_eq_sum_range' hQdeg' P]
  rw [MvPolynomial.coeff_sum]
  rw [cf, coeff_vcomp_of_le_zeroConst hΨ0 (D := N) hD]
  simp only [coeff_liftS, taylorSeries, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hQcoeff : Q.coeff j = emb (q.coeff j) := Polynomial.coeff_map emb j
  rw [hQcoeff, hq j hjN]
  exact rename_finiteFastProduct_coeff S N j
    (fun κ => iteratedDeriv j (F κ) 0 / (j.factorial : ℂ)) hφ0 t d hd

end Hilbert16.MixedLayers
