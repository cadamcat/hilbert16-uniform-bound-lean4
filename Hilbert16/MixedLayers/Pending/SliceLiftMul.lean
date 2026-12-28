import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
/-!
# Fiber slices of products with lifted series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem coeff_eq_cf {n : ℕ} (p : Finsupp (Fin n) ℕ) (s : FastSeries n) :
    MvPowerSeries.coeff p s = cf s (Finsupp.equivFunOnFinite p) := by
  simp [cf]

/- Proof sketch. Coefficientwise at a fast index `κ` (`ser_ext`, `cf_slice`,
`MvPowerSeries.coeff_mul`): the antidiagonal of the joint index `(κ, m)` is summed; the lifted
factor vanishes unless its last coordinate is `0`, so only pairs `((a, 0), (b, m))` with
`a + b = κ` survive, which is the antidiagonal of `κ` (`cf_liftF`, `append_castAdd`,
`append_last`, `append_front_last`). -/
/-- The fiber slice of a product with a lifted fast series. -/
theorem slice_liftF_mul {n : ℕ} (m : ℕ) (s : FastSeries n) (t : FastSeries (n + 1)) :
    slice m (liftF s * t) = s * slice m t := by
  apply ser_ext
  intro κ
  rw [cf_slice]
  change MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m))) (liftF s * t) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ) (s * slice m t)
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp_rw [coeff_eq_cf]
  let ν : Fin (n + 1) → ℕ := Fin.append κ (fun _ : Fin 1 => m)
  let P : Finset (Finsupp (Fin (n + 1)) ℕ × Finsupp (Fin (n + 1)) ℕ) :=
    Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm ν)
  let Q : Finset (Finsupp (Fin n) ℕ × Finsupp (Fin n) ℕ) :=
    Finset.HasAntidiagonal.antidiagonal (Finsupp.equivFunOnFinite.symm κ)
  let coord (p : Finsupp (Fin (n + 1)) ℕ) : Fin (n + 1) → ℕ :=
    Finsupp.equivFunOnFinite p
  let front (p : Finsupp (Fin (n + 1)) ℕ) : Fin n → ℕ :=
    fun i => coord p (Fin.castAdd 1 i)
  let cut (p : Finsupp (Fin (n + 1)) ℕ) : Finsupp (Fin n) ℕ :=
    Finsupp.equivFunOnFinite.symm (front p)
  let extend (p : Finsupp (Fin n) ℕ) (k : ℕ) : Finsupp (Fin (n + 1)) ℕ :=
    Finsupp.equivFunOnFinite.symm
      (Fin.append (Finsupp.equivFunOnFinite p) (fun _ : Fin 1 => k))
  let I (p : Finsupp (Fin (n + 1)) ℕ × Finsupp (Fin (n + 1)) ℕ) := (cut p.1, cut p.2)
  change
    (∑ p ∈ P, cf (liftF s) (coord p.1) * cf t (coord p.2)) =
      ∑ q ∈ Q, cf s (Finsupp.equivFunOnFinite q.1) *
        cf (slice m t) (Finsupp.equivFunOnFinite q.2)
  have hfront_add {p : Finsupp (Fin (n + 1)) ℕ × Finsupp (Fin (n + 1)) ℕ}
      (hp : p ∈ P) : front p.1 + front p.2 = κ := by
    funext i
    have hi := congrArg (fun d : Finsupp (Fin (n + 1)) ℕ => d (Fin.castAdd 1 i))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    simpa [front, coord, P, ν, Finsupp.add_apply, Fin.append_left] using hi
  have hlast_right {p : Finsupp (Fin (n + 1)) ℕ × Finsupp (Fin (n + 1)) ℕ}
      (hp : p ∈ P) (h0 : p.1 (Fin.last n) = 0) : p.2 (Fin.last n) = m := by
    have hl := congrArg (fun d : Finsupp (Fin (n + 1)) ℕ => d (Fin.last n))
      (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    have hsum : p.1 (Fin.last n) + p.2 (Fin.last n) = m := by
      have hfull : (Finsupp.equivFunOnFinite.symm ν) (Fin.last n) = m := by
        simpa [ν] using append_last κ m
      rw [hfull] at hl
      simpa [Finsupp.add_apply] using hl
    omega
  have hfront_inj {a b : Finsupp (Fin (n + 1)) ℕ} {k : ℕ}
      (ha : a (Fin.last n) = k) (hb : b (Fin.last n) = k) (h : front a = front b) : a = b := by
    apply Finsupp.equivFunOnFinite.injective
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa [front, coord] using congrFun h j
    · have hj : j = 0 := Fin.subsingleton_one.elim j 0
      subst j
      have hlast : Fin.last n = Fin.natAdd n (0 : Fin 1) := rfl
      rw [← hlast]
      simp [Finsupp.equivFunOnFinite, ha, hb]
  have hfilter :
      (∑ p ∈ P, cf (liftF s) (coord p.1) * cf t (coord p.2)) =
        ∑ p ∈ P.filter (fun p => p.1 (Fin.last n) = 0),
          cf s (front p.1) * cf t (coord p.2) := by
    calc
      _ = ∑ p ∈ P, if p.1 (Fin.last n) = 0 then
            cf s (front p.1) * cf t (coord p.2) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [cf_liftF]
        by_cases h : p.1 (Fin.last n) = 0
        · simp [h, front, coord]
        · simp [h, coord]
      _ = _ := by rw [Finset.sum_filter]
  rw [hfilter]
  refine Finset.sum_bij (fun p _ => I p) ?_ ?_ ?_ ?_
  · intro p hp
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    apply Finsupp.equivFunOnFinite.injective
    funext i
    have hi := congrFun (hfront_add ((Finset.mem_filter.mp hp).1)) i
    simpa [I, cut] using hi
  · intro p hp q hq hpq
    have hp0 : p.1 (Fin.last n) = 0 := (Finset.mem_filter.mp hp).2
    have hq0 : q.1 (Fin.last n) = 0 := (Finset.mem_filter.mp hq).2
    have hpRight := hlast_right ((Finset.mem_filter.mp hp).1) hp0
    have hqRight := hlast_right ((Finset.mem_filter.mp hq).1) hq0
    have hfst : front p.1 = front q.1 := by
      have h := congrArg Prod.fst hpq
      simpa [I, cut] using congrArg Finsupp.equivFunOnFinite h
    have hsnd : front p.2 = front q.2 := by
      have h := congrArg Prod.snd hpq
      simpa [I, cut] using congrArg Finsupp.equivFunOnFinite h
    exact Prod.ext (hfront_inj hp0 hq0 hfst) (hfront_inj hpRight hqRight hsnd)
  · intro q hq
    let p := (extend q.1 0, extend q.2 m)
    have hqfun : Finsupp.equivFunOnFinite q.1 + Finsupp.equivFunOnFinite q.2 = κ := by
      funext i
      have hi := congrArg (fun d : Finsupp (Fin n) ℕ => d i)
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)
      simpa [Finsupp.add_apply] using hi
    have hp : p ∈ P := by
      apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
      apply Finsupp.equivFunOnFinite.injective
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · have hj := congrFun hqfun j
        change (Fin.append (Finsupp.equivFunOnFinite q.1) (fun _ : Fin 1 => 0))
            (Fin.castAdd 1 j) +
          (Fin.append (Finsupp.equivFunOnFinite q.2) (fun _ : Fin 1 => m))
            (Fin.castAdd 1 j) = (Fin.append κ (fun _ : Fin 1 => m)) (Fin.castAdd 1 j)
        rw [Fin.append_left, Fin.append_left, Fin.append_left]
        exact hj
      · have hj : j = 0 := Fin.subsingleton_one.elim j 0
        subst j
        change (Fin.append (Finsupp.equivFunOnFinite q.1) (fun _ : Fin 1 => 0))
            (Fin.natAdd n (0 : Fin 1)) +
          (Fin.append (Finsupp.equivFunOnFinite q.2) (fun _ : Fin 1 => m))
            (Fin.natAdd n (0 : Fin 1)) =
          (Fin.append κ (fun _ : Fin 1 => m)) (Fin.natAdd n (0 : Fin 1))
        rw [Fin.append_right, Fin.append_right, Fin.append_right]
        simp
    have hp0 : p.1 (Fin.last n) = 0 := by
      change (Fin.append (Finsupp.equivFunOnFinite q.1) (fun _ : Fin 1 => 0))
        (Fin.natAdd n (0 : Fin 1)) = 0
      rw [Fin.append_right]
    have hmap : I p = q := by
      apply Prod.ext
      · apply Finsupp.equivFunOnFinite.injective
        funext i
        change (Fin.append (Finsupp.equivFunOnFinite q.1) (fun _ : Fin 1 => 0))
          (Fin.castAdd 1 i) = Finsupp.equivFunOnFinite q.1 i
        rw [Fin.append_left]
      · apply Finsupp.equivFunOnFinite.injective
        funext i
        change (Fin.append (Finsupp.equivFunOnFinite q.2) (fun _ : Fin 1 => m))
          (Fin.castAdd 1 i) = Finsupp.equivFunOnFinite q.2 i
        rw [Fin.append_left]
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp0⟩, hmap⟩
  · intro p hp
    have hpMem := (Finset.mem_filter.mp hp).1
    have hp0 : p.1 (Fin.last n) = 0 := (Finset.mem_filter.mp hp).2
    have hpRight := hlast_right hpMem hp0
    have hfst : Finsupp.equivFunOnFinite (cut p.1) = front p.1 := by simp [cut]
    have hsnd : Finsupp.equivFunOnFinite (cut p.2) = front p.2 := by simp [cut]
    have happend : Fin.append (front p.2) (fun _ : Fin 1 => m) = coord p.2 := by
      have h := append_front_last (coord p.2)
      have hm : (fun _ : Fin 1 => m) = fun _ : Fin 1 => coord p.2 (Fin.last n) := by
        funext j
        have hj : j = 0 := Fin.subsingleton_one.elim j 0
        subst j
        simpa [coord, Finsupp.equivFunOnFinite] using hpRight.symm
      rw [← hm] at h
      exact h
    rw [cf_slice, hfst, hsnd, happend]

end Hilbert16.MixedLayers
