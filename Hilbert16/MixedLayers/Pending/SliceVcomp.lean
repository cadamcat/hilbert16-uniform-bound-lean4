import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# Fiber slices of a substitution: Taylor expansion at the graph
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem coeff_pow_zero_of_degree_lt {n : ℕ} (φ : FastSeries n)
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {m : ℕ}
    (hd : d.degree < m) : MvPowerSeries.coeff d (φ ^ m) = 0 := by
  exact MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
    (m := 1) (by simp [hφ]) (by omega)

private theorem coeff_vcomp_trunc {n : ℕ} {f : StateSeries n} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {D : ℕ}
    (hD : additiveFastDegree (⇑d) ≤ D) :
    MvPowerSeries.coeff d (vcomp f φ) =
      ∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
  classical
  change (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)) = _
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m hm hmn
  have hdm : additiveFastDegree (⇑d) < m := by
    rw [Finset.mem_range] at hm hmn
    omega
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have hpEq : p.1 + p.2 = d := by
    exact (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).mp hp
  have hple : p.2.degree ≤ d.degree := by
    apply Finsupp.degree_mono
    intro i
    have hcoord : p.1 i + p.2 i = d i := by
      simpa only [Finsupp.add_apply] using congrArg (fun x : (Fin n →₀ ℕ) => x i) hpEq
    omega
  have hddeg : d.degree < m := by
    simpa [additiveFastDegree, Finsupp.degree_eq_sum] using hdm
  have hzero := coeff_pow_zero_of_degree_lt φ hφ (lt_of_le_of_lt hple hddeg)
  rw [hzero, mul_zero]

private def sliceJointIndex {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) : Fin (n + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m))

private def sliceJointFront {n : ℕ} (d : Fin (n + 1) →₀ ℕ) : Fin n → ℕ :=
  fun i => Finsupp.equivFunOnFinite d (Fin.castAdd 1 i)

private def sliceJointFiber {n : ℕ} (d : Fin (n + 1) →₀ ℕ) : ℕ :=
  Finsupp.equivFunOnFinite d (Fin.last n)

private def sliceJointFast {n : ℕ} (d : Fin (n + 1) →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (sliceJointFront d)

private theorem coeff_sliceJointIndex {n : ℕ} (s : FastSeries (n + 1))
    (κ : Fin n → ℕ) (m : ℕ) :
    MvPowerSeries.coeff (sliceJointIndex κ m) s = cf (slice m s) κ := by
  simpa [sliceJointIndex, cf] using (cf_slice m s κ).symm

private theorem slice_zero_liftF {n : ℕ} (s : FastSeries n) : slice 0 (liftF s) = s := by
  apply ser_ext
  intro κ
  rw [cf_slice, cf_liftF, append_last, append_castAdd]
  rfl

private theorem sliceJointIndex_front {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) :
    sliceJointFront (sliceJointIndex κ m) = κ := by
  funext i
  simp [sliceJointFront, sliceJointIndex, Fin.append_left]

private theorem sliceJointIndex_fiber {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) :
    sliceJointFiber (sliceJointIndex κ m) = m := by
  simp [sliceJointFiber, sliceJointIndex, append_last]

private theorem sliceJointIndex_split {n : ℕ} (d : Fin (n + 1) →₀ ℕ) :
    sliceJointIndex (sliceJointFront d) (sliceJointFiber d) = d := by
  apply Finsupp.equivFunOnFinite.injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.append (sliceJointFront d) (fun _ : Fin 1 => sliceJointFiber d)
      (Fin.last n) = d (Fin.last n)
    rw [append_last]
    rfl
  · change Fin.append (sliceJointFront d) (fun _ : Fin 1 => sliceJointFiber d)
      (Fin.castAdd 1 j) = d (Fin.castAdd 1 j)
    rw [Fin.append_left]
    rfl

private theorem sliceJointIndex_add {n : ℕ} (κ₁ κ₂ : Fin n → ℕ) (m₁ m₂ : ℕ) :
    sliceJointIndex (κ₁ + κ₂) (m₁ + m₂) =
      sliceJointIndex κ₁ m₁ + sliceJointIndex κ₂ m₂ := by
  apply Finsupp.equivFunOnFinite.injective
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [sliceJointIndex, Finsupp.add_apply, append_last]
  · change Fin.append (κ₁ + κ₂) (fun _ : Fin 1 => m₁ + m₂) (Fin.castAdd 1 j) =
      Fin.append κ₁ (fun _ : Fin 1 => m₁) (Fin.castAdd 1 j) +
        Fin.append κ₂ (fun _ : Fin 1 => m₂) (Fin.castAdd 1 j)
    rw [Fin.append_left, Fin.append_left, Fin.append_left]
    rfl

private theorem additiveFastDegree_sliceJointIndex {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) :
    additiveFastDegree (⇑(sliceJointIndex κ m)) = additiveFastDegree κ + m := by
  simp only [additiveFastDegree, sliceJointIndex, Fin.sum_univ_castSucc]
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  change (∑ i : Fin n,
      Fin.append κ (fun _ : Fin 1 => m) (Fin.castAdd 1 i)) +
      Fin.append κ (fun _ : Fin 1 => m) (Fin.last n) = (∑ i : Fin n, κ i) + m
  simp_rw [Fin.append_left]
  rw [append_last]

private theorem sliceJointFront_add {n : ℕ} (d₁ d₂ : Fin (n + 1) →₀ ℕ) :
    sliceJointFront (d₁ + d₂) = sliceJointFront d₁ + sliceJointFront d₂ := by
  funext i
  simp [sliceJointFront, Finsupp.add_apply]

private theorem sliceJointFiber_add {n : ℕ} (d₁ d₂ : Fin (n + 1) →₀ ℕ) :
    sliceJointFiber (d₁ + d₂) = sliceJointFiber d₁ + sliceJointFiber d₂ := by
  simp [sliceJointFiber, Finsupp.add_apply]

private theorem slice_liftF_mul_local {n : ℕ} (m : ℕ) (s : FastSeries n)
    (t : FastSeries (n + 1)) : slice m (liftF s * t) = s * slice m t := by
  classical
  apply ser_ext
  intro κ
  rw [cf_slice]
  change MvPowerSeries.coeff (sliceJointIndex κ m) (liftF s * t) =
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ) (s * slice m t)
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  let d := sliceJointIndex κ m
  let dFast := Finsupp.equivFunOnFinite.symm κ
  let source := (Finset.HasAntidiagonal.antidiagonal d).filter
    (fun p => sliceJointFiber p.1 = 0)
  have hfilter :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        MvPowerSeries.coeff p.1 (liftF s) * MvPowerSeries.coeff p.2 t) =
      ∑ p ∈ source,
        MvPowerSeries.coeff p.1 (liftF s) * MvPowerSeries.coeff p.2 t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hne : sliceJointFiber p.1 ≠ 0 := by
      intro hzero
      exact hnot (Finset.mem_filter.mpr ⟨hp, hzero⟩)
    have hcoeff : MvPowerSeries.coeff p.1 (liftF s) = 0 := by
      change (if Finsupp.equivFunOnFinite p.1 (Fin.last n) = 0 then
        cf s (fun i => Finsupp.equivFunOnFinite p.1 (Fin.castAdd 1 i)) else 0) = 0
      have hfiber : Finsupp.equivFunOnFinite p.1 (Fin.last n) = sliceJointFiber p.1 := rfl
      rw [hfiber, if_neg hne]
    rw [hcoeff, zero_mul]
  rw [hfilter]
  refine Finset.sum_bij (fun p _ => (sliceJointFast p.1, sliceJointFast p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hpEq : p.1 + p.2 = d :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).mp hp'
    have hfront := congrArg sliceJointFront hpEq
    rw [sliceJointFront_add, sliceJointIndex_front] at hfront
    have hfast : sliceJointFast p.1 + sliceJointFast p.2 = dFast := by
      ext i
      simpa [sliceJointFast, Finsupp.add_apply, dFast] using
        congrArg (fun f => f i) hfront
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hfast
  · intro p hp q hq heq
    have hp' := (Finset.mem_filter.mp hp).1
    have hq' := (Finset.mem_filter.mp hq).1
    have hpZero := (Finset.mem_filter.mp hp).2
    have hqZero := (Finset.mem_filter.mp hq).2
    have hpEq : p.1 + p.2 = d :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).mp hp'
    have hqEq : q.1 + q.2 = d :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := q)).mp hq'
    have hpTwo : sliceJointFiber p.2 = m := by
      have h := congrArg sliceJointFiber hpEq
      rw [sliceJointFiber_add, sliceJointIndex_fiber] at h
      simp [hpZero] at h
      omega
    have hqTwo : sliceJointFiber q.2 = m := by
      have h := congrArg sliceJointFiber hqEq
      rw [sliceJointFiber_add, sliceJointIndex_fiber] at h
      simp [hqZero] at h
      omega
    have hfront₁ : sliceJointFront p.1 = sliceJointFront q.1 := by
      simpa [sliceJointFast] using congrArg Prod.fst heq
    have hfront₂ : sliceJointFront p.2 = sliceJointFront q.2 := by
      simpa [sliceJointFast] using congrArg Prod.snd heq
    have hp₁ : p.1 = q.1 := by
      calc
        p.1 = sliceJointIndex (sliceJointFront p.1) (sliceJointFiber p.1) :=
          (sliceJointIndex_split p.1).symm
        _ = sliceJointIndex (sliceJointFront q.1) (sliceJointFiber q.1) := by
          rw [hfront₁, hpZero, hqZero]
        _ = q.1 := sliceJointIndex_split q.1
    have hp₂ : p.2 = q.2 := by
      calc
        p.2 = sliceJointIndex (sliceJointFront p.2) (sliceJointFiber p.2) :=
          (sliceJointIndex_split p.2).symm
        _ = sliceJointIndex (sliceJointFront q.2) (sliceJointFiber q.2) := by
          rw [hfront₂, hpTwo, hqTwo]
        _ = q.2 := sliceJointIndex_split q.2
    exact Prod.ext hp₁ hp₂
  · intro q hq
    have hqEq : q.1 + q.2 = dFast :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := dFast) (a := q)).mp hq
    have hfront : Finsupp.equivFunOnFinite q.1 + Finsupp.equivFunOnFinite q.2 = κ := by
      funext i
      have h := congrArg (fun x => Finsupp.equivFunOnFinite x i) hqEq
      simpa [Finsupp.add_apply, dFast] using h
    refine ⟨(sliceJointIndex (Finsupp.equivFunOnFinite q.1) 0,
      sliceJointIndex (Finsupp.equivFunOnFinite q.2) m), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr ?_, ?_⟩
      · rw [← sliceJointIndex_add]
        rw [hfront, zero_add]
      · simp [sliceJointIndex_fiber]
    · simp [sliceJointFast, sliceJointIndex_front]
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hpZero := (Finset.mem_filter.mp hp).2
    have hpEq : p.1 + p.2 = d :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).mp hp'
    have hpTwo : sliceJointFiber p.2 = m := by
      have h := congrArg sliceJointFiber hpEq
      rw [sliceJointFiber_add, sliceJointIndex_fiber] at h
      simp [hpZero] at h
      omega
    have hp₁ : p.1 = sliceJointIndex (sliceJointFront p.1) 0 := by
      calc
        p.1 = sliceJointIndex (sliceJointFront p.1) (sliceJointFiber p.1) :=
          (sliceJointIndex_split p.1).symm
        _ = sliceJointIndex (sliceJointFront p.1) 0 := by rw [hpZero]
    have hp₂ : p.2 = sliceJointIndex (sliceJointFront p.2) m := by
      calc
        p.2 = sliceJointIndex (sliceJointFront p.2) (sliceJointFiber p.2) :=
          (sliceJointIndex_split p.2).symm
        _ = sliceJointIndex (sliceJointFront p.2) m := by rw [hpTwo]
    rw [hp₁, hp₂, coeff_sliceJointIndex, slice_zero_liftF, coeff_sliceJointIndex]
    simp [sliceJointFast, cf, sliceJointIndex_front]

private theorem slice_mul_antidiag {n : ℕ} (m : ℕ) (s t : FastSeries (n + 1)) :
    slice m (s * t) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, slice p.1 s * slice p.2 t := by
  classical
  apply ser_ext
  intro κ
  rw [cf_slice]
  simp only [cf, map_sum]
  change MvPowerSeries.coeff
      (Finsupp.equivFunOnFinite.symm (Fin.append κ (fun _ : Fin 1 => m))) (s * t) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ) (slice p.1 s * slice p.2 t)
  conv_lhs => rw [MvPowerSeries.coeff_mul]
  let d := sliceJointIndex κ m
  let dFast := Finsupp.equivFunOnFinite.symm κ
  let target :=
    Finset.HasAntidiagonal.antidiagonal dFast ×ˢ
      Finset.HasAntidiagonal.antidiagonal m
  have hright :
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        MvPowerSeries.coeff dFast (slice p.1 s * slice p.2 t)) =
      ∑ q ∈ target,
        MvPowerSeries.coeff q.1.1 (slice q.2.1 s) *
          MvPowerSeries.coeff q.1.2 (slice q.2.2 t) := by
    calc
      _ = ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal dFast,
            MvPowerSeries.coeff a.1 (slice r.1 s) *
              MvPowerSeries.coeff a.2 (slice r.2 t) := by
        apply Finset.sum_congr rfl
        intro r hr
        change MvPowerSeries.coeff dFast (slice r.1 s * slice r.2 t) = _
        rw [MvPowerSeries.coeff_mul]
      _ = ∑ a ∈ Finset.HasAntidiagonal.antidiagonal dFast,
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            MvPowerSeries.coeff a.1 (slice r.1 s) *
              MvPowerSeries.coeff a.2 (slice r.2 t) := Finset.sum_comm
      _ = ∑ q ∈ target,
          MvPowerSeries.coeff q.1.1 (slice q.2.1 s) *
            MvPowerSeries.coeff q.1.2 (slice q.2.2 t) := by
        dsimp [target]
        rw [← Finset.sum_product']
  rw [hright]
  refine Finset.sum_bij
    (fun p _ => Prod.mk (Prod.mk (sliceJointFast p.1) (sliceJointFast p.2))
      (Prod.mk (sliceJointFiber p.1) (sliceJointFiber p.2))) ?_ ?_ ?_ ?_
  · intro p hp
    have hpEq : p.1 + p.2 = d :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := d) (a := p)).mp hp
    have hfront := congrArg sliceJointFront hpEq
    rw [sliceJointFront_add, sliceJointIndex_front] at hfront
    have hfast : sliceJointFast p.1 + sliceJointFast p.2 = dFast := by
      ext i
      simpa [sliceJointFast, Finsupp.add_apply, dFast] using
        congrArg (fun f => f i) hfront
    have hfiber : sliceJointFiber p.1 + sliceJointFiber p.2 = m := by
      have h := congrArg sliceJointFiber hpEq
      rw [sliceJointFiber_add, sliceJointIndex_fiber] at h
      exact h
    apply Finset.mem_product.mpr
    exact ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hfast,
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hfiber⟩
  · intro p hp q hq heq
    have hfast := congrArg Prod.fst heq
    have hfiber := congrArg Prod.snd heq
    have hfront₁ : sliceJointFront p.1 = sliceJointFront q.1 := by
      simpa [sliceJointFast] using
        congrArg Finsupp.equivFunOnFinite (congrArg Prod.fst hfast)
    have hfib₁ : sliceJointFiber p.1 = sliceJointFiber q.1 :=
      congrArg Prod.fst hfiber
    have hfront₂ : sliceJointFront p.2 = sliceJointFront q.2 := by
      simpa [sliceJointFast] using
        congrArg Finsupp.equivFunOnFinite (congrArg Prod.snd hfast)
    have hfib₂ : sliceJointFiber p.2 = sliceJointFiber q.2 :=
      congrArg Prod.snd hfiber
    have hp₁ : p.1 = q.1 := by
      calc
        p.1 = sliceJointIndex (sliceJointFront p.1) (sliceJointFiber p.1) :=
          (sliceJointIndex_split p.1).symm
        _ = sliceJointIndex (sliceJointFront q.1) (sliceJointFiber q.1) := by
          rw [hfront₁, hfib₁]
        _ = q.1 := sliceJointIndex_split q.1
    have hp₂ : p.2 = q.2 := by
      calc
        p.2 = sliceJointIndex (sliceJointFront p.2) (sliceJointFiber p.2) :=
          (sliceJointIndex_split p.2).symm
        _ = sliceJointIndex (sliceJointFront q.2) (sliceJointFiber q.2) := by
          rw [hfront₂, hfib₂]
        _ = q.2 := sliceJointIndex_split q.2
    exact Prod.ext hp₁ hp₂
  · rintro ⟨⟨a, b⟩, ⟨i, j⟩⟩ hq
    have hfastEq : a + b = dFast :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := dFast) (a := (a, b))).mp
        (Finset.mem_product.mp hq).1
    have hfiberEq : i + j = m :=
      (Finset.HasAntidiagonal.mem_antidiagonal (n := m) (a := (i, j))).mp
        (Finset.mem_product.mp hq).2
    have hfront : Finsupp.equivFunOnFinite a + Finsupp.equivFunOnFinite b = κ := by
      funext r
      have h := congrArg (fun x => Finsupp.equivFunOnFinite x r) hfastEq
      simpa [Finsupp.add_apply, dFast] using h
    let p := (sliceJointIndex (Finsupp.equivFunOnFinite a) i,
      sliceJointIndex (Finsupp.equivFunOnFinite b) j)
    have hpEq : p.1 + p.2 = d := by
      dsimp [p, d]
      calc
        _ = sliceJointIndex
            (Finsupp.equivFunOnFinite a + Finsupp.equivFunOnFinite b) (i + j) :=
              (sliceJointIndex_add _ _ _ _).symm
        _ = sliceJointIndex κ m := by rw [hfront, hfiberEq]
    refine ⟨p, Finset.HasAntidiagonal.mem_antidiagonal.mpr hpEq, ?_⟩
    simp [p, sliceJointFast, sliceJointFront, sliceJointIndex_front,
      sliceJointIndex_fiber]
  · intro p hp
    have hp₁ : p.1 = sliceJointIndex (sliceJointFront p.1) (sliceJointFiber p.1) :=
      (sliceJointIndex_split p.1).symm
    have hp₂ : p.2 = sliceJointIndex (sliceJointFront p.2) (sliceJointFiber p.2) :=
      (sliceJointIndex_split p.2).symm
    rw [hp₁, hp₂, coeff_sliceJointIndex, coeff_sliceJointIndex]
    simp [sliceJointFast, cf, sliceJointIndex_front, sliceJointIndex_fiber]

private theorem slice_liftF_pos {n : ℕ} {m : ℕ} (hm : m ≠ 0) (s : FastSeries n) :
    slice m (liftF s) = 0 := by
  apply ser_ext
  intro κ
  rw [cf_slice, cf_liftF, append_last]
  simp [hm, cf]

private theorem append_zero_iff {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) :
    Fin.append κ (fun _ : Fin 1 => m) = 0 ↔ κ = 0 ∧ m = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext i
      have hi := congrFun h (Fin.castAdd 1 i)
      simpa [Fin.append_left] using hi
    · have hm := congrFun h (Fin.last n)
      simpa [append_last] using hm
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [append_last]
    · change Fin.append (0 : Fin n → ℕ) (fun _ : Fin 1 => 0) (Fin.castAdd 1 j) = 0
      rw [Fin.append_left]
      rfl

private theorem sliceJointIndex_zero_iff {n : ℕ} (κ : Fin n → ℕ) (m : ℕ) :
    sliceJointIndex κ m = 0 ↔ κ = 0 ∧ m = 0 := by
  constructor
  · intro h
    have hfun := congrArg Finsupp.equivFunOnFinite h
    have hzero : Finsupp.equivFunOnFinite (0 : Fin (n + 1) →₀ ℕ) =
        (0 : Fin (n + 1) → ℕ) := by
      funext i
      simp
    have happ : Fin.append κ (fun _ : Fin 1 => m) = 0 := hfun.trans hzero
    exact append_zero_iff κ m |>.mp happ
  · rintro ⟨rfl, rfl⟩
    apply Finsupp.equivFunOnFinite.injective
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [sliceJointIndex, append_last]
    · change Fin.append (0 : Fin n → ℕ) (fun _ : Fin 1 => 0) (Fin.castAdd 1 j) = 0
      rw [Fin.append_left]
      rfl

private theorem cf_one_formula {n : ℕ} (κ : Fin n → ℕ) :
    cf (1 : FastSeries n) κ = if κ = 0 then 1 else 0 := by
  by_cases hκ : κ = 0
  · subst κ
    have hzero : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
      apply Finsupp.equivFunOnFinite.injective
      funext i
      simp
    simp [cf, MvPowerSeries.coeff_one, hzero]
  · have hidx : Finsupp.equivFunOnFinite.symm κ ≠ 0 := by
      intro h
      have hfun := congrArg Finsupp.equivFunOnFinite h
      have hzero : Finsupp.equivFunOnFinite (0 : Fin n →₀ ℕ) = 0 := by
        funext i
        simp
      exact hκ (hfun.trans hzero)
    simp [cf, MvPowerSeries.coeff_one, hidx, hκ]

private theorem cf_zero_formula {n : ℕ} (κ : Fin n → ℕ) :
    cf (0 : FastSeries n) κ = 0 := by
  simp [cf]

private theorem slice_one {n : ℕ} (m : ℕ) :
    slice m (1 : FastSeries (n + 1)) = if m = 0 then 1 else 0 := by
  apply ser_ext
  intro κ
  rw [cf_slice]
  by_cases hm : m = 0 <;>
    simp [cf_one_formula, cf_zero_formula, append_zero_iff, hm]

private theorem fiberPoly_coeff_W {n : ℕ} (T : FastSeries (n + 1)) (k j : ℕ)
    (hj : j ≤ k) :
    (fiberPoly T k).coeff j = slice j (T - liftF (slice 0 T)) := by
  by_cases hj0 : j = 0
  · subst j
    rw [slice_sub, slice_zero_liftF, sub_self]
    classical
    unfold fiberPoly
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Polynomial.coeff_monomial]
    have hlpos : 0 < l := (Finset.mem_Icc.mp hl).1
    simp [ne_of_gt hlpos]
  · have hjpos : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
    classical
    have hcoeff : (fiberPoly T k).coeff j = slice j T := by
      unfold fiberPoly
      rw [Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_monomial]
      · intro l hl hlj
        rw [Polynomial.coeff_monomial]
        split_ifs with h
        · exact (hlj h).elim
        · rfl
      · intro hjnot
        exact (hjnot (Finset.mem_Icc.mpr ⟨hjpos, hj⟩)).elim
    rw [slice_sub, slice_liftF_pos hj0, sub_zero, hcoeff]

private theorem slice_pow_fiberPoly {n : ℕ} (T : FastSeries (n + 1)) (k i : ℕ) :
    ∀ j ≤ k, slice j ((T - liftF (slice 0 T)) ^ i) = (fiberPoly T k ^ i).coeff j := by
  let W := T - liftF (slice 0 T)
  let P := fiberPoly T k
  induction i with
  | zero =>
      intro j hj
      simp [W, P, slice_one, Polynomial.coeff_one]
  | succ i ih =>
      intro j hj
      rw [pow_succ, slice_mul_antidiag, pow_succ, Polynomial.coeff_mul]
      apply Finset.sum_congr rfl
      intro p hp
      have hp₁ : p.1 ≤ j := Finset.HasAntidiagonal.antidiagonal.fst_le hp
      have hp₂ : p.2 ≤ j := Finset.HasAntidiagonal.antidiagonal.snd_le hp
      rw [ih p.1 (le_trans hp₁ hj), fiberPoly_coeff_W T k p.2 (le_trans hp₂ hj)]

private theorem slice_liftF_formula {n : ℕ} (m : ℕ) (s : FastSeries n) :
    slice m (liftF s) = if m = 0 then s else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [slice_zero_liftF]
  · simp [hm, slice_liftF_pos hm]

private theorem liftF_mul_local {n : ℕ} (s t : FastSeries n) :
    liftF (s * t) = liftF s * liftF t := by
  apply MvPowerSeries.ext
  intro d
  let κ := sliceJointFront d
  let m := sliceJointFiber d
  have hd : sliceJointIndex κ m = d := sliceJointIndex_split d
  rw [← hd, coeff_sliceJointIndex, coeff_sliceJointIndex]
  by_cases hm : m = 0
  · rw [hm, slice_zero_liftF, slice_liftF_mul_local, slice_zero_liftF]
  · rw [slice_liftF_pos hm, slice_liftF_mul_local, slice_liftF_pos hm]
    simp

private theorem liftF_zero_local {n : ℕ} : liftF (0 : FastSeries n) = 0 := by
  ext d
  change (if Finsupp.equivFunOnFinite d (Fin.last n) = 0 then
    cf (0 : FastSeries n) (fun i => Finsupp.equivFunOnFinite d (Fin.castAdd 1 i)) else 0) = 0
  simp [cf]

private theorem liftF_one_local {n : ℕ} : liftF (1 : FastSeries n) = 1 := by
  ext d
  let κ := sliceJointFront d
  let m := sliceJointFiber d
  have hd : sliceJointIndex κ m = d := sliceJointIndex_split d
  change (if m = 0 then cf (1 : FastSeries n) κ else 0) =
    MvPowerSeries.coeff d (1 : FastSeries (n + 1))
  rw [← hd, MvPowerSeries.coeff_one]
  by_cases hm : m = 0
  · simp [hm, cf_one_formula, sliceJointIndex_zero_iff]
  · simp [hm, sliceJointIndex_zero_iff]

private theorem liftF_pow_local {n : ℕ} (s : FastSeries n) (j : ℕ) :
    liftF (s ^ j) = liftF s ^ j := by
  induction j with
  | zero => simp [liftF_one_local]
  | succ j ih =>
      calc
        liftF (s ^ (j + 1)) = liftF (s ^ j * s) := by rw [pow_succ]
        _ = liftF (s ^ j) * liftF s := liftF_mul_local _ _
        _ = liftF s ^ j * liftF s := by rw [ih]
        _ = liftF s ^ (j + 1) := by rw [pow_succ]

private theorem liftF_natCast {n : ℕ} (j : ℕ) :
    liftF (j : FastSeries n) = (j : FastSeries (n + 1)) := by
  induction j with
  | zero => simpa using liftF_zero_local
  | succ j ih =>
      rw [Nat.cast_succ, Nat.cast_succ, liftF_add, ih, liftF_one_local]

private theorem slice_sum {n : ℕ} (m : ℕ) {ι : Type*} (s : Finset ι)
    (g : ι → FastSeries (n + 1)) :
    slice m (∑ i ∈ s, g i) = ∑ i ∈ s, slice m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      apply ser_ext
      intro κ
      rw [cf_slice]
      simp [cf]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, slice_add, ih, Finset.sum_insert ha]

set_option maxHeartbeats 3000000 in
private theorem slice_binomial {n : ℕ} (φ : FastSeries n) (W : FastSeries (n + 1))
    (m j : ℕ) :
    slice m ((liftF φ + W) ^ j) =
      ∑ i ∈ Finset.range (j + 1),
        (Nat.choose j i : FastSeries n) *
          (φ ^ (j - i) * slice m (W ^ i)) := by
  have hA :
      slice m ((liftF φ + W) ^ j) =
        ∑ i ∈ Finset.range (j + 1),
          (Nat.choose j i : FastSeries n) *
            (φ ^ i * slice m (W ^ (j - i))) := by
    rw [add_pow, slice_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hcast : (Nat.choose j i : FastSeries (n + 1)) =
        liftF (Nat.choose j i : FastSeries n) := (liftF_natCast _).symm
    rw [hcast]
    calc
      slice m (liftF φ ^ i * W ^ (j - i) * liftF (Nat.choose j i : FastSeries n)) =
          slice m (liftF (Nat.choose j i : FastSeries n) *
            (liftF φ ^ i * W ^ (j - i))) :=
              congrArg (slice m) (mul_comm (liftF φ ^ i * W ^ (j - i))
                (liftF (Nat.choose j i : FastSeries n)))
      _ = (Nat.choose j i : FastSeries n) *
            slice m (liftF φ ^ i * W ^ (j - i)) := slice_liftF_mul_local _ _ _
      _ = (Nat.choose j i : FastSeries n) *
            (φ ^ i * slice m (W ^ (j - i))) := by
        rw [← liftF_pow_local, slice_liftF_mul_local]
  rw [hA]
  refine Finset.sum_bij (fun i _ => j - i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i hi l hl hEq
    simp only [Finset.mem_range] at hi hl
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine ⟨j - i, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    have hsum : j = i + (j - i) := by omega
    have hsub : j - (j - i) = i := by omega
    rw [Nat.choose_symm_of_eq_add hsum, hsub]

private theorem slice_pow_zero_high {n : ℕ} (W : FastSeries (n + 1))
    (hW0 : slice 0 W = 0) : ∀ {i k : ℕ}, k < i → slice k (W ^ i) = 0 := by
  intro i
  induction i with
  | zero => intro k hk; omega
  | succ i ih =>
      intro k hk
      rw [pow_succ, slice_mul_antidiag]
      apply Finset.sum_eq_zero
      intro p hp
      have hpEq : p.1 + p.2 = k :=
        (Finset.HasAntidiagonal.mem_antidiagonal (n := k) (a := p)).mp hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, hW0, mul_zero]
      · have hp1lt : p.1 < i := by
          have hi : k ≤ i := by omega
          have hp1le : p.1 ≤ k := Finset.HasAntidiagonal.antidiagonal.fst_le hp
          omega
        rw [ih hp1lt, zero_mul]

private def taylorFinite {n : ℕ} (f : StateSeries n) (φ : FastSeries n)
    (i L : ℕ) : FastSeries n :=
  ∑ l ∈ Finset.range (L + 1),
    (Nat.choose (l + i) i : FastSeries n) * PowerSeries.coeff (l + i) f * φ ^ l

private theorem coeff_taylorFinite {n : ℕ} (f : StateSeries n) (φ : FastSeries n)
    (hφ : MvPowerSeries.constantCoeff φ = 0) (i L : ℕ) {d : Fin n →₀ ℕ}
    (hD : additiveFastDegree (⇑d) ≤ L) :
    MvPowerSeries.coeff d (taylorFinite f φ i L) =
      MvPowerSeries.coeff d (vcomp (taylorShift i f) φ) := by
  unfold taylorFinite
  simp only [map_sum]
  rw [coeff_vcomp_trunc hφ hD]
  apply Finset.sum_congr rfl
  intro l hl
  simp [taylorShift, PowerSeries.coeff_mk, mul_assoc]

private theorem coeff_taylorFinite_mul {n : ℕ} (f : StateSeries n) (φ : FastSeries n)
    (hφ : MvPowerSeries.constantCoeff φ = 0) (i L : ℕ) (q : FastSeries n)
    {d : Fin n →₀ ℕ} (hD : additiveFastDegree (⇑d) ≤ L) :
    MvPowerSeries.coeff d (taylorFinite f φ i L * q) =
      MvPowerSeries.coeff d (vcomp (taylorShift i f) φ * q) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hple : p.1.degree ≤ d.degree :=
    Finsupp.degree_mono (Finset.HasAntidiagonal.antidiagonal.fst_le hp)
  have hDdeg : d.degree ≤ L := by
    simpa [additiveFastDegree, Finsupp.degree_eq_sum] using hD
  have hpl : additiveFastDegree (⇑p.1) ≤ L := by
    calc
      additiveFastDegree (⇑p.1) = p.1.degree := by
        simp [additiveFastDegree, Finsupp.degree_eq_sum]
      _ ≤ d.degree := hple
      _ ≤ L := hDdeg
  rw [coeff_taylorFinite f φ hφ i L hpl]

private theorem sum_range_shift {α : Type*} [AddCommMonoid α] (D e : ℕ) (he : e ≤ D)
    (F : ℕ → α) :
    (∑ j ∈ Finset.range (D + 1), if e ≤ j then F j else 0) =
      ∑ l ∈ Finset.range (D - e + 1), F (l + e) := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => j - e) ?_ ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjD, hej⟩
    simp only [Finset.mem_range]
    have hjD' : j ≤ D := by simp only [Finset.mem_range] at hjD; omega
    omega
  · intro j hj l hl hEq
    rcases Finset.mem_filter.mp hj with ⟨hjD, hej⟩
    rcases Finset.mem_filter.mp hl with ⟨hlD, hle⟩
    simp only [Finset.mem_range] at hjD hlD
    omega
  · intro l hl
    simp only [Finset.mem_range] at hl
    refine ⟨l + e, Finset.mem_filter.mpr ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    exact (congrArg F (Nat.sub_add_cancel (Finset.mem_filter.mp hj).2)).symm

private theorem sum_triangle_reindex {α : Type*} [AddCommMonoid α] (D k : ℕ)
    (hk : k ≤ D) (F : ℕ → ℕ → α) :
    (∑ j ∈ Finset.range (D + 1),
      ∑ i ∈ Finset.range (j + 1), if i ≤ k then F j i else 0) =
    ∑ i ∈ Finset.range (k + 1),
      ∑ l ∈ Finset.range (D - i + 1), F (l + i) i := by
  classical
  have hinner (j : ℕ) (hj : j ∈ Finset.range (D + 1)) :
      (∑ i ∈ Finset.range (j + 1), if i ≤ k then F j i else 0) =
        ∑ i ∈ Finset.range (D + 1),
          if i ≤ j then if i ≤ k then F j i else 0 else 0 := by
    have hjD : j ≤ D := by simp only [Finset.mem_range] at hj; omega
    have hset : Finset.range (j + 1) =
        (Finset.range (D + 1)).filter (fun i => i ≤ j) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hset, Finset.sum_filter]
  calc
    _ = ∑ j ∈ Finset.range (D + 1),
          ∑ i ∈ Finset.range (D + 1),
            if i ≤ j then if i ≤ k then F j i else 0 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hinner j hj
    _ = ∑ i ∈ Finset.range (D + 1),
          ∑ j ∈ Finset.range (D + 1),
            if i ≤ j then if i ≤ k then F j i else 0 else 0 := Finset.sum_comm
    _ = ∑ i ∈ Finset.range (k + 1),
          ∑ j ∈ Finset.range (D + 1), if i ≤ j then F j i else 0 := by
      have htrim :
          (∑ i ∈ Finset.range (D + 1),
            ∑ j ∈ Finset.range (D + 1),
              if i ≤ j then if i ≤ k then F j i else 0 else 0) =
          ∑ i ∈ Finset.range (k + 1),
            ∑ j ∈ Finset.range (D + 1),
              if i ≤ j then if i ≤ k then F j i else 0 else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hnot
        have hik : ¬ i ≤ k := by
          simp only [Finset.mem_range] at hnot
          omega
        simp [hik]
      rw [htrim]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := by simp only [Finset.mem_range] at hi; omega
      apply Finset.sum_congr rfl
      intro j hj
      simp [hik]
    _ = ∑ i ∈ Finset.range (k + 1),
          ∑ l ∈ Finset.range (D - i + 1), F (l + i) i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiD : i ≤ D := by
        have hiK : i ≤ k := by simp only [Finset.mem_range] at hi; omega
        exact hiK.trans hk
      exact sum_range_shift D i hiD (fun j => F j i)

private theorem constantCoeff_slice_zero {n : ℕ} {T : FastSeries (n + 1)}
    (hT : MvPowerSeries.constantCoeff T = 0) :
    MvPowerSeries.constantCoeff (slice 0 T) = 0 := by
  have hT0 : MvPowerSeries.coeff 0 T = 0 := by
    have h := hT
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at h
    exact h
  have hjoin : sliceJointIndex (0 : Fin n → ℕ) 0 = 0 :=
    (sliceJointIndex_zero_iff _ _).2 ⟨rfl, rfl⟩
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.coeff 0 (slice 0 T) = 0
  calc
    MvPowerSeries.coeff 0 (slice 0 T) = cf (slice 0 T) 0 := rfl
    _ = MvPowerSeries.coeff (sliceJointIndex (0 : Fin n → ℕ) 0) T :=
      (coeff_sliceJointIndex T 0 0).symm
    _ = MvPowerSeries.coeff 0 T := by rw [hjoin]
    _ = 0 := hT0

private theorem coeff_vcomp_slice_expansion {n : ℕ} {T : FastSeries (n + 1)}
    (hT : MvPowerSeries.constantCoeff T = 0) (f : StateSeries n) (k : ℕ)
    (κ : Fin n → ℕ) :
    MvPowerSeries.coeff (sliceJointIndex κ k) (vcomp (liftS f) T) =
      ∑ j ∈ Finset.range (additiveFastDegree κ + k + 1),
        ∑ i ∈ Finset.range (j + 1),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
            (PowerSeries.coeff j f *
              ((Nat.choose j i : FastSeries n) *
                ((slice 0 T) ^ (j - i) *
                  slice k ((T - liftF (slice 0 T)) ^ i)))) := by
  classical
  let φ := slice 0 T
  let W := T - liftF φ
  let D := additiveFastDegree κ + k
  have hφ0 : MvPowerSeries.constantCoeff φ = 0 := by
    simpa [φ] using constantCoeff_slice_zero hT
  have hD : additiveFastDegree (⇑(sliceJointIndex κ k)) ≤ D := by
    rw [additiveFastDegree_sliceJointIndex]
  have hdecomp : T = liftF φ + W := by
    dsimp [W]
    dsimp [φ]
    ring
  rw [coeff_vcomp_trunc (f := liftS f) hT hD]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_liftS, coeff_sliceJointIndex, slice_liftF_mul_local]
  have hpow : T ^ j = (liftF φ + W) ^ j := by rw [hdecomp]
  rw [hpow, slice_binomial]
  rw [Finset.mul_sum]
  simp only [cf, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [φ, W]
/- Proof sketch. Write `T = liftF φ + W` with `φ = slice 0 T` and `W` the part of positive fiber
degree. At a joint index `(κ, k)` the substitution is the finite sum
`∑_j liftF (f_j) * T ^ j` (`coeff_vcomp_of_le`, degree bound `|κ| + k`). Expand
`(liftF φ + W) ^ j = ∑_i choose j i (liftF φ)^(j-i) W^i` (`add_pow`) and exchange the finite
sums: the coefficient of `W^i` is `liftF (vcomp (taylorShift i f) φ)` (`liftF` is a ring
homomorphism on the relevant finite sums, `liftF_mul`; `taylorShift` has the binomial
coefficients). Only `i ≤ k` contribute to fiber degree `k`, and the fiber-degree-`k` slice of
`liftF a * W^i` is `a * coeff k (fiberPoly T k ^ i)` (`slice_liftF_mul`; slices of products of
series of positive fiber degree are the polynomial coefficients, truncated at degree `k`). -/
/-- The fiber-degree `k` slice of `f(T)` is `∑_{i ≤ k} f^{(i)}(φ)/i! [W^i]_k` with
`φ = T_0` and `W = Σ_{1 ≤ l ≤ k} T_l u^l`. -/
theorem slice_vcomp_liftS {n : ℕ} {T : FastSeries (n + 1)}
    (hT : MvPowerSeries.constantCoeff T = 0) (f : StateSeries n) (k : ℕ) :
    slice k (vcomp (liftS f) T) =
      ∑ i ∈ Finset.range (k + 1),
        vcomp (taylorShift i f) (slice 0 T) * ((fiberPoly T k) ^ i).coeff k := by
  classical
  apply ser_ext
  intro κ
  rw [cf_slice]
  simp only [cf, map_sum]
  change MvPowerSeries.coeff (sliceJointIndex κ k) (vcomp (liftS f) T) =
    ∑ e ∈ Finset.range (k + 1),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
        (vcomp (taylorShift e f) (slice 0 T) * (fiberPoly T k ^ e).coeff k)
  let φ := slice 0 T
  let W := T - liftF φ
  let D := additiveFastDegree κ + k
  let q (e : ℕ) := slice k (W ^ e)
  let F : ℕ → ℕ → ℂ := fun j e =>
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
      (PowerSeries.coeff j f *
        ((Nat.choose j e : FastSeries n) * (φ ^ (j - e) * q e)))
  have hφ0 : MvPowerSeries.constantCoeff φ = 0 := by
    simpa [φ] using constantCoeff_slice_zero hT
  have hW0 : slice 0 W = 0 := by
    rw [slice_sub, slice_zero_liftF]
    simp [φ]
  have hD : k ≤ D := by dsimp [D]; omega
  have hExpand := coeff_vcomp_slice_expansion hT f k κ
  have hExpand' :
      MvPowerSeries.coeff (sliceJointIndex κ k) (vcomp (liftS f) T) =
        ∑ j ∈ Finset.range (D + 1),
          ∑ e ∈ Finset.range (j + 1), if e ≤ k then F j e else 0 := by
    rw [hExpand]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro e he
    by_cases hek : e ≤ k
    · simp [F, φ, W, q, hek]
    · have hqzero : q e = 0 := by
        apply slice_pow_zero_high W hW0
        omega
      simp [F, φ, W, q, hek, hqzero]
  rw [hExpand', sum_triangle_reindex D k hD F]
  apply Finset.sum_congr rfl
  intro e he
  have hek : e ≤ k := by simp only [Finset.mem_range] at he; omega
  have hL : additiveFastDegree (⇑(Finsupp.equivFunOnFinite.symm κ)) ≤ D - e := by
    have hκ : additiveFastDegree (⇑(Finsupp.equivFunOnFinite.symm κ)) =
        additiveFastDegree κ := rfl
    rw [hκ]
    dsimp [D]
    omega
  have hsum :
      (∑ l ∈ Finset.range (D - e + 1), F (l + e) e) =
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
          (vcomp (taylorShift e f) φ * q e) := by
    calc
      _ = ∑ l ∈ Finset.range (D - e + 1),
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
            (((Nat.choose (l + e) e : FastSeries n) *
                PowerSeries.coeff (l + e) f * φ ^ l) * q e) := by
        apply Finset.sum_congr rfl
        intro l hl
        simp only [F]
        have hsub : (l + e) - e = l := Nat.add_sub_cancel_right l e
        have hseries :
            PowerSeries.coeff (l + e) f *
                ((Nat.choose (l + e) e : FastSeries n) *
                  (φ ^ ((l + e) - e) * q e)) =
              (((Nat.choose (l + e) e : FastSeries n) *
                    PowerSeries.coeff (l + e) f) * φ ^ l) * q e := by
          rw [hsub]
          ac_rfl
        exact congrArg (MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)) hseries
      _ = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
          ((taylorFinite f φ e (D - e)) * q e) := by
        calc
          _ = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
              (∑ l ∈ Finset.range (D - e + 1),
                (((Nat.choose (l + e) e : FastSeries n) *
                  PowerSeries.coeff (l + e) f * φ ^ l) * q e)) := by
                rw [← map_sum]
          _ = MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm κ)
              ((∑ l ∈ Finset.range (D - e + 1),
                (Nat.choose (l + e) e : FastSeries n) *
                  PowerSeries.coeff (l + e) f * φ ^ l) * q e) := by
                congr 1
                rw [← Finset.sum_mul]
          _ = _ := rfl
      _ = _ := coeff_taylorFinite_mul f φ hφ0 e (D - e) (q e) hL
  have hq : q e = (fiberPoly T k ^ e).coeff k := by
    simpa [q, W, φ] using slice_pow_fiberPoly T k e k le_rfl
  rw [← hq]
  exact hsum

end Hilbert16.MixedLayers
