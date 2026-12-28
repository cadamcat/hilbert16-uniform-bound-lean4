import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Avoiding finitely many real lattices on a fixed interval

A fast increasing sweep whose speed varies slowly over each lattice period
spends only a proportion `O(δ / period)` of a fixed interval within `2δ` of
its lattice. The two incomplete end periods contribute `O(δ / speed)`.
A union bound over finitely many sweeps leaves a common column.
Source: 02-flags.tex:842–899.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CommonSafeColumns

open Set MeasureTheory

/-- Mean value theorem in product form. -/
theorem exists_sub_eq_deriv_mul {x : ℝ → ℝ} (hx : Differentiable ℝ x) {s t : ℝ}
    (hst : s < t) : ∃ ξ ∈ Ioo s t, x t - x s = deriv x ξ * (t - s) := by
  obtain ⟨ξ, hξ, h⟩ := exists_deriv_eq_slope x hst hx.continuous.continuousOn
    hx.differentiableOn
  refine ⟨ξ, hξ, ?_⟩
  rw [h]
  field_simp [sub_ne_zero.mpr hst.ne']

/-- The cell of a lattice point: values within half a period below or above. -/
def latticeCell (x : ℝ → ℝ) (I : Set ℝ) (c h : ℝ) (k : ℤ) : Set ℝ :=
  {u | u ∈ I ∧ c + h * k - h / 2 ≤ x u ∧ x u < c + h * k + h / 2}

/-- Points of an interval whose value is close to one lattice point. -/
def nearLattice (x : ℝ → ℝ) (I : Set ℝ) (c h ρ : ℝ) (k : ℤ) : Set ℝ :=
  {u | u ∈ I ∧ |x u - (c + h * k)| < ρ}

theorem latticeCell_disjoint {x : ℝ → ℝ} {I : Set ℝ} {c h : ℝ} (hh : 0 < h)
    {j k : ℤ} (hjk : j ≠ k) : Disjoint (latticeCell x I c h j) (latticeCell x I c h k) := by
  rw [Set.disjoint_left]
  rintro u ⟨_, hj1, hj2⟩ ⟨_, hk1, hk2⟩
  have h1 : h * ((j : ℝ) - k) < h := by nlinarith
  have h2 : h * ((k : ℝ) - j) < h := by nlinarith
  have h1' : ((j : ℝ) - k) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have h2' : ((k : ℝ) - j) < 1 := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hj : j - k < 1 := by exact_mod_cast h1'
  have hk : k - j < 1 := by exact_mod_cast h2'
  exact hjk (by omega)

theorem measurableSet_latticeCell {x : ℝ → ℝ} (hx : Continuous x) {a b c h : ℝ} (k : ℤ) :
    MeasurableSet (latticeCell x (Icc a b) c h k) := by
  have hxm : Measurable x := hx.measurable
  exact measurableSet_Icc.inter
    ((measurableSet_le measurable_const hxm).inter (measurableSet_lt hxm measurable_const))

/-- The volume of the near set of a single sweep in a fixed interval. -/
theorem volume_near_lattice_le {x : ℝ → ℝ} {c h a ℓ ρ M : ℝ} (hh : 0 < h)
    (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ) (hρh : ρ ≤ h / 2) (hM : 0 < M)
    (hx : Differentiable ℝ x) (hspeed : ∀ u ∈ Icc a (a + ℓ), M ≤ deriv x u)
    (hslow : ∀ s ∈ Icc a (a + ℓ), ∀ t ∈ Icc a (a + ℓ), |x s - x t| ≤ h →
      deriv x s ≤ 2 * deriv x t) :
    volume {u | u ∈ Icc a (a + ℓ) ∧ ∃ k : ℤ, |x u - (c + h * k)| < ρ} ≤
      ENNReal.ofReal (4 * ρ / h * ℓ + 4 * ρ / M) := by
  set I := Icc a (a + ℓ) with hI
  have hcont : ContinuousOn x I := hx.continuous.continuousOn
  have hmono : StrictMonoOn x I := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
    intro u hu
    exact lt_of_lt_of_le hM (hspeed u (interior_subset hu))
  -- cell index
  let κ : ℝ → ℤ := fun u => ⌊(x u - c) / h + 1 / 2⌋
  have hκ : ∀ u (k : ℤ), |x u - (c + h * k)| < ρ → κ u = k := by
    intro u k hk
    rw [abs_lt] at hk
    have hρh' : ρ / h ≤ 1 / 2 := by rw [div_le_iff₀ hh]; linarith
    have e1 : (k : ℝ) ≤ (x u - c) / h + 1 / 2 := by
      have : (k : ℝ) - 1 / 2 ≤ (x u - c) / h := by
        rw [le_div_iff₀ hh]
        have : ρ ≤ h / 2 := hρh
        nlinarith
      linarith
    have e2 : (x u - c) / h + 1 / 2 < (k : ℝ) + 1 := by
      have : (x u - c) / h < (k : ℝ) + 1 / 2 := by
        rw [div_lt_iff₀ hh]
        nlinarith
      linarith
    exact Int.floor_eq_iff.mpr ⟨e1, e2⟩
  have hκmono : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → κ s ≤ κ t := by
    intro s hs t ht hst
    apply Int.floor_mono
    have := hmono.monotoneOn hs ht hst
    have : (x s - c) / h ≤ (x t - c) / h := div_le_div_of_nonneg_right (by linarith) hh.le
    linarith
  have haI : a ∈ I := ⟨le_rfl, by linarith⟩
  have hbI : a + ℓ ∈ I := ⟨by linarith, le_rfl⟩
  have hab' : a ≤ a + ℓ := by linarith
  set lo := κ a
  set hi := κ (a + ℓ)
  -- covering by finitely many near sets
  have hcover : {u | u ∈ I ∧ ∃ k : ℤ, |x u - (c + h * k)| < ρ} ⊆
      ⋃ k ∈ Finset.Icc lo hi, nearLattice x I c h ρ k := by
    rintro u ⟨hu, k, hk⟩
    have hk' := hκ u k hk
    simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨k, ⟨?_, ?_⟩, hu, hk⟩
    · rw [← hk']; exact hκmono a haI u hu hu.1
    · rw [← hk']; exact hκmono u hu (a + ℓ) hbI hu.2
  -- the general pairwise bound
  have hpair : ∀ k u₁ u₂, u₁ ∈ nearLattice x I c h ρ k → u₂ ∈ nearLattice x I c h ρ k →
      u₁ < u₂ → ∃ ξ ∈ I, x u₁ < x ξ ∧ x ξ < x u₂ ∧ u₂ - u₁ < 2 * ρ / deriv x ξ := by
    intro k u₁ u₂ h₁ h₂ hlt
    obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hx hlt
    have hξI : ξ ∈ I := ⟨by linarith [h₁.1.1, hξ.1], by linarith [h₂.1.2, hξ.2]⟩
    have hdpos : 0 < deriv x ξ := lt_of_lt_of_le hM (hspeed ξ hξI)
    refine ⟨ξ, hξI, hmono h₁.1 hξI hξ.1, hmono hξI h₂.1 hξ.2, ?_⟩
    rw [lt_div_iff₀ hdpos]
    have a1 := (abs_lt.mp h₁.2)
    have a2 := (abs_lt.mp h₂.2)
    nlinarith
  -- crude bound for every near set
  have hcrude : ∀ k, volume (nearLattice x I c h ρ k) ≤ ENNReal.ofReal (2 * ρ / M) := by
    intro k
    refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
    intro u₁ h₁ u₂ h₂
    rw [edist_dist, Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have key : ∀ s t, s ∈ nearLattice x I c h ρ k → t ∈ nearLattice x I c h ρ k → s < t →
        t - s ≤ 2 * ρ / M := by
      intro s t hs ht hst
      obtain ⟨ξ, hξI, -, -, hlt⟩ := hpair k s t hs ht hst
      refine hlt.le.trans ?_
      exact div_le_div_of_nonneg_left (by linarith) hM (hspeed ξ hξI)
    rcases lt_trichotomy u₁ u₂ with h | h | h
    · rw [abs_sub_comm, abs_of_pos (by linarith)]; exact key _ _ h₁ h₂ h
    · subst h; simp; positivity
    · rw [abs_of_pos (by linarith)]; exact key _ _ h₂ h₁ h
  -- refined bound for complete cells
  have hfine : ∀ k, lo < k → k < hi → volume (nearLattice x I c h ρ k) ≤
      ENNReal.ofReal (4 * ρ / h) * volume (latticeCell x I c h k) := by
    intro k hlo hhi
    have hxa : x a < c + h * k - h / 2 := by
      have := Int.floor_lt.mp hlo
      have : (x a - c) / h < (k : ℝ) - 1 / 2 := by linarith
      rw [div_lt_iff₀ hh] at this
      nlinarith
    have hxb : c + h * k + h / 2 ≤ x (a + ℓ) := by
      have h1 : k + 1 ≤ hi := hhi
      have := Int.le_floor.mp h1
      push_cast at this
      have : (k : ℝ) + 1 / 2 ≤ (x (a + ℓ) - c) / h := by linarith
      rw [le_div_iff₀ hh] at this
      nlinarith
    have hab : a ≤ a + ℓ := by linarith
    obtain ⟨t₁, ht₁, hxt₁⟩ := intermediate_value_Icc hab hcont
      (show c + h * k - h / 2 ∈ Icc (x a) (x (a + ℓ)) from ⟨hxa.le, by linarith⟩)
    obtain ⟨t₂, ht₂, hxt₂⟩ := intermediate_value_Icc hab hcont
      (show c + h * k + h / 2 ∈ Icc (x a) (x (a + ℓ)) from ⟨by linarith, hxb⟩)
    have ht12 : t₁ < t₂ := by
      by_contra hc
      rw [not_lt] at hc
      have := hmono.monotoneOn ht₂ ht₁ hc
      linarith
    obtain ⟨ξ', hξ', heq'⟩ := exists_sub_eq_deriv_mul hx ht12
    have hξ'I : ξ' ∈ I := ⟨by linarith [ht₁.1, hξ'.1], by linarith [ht₂.2, hξ'.2]⟩
    have hξ'lo : c + h * k - h / 2 < x ξ' := hxt₁ ▸ hmono ht₁ hξ'I hξ'.1
    have hξ'hi : x ξ' < c + h * k + h / 2 := hxt₂ ▸ hmono hξ'I ht₂ hξ'.2
    have hd' : 0 < deriv x ξ' := lt_of_lt_of_le hM (hspeed ξ' hξ'I)
    have hlen : t₂ - t₁ = h / deriv x ξ' := by
      rw [eq_div_iff hd'.ne']; rw [hxt₁, hxt₂] at heq'; linarith
    have hsub : Ico t₁ t₂ ⊆ latticeCell x I c h k := by
      intro t ht
      have htI : t ∈ I := ⟨by linarith [ht₁.1, ht.1], by linarith [ht₂.2, ht.2]⟩
      refine ⟨htI, ?_, ?_⟩
      · rw [← hxt₁]; exact hmono.monotoneOn ht₁ htI ht.1
      · rw [← hxt₂]; exact hmono htI ht₂ ht.2
    have hcell : ENNReal.ofReal (t₂ - t₁) ≤ volume (latticeCell x I c h k) := by
      rw [← Real.volume_Ico]; exact measure_mono hsub
    calc volume (nearLattice x I c h ρ k)
        ≤ ENNReal.ofReal (4 * ρ / h * (t₂ - t₁)) := by
          refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
          intro u₁ h₁ u₂ h₂
          rw [edist_dist, Real.dist_eq]
          apply ENNReal.ofReal_le_ofReal
          have key : ∀ s t, s ∈ nearLattice x I c h ρ k → t ∈ nearLattice x I c h ρ k →
              s < t → t - s ≤ 4 * ρ / h * (t₂ - t₁) := by
            intro s t hs ht hst
            obtain ⟨ξ, hξI, hxs, hxt, hlt⟩ := hpair k s t hs ht hst
            have a1 := (abs_lt.mp hs.2)
            have a2 := (abs_lt.mp ht.2)
            have hclose : |x ξ' - x ξ| ≤ h := by
              rw [abs_le]; constructor <;> linarith
            have hcmp := hslow ξ' hξ'I ξ hξI hclose
            have hdξ : 0 < deriv x ξ := lt_of_lt_of_le hM (hspeed ξ hξI)
            refine hlt.le.trans ?_
            rw [hlen, div_le_iff₀ hdξ]
            have : 4 * ρ / h * (h / deriv x ξ') * deriv x ξ =
                2 * ρ * (2 * deriv x ξ / deriv x ξ') := by
              field_simp; norm_num
            rw [this]
            have : 1 ≤ 2 * deriv x ξ / deriv x ξ' := by
              rw [le_div_iff₀ hd']; linarith
            nlinarith
          rcases lt_trichotomy u₁ u₂ with h | h | h
          · rw [abs_sub_comm, abs_of_pos (by linarith)]; exact key _ _ h₁ h₂ h
          · subst h; simp; have : 0 < t₂ - t₁ := by linarith
            positivity
          · rw [abs_of_pos (by linarith)]; exact key _ _ h₂ h₁ h
      _ = ENNReal.ofReal (4 * ρ / h) * ENNReal.ofReal (t₂ - t₁) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr
  -- assemble
  have hsum : ∀ k ∈ Finset.Icc lo hi, volume (nearLattice x I c h ρ k) ≤
      ENNReal.ofReal (4 * ρ / h) * volume (latticeCell x I c h k) +
        ((if lo = k then ENNReal.ofReal (2 * ρ / M) else 0) +
          (if hi = k then ENNReal.ofReal (2 * ρ / M) else 0)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    by_cases h1 : lo = k
    · simp only [h1, ↓reduceIte]
      exact (hcrude k).trans (le_add_left (le_add_right le_rfl))
    by_cases h2 : hi = k
    · simp only [h2, ↓reduceIte]
      exact (hcrude k).trans (le_add_left (le_add_left le_rfl))
    have hlo : lo < k := lt_of_le_of_ne hk.1 h1
    have hhi : k < hi := lt_of_le_of_ne hk.2 (Ne.symm h2)
    exact (hfine k hlo hhi).trans le_self_add
  have hcells : ∑ k ∈ Finset.Icc lo hi, volume (latticeCell x I c h k) ≤ ENNReal.ofReal ℓ := by
    rw [← measure_biUnion_finset]
    · calc volume (⋃ k ∈ Finset.Icc lo hi, latticeCell x I c h k) ≤ volume I := by
            apply measure_mono
            intro u hu
            simp only [Set.mem_iUnion] at hu
            obtain ⟨k, -, hk⟩ := hu
            exact hk.1
        _ = ENNReal.ofReal ℓ := by rw [hI, Real.volume_Icc]; ring_nf
    · intro j _ k _ hjk
      exact latticeCell_disjoint hh hjk
    · intro k _
      exact measurableSet_latticeCell hx.continuous k
  calc volume {u | u ∈ I ∧ ∃ k : ℤ, |x u - (c + h * k)| < ρ}
      ≤ volume (⋃ k ∈ Finset.Icc lo hi, nearLattice x I c h ρ k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.Icc lo hi, volume (nearLattice x I c h ρ k) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc lo hi, (ENNReal.ofReal (4 * ρ / h) * volume (latticeCell x I c h k) +
        ((if lo = k then ENNReal.ofReal (2 * ρ / M) else 0) +
          (if hi = k then ENNReal.ofReal (2 * ρ / M) else 0))) := Finset.sum_le_sum hsum
    _ = ENNReal.ofReal (4 * ρ / h) * ∑ k ∈ Finset.Icc lo hi, volume (latticeCell x I c h k) +
        (ENNReal.ofReal (2 * ρ / M) + ENNReal.ofReal (2 * ρ / M)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum,
          Finset.sum_ite_eq, Finset.sum_ite_eq]
        have hlo : lo ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨le_rfl, hκmono a haI _ hbI hab'⟩
        have hhi : hi ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hκmono a haI _ hbI hab', le_rfl⟩
        simp only [hlo, hhi, ↓reduceIte]
    _ ≤ ENNReal.ofReal (4 * ρ / h) * ENNReal.ofReal ℓ +
        (ENNReal.ofReal (2 * ρ / M) + ENNReal.ofReal (2 * ρ / M)) := by gcongr
    _ = ENNReal.ofReal (4 * ρ / h * ℓ + 4 * ρ / M) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

/-- A common column for finitely many fast sweeps with slowly varying speed:
a union bound over the near sets of all lattices. -/
theorem exists_common_lattice_safe {r : ℕ} (x : Fin r → ℝ → ℝ) (c h : Fin r → ℝ)
    {a ℓ δ M : ℝ} (hℓ : 0 < ℓ) (hδ : 0 < δ) (hM : 0 < M)
    (hδh : ∀ b, 32 * ((r : ℝ) + 1) * δ ≤ h b)
    (hMℓ : 32 * ((r : ℝ) + 1) * δ ≤ M * ℓ)
    (hx : ∀ b, Differentiable ℝ (x b))
    (hspeed : ∀ b, ∀ u ∈ Icc a (a + ℓ), M ≤ deriv (x b) u)
    (hslow : ∀ b, ∀ s ∈ Icc a (a + ℓ), ∀ t ∈ Icc a (a + ℓ), |x b s - x b t| ≤ h b →
      deriv (x b) s ≤ 2 * deriv (x b) t) :
    ∃ u ∈ Icc a (a + ℓ), ∀ b (k : ℤ), 2 * δ ≤ |x b u - (c b + h b * k)| := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have hh : ∀ b, 0 < h b := fun b => lt_of_lt_of_le (by positivity) (hδh b)
  let B : Fin r → Set ℝ := fun b =>
    {u | u ∈ Icc a (a + ℓ) ∧ ∃ k : ℤ, |x b u - (c b + h b * k)| < 2 * δ}
  have hB : ∀ b, volume (B b) ≤ ENNReal.ofReal (ℓ / (2 * ((r : ℝ) + 1))) := by
    intro b
    have hδb := hδh b
    refine (volume_near_lattice_le (hh b) hℓ.le (by positivity) ?_ hM (hx b) (hspeed b)
      (hslow b)).trans ?_
    · nlinarith
    · apply ENNReal.ofReal_le_ofReal
      have h1 : 4 * (2 * δ) / h b * ℓ ≤ ℓ / (4 * ((r : ℝ) + 1)) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (hh b) (by positivity)]
        nlinarith
      have h2 : 4 * (2 * δ) / M ≤ ℓ / (4 * ((r : ℝ) + 1)) := by
        rw [div_le_div_iff₀ hM (by positivity)]
        nlinarith
      have h3 : ℓ / (4 * ((r : ℝ) + 1)) + ℓ / (4 * ((r : ℝ) + 1)) =
          ℓ / (2 * ((r : ℝ) + 1)) := by
        field_simp; ring
      linarith
  by_contra hcon
  have hsub : Icc a (a + ℓ) ⊆ ⋃ b, B b := by
    intro u hu
    by_contra hnot
    apply hcon
    refine ⟨u, hu, fun b k => ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    exact hnot (Set.mem_iUnion.mpr ⟨b, hu, k, hlt⟩)
  have h1 := (measure_mono (μ := volume) hsub).trans
    ((measure_iUnion_fintype_le volume B).trans (Finset.sum_le_sum fun b _ => hB b))
  rw [Real.volume_Icc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (r : ℝ) * (ℓ / (2 * ((r : ℝ) + 1))) < ℓ := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end Hilbert16.PackageProofs.CommonSafeColumns
