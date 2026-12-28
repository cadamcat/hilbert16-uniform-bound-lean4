import Hilbert16.Preparation.RealPreparation
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AnalyticDefs
/-!
# Weierstrass preparation on a product box around a point
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set
open Filter
open scoped Topology

private lemma snoc_sub_m {N : ℕ} (m : Space (N + 1)) (x : Space N) (t : ℝ) :
    Fin.snoc x t - m = snocBox (x - Fin.init m, t - m (Fin.last N)) := by
  ext i
  simp only [snocBox, Pi.sub_apply]
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc, Pi.sub_apply, Fin.init_def]

private lemma m_add_snoc_sub {N : ℕ} (m : Space (N + 1)) (x : Space N) (t : ℝ) :
    m + Fin.snoc (x - Fin.init m) (t - m (Fin.last N)) = Fin.snoc x t := by
  have := snoc_sub_m m x t
  dsimp [snocBox] at this
  rw [← this]
  abel

private lemma m_add_snoc_zero {N : ℕ} (m : Space (N + 1)) (t : ℝ) :
    m + Fin.snoc (0 : Space N) t = Fin.snoc (Fin.init m) (m (Fin.last N) + t) := by
  ext i
  simp only [Pi.add_apply]
  refine Fin.lastCases ?_ ?_ i
  · simp only [Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc, Pi.zero_apply, add_zero, Fin.init_def]

private lemma analyticAt_translation {n : ℕ} (f : Space n → ℝ) (m : Space n)
    (hf : AnalyticAt ℝ f m) :
    AnalyticAt ℝ (fun z => f (m + z)) 0 := by
  have haff : AnalyticAt ℝ (fun z : Space n => m + z) 0 := by
    have h1 : AnalyticAt ℝ (fun _ : Space n => m) 0 := analyticAt_const
    have h2 : AnalyticAt ℝ (fun z : Space n => z) 0 :=
      (ContinuousLinearMap.id ℝ (Space n)).analyticAt 0
    have : (fun z : Space n => m + z) = (fun _ => m) + (fun z => z) := rfl
    rw [this]
    exact h1.add h2
  have heq : (fun z => m + z) 0 = m := by simp
  exact hf.comp_of_eq haff heq

private lemma analyticAt_sub_translation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → ℝ) (m : E) (z₀ : E)
    (hg : AnalyticAt ℝ g z₀) :
    AnalyticAt ℝ (fun z => g (z - m)) (m + z₀) := by
  have haff : AnalyticAt ℝ (fun z : E => z - m) (m + z₀) := by
    have h1 : AnalyticAt ℝ (fun z : E => z) (m + z₀) :=
      (ContinuousLinearMap.id ℝ E).analyticAt (m + z₀)
    have h2 : AnalyticAt ℝ (fun _ : E => m) (m + z₀) := analyticAt_const
    have : (fun z : E => z - m) = (fun z => z) - (fun _ => m) := rfl
    rw [this]
    exact h1.sub h2
  have heq : (fun z => z - m) (m + z₀) = z₀ := by simp
  exact hg.comp_of_eq haff heq

private def unSnocCLM (N : ℕ) : Space (N + 1) →L[ℝ] Space N × ℝ :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun j : Fin N => ContinuousLinearMap.proj (Fin.castSucc j))
    (ContinuousLinearMap.proj (Fin.last N))

private lemma unSnocCLM_apply_snoc {N : ℕ} (x : Space N) (t : ℝ) :
    unSnocCLM N (Fin.snoc x t) = (x, t) := by
  apply Prod.ext
  · ext j
    simp [unSnocCLM, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.proj_apply, Fin.snoc_castSucc]
  · simp [unSnocCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply, Fin.snoc_last]

private lemma monic_eval_eq_sum {d : ℕ} (P : Polynomial ℝ) (hmonic : P.Monic) (hdeg : P.natDegree = d) (s : ℝ) :
    P.eval s = s ^ d + ∑ i : Fin d, P.coeff (i : ℕ) * s ^ (i : ℕ) := by
  have hlt : P.natDegree < d + 1 := by rw [hdeg]; exact Nat.lt_succ_self d
  rw [Polynomial.eval_eq_sum_range' hlt]
  rw [Finset.sum_range_succ]
  have hlead : P.coeff d = 1 := by
    have := hmonic.leadingCoeff
    rw [Polynomial.leadingCoeff, hdeg] at this
    exact this
  rw [hlead, one_mul, add_comm]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun k : ℕ => P.coeff k * s ^ k) d).symm

private lemma continuous_snocBox (N : ℕ) :
    Continuous (snocBox : Space N × ℝ → Space (N + 1)) :=
  Continuous.finSnoc (A := fun _ : Fin (N + 1) => ℝ) continuous_fst continuous_snd

/-- Weierstrass preparation in function form at a point `m`: a function general
of order `d` at `m` is a nonvanishing analytic unit times a monic polynomial of
degree `d` in `t − m_last`, with coefficients analytic in the base variables,
on a product box around `m`.
Source: refs/lion-rolin-1997-aif-1583.txt:612–626 (théorème de préparation).

Sketch. Translate `m` to the origin (`G v = F (v + m)` is analytic at `0`, with
the same order on the vertical line) and apply
`AnalyticAt.exists_real_preparation` (`Hilbert16/Preparation/RealPreparation.lean:21`).
The coefficients `(P x).coeff i` are analytic at `0`, `P x` is monic of degree `d`
near `0`, and `u` is analytic and nonzero near `0`; all `∀ᶠ` statements hold on
a product box `A' ×ˢ I` (shrink inside the neighborhood of `m` in `U` on which
`F` is analytic). Expand `(P x).eval s` with `Polynomial.eval_eq_sum_range` and
the monic leading coefficient, and translate back. -/
theorem wpt_monic_at {N d : ℕ} {F : Space (N + 1) → ℝ} {U : Set (Space (N + 1))}
    (hF : AnalyticOnNhd ℝ F U) (hU : IsOpen U) {m : Space (N + 1)} (hm : m ∈ U)
    (hd : analyticOrderAt (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) 0 =
      (d : ℕ∞)) :
    ∃ (A' : Set (Space N)) (I : Set ℝ) (a : Fin d → Space N → ℝ) (u : Space (N + 1) → ℝ),
      Fin.init m ∈ A' ∧ m (Fin.last N) ∈ I ∧ IsOpen A' ∧ IsOpen I ∧
      (snocBox '' (A' ×ˢ I)) ⊆ U ∧
      (∀ i, AnalyticOnNhd ℝ (a i) A') ∧ AnalyticOnNhd ℝ u (snocBox '' (A' ×ˢ I)) ∧
      (∀ w ∈ snocBox '' (A' ×ˢ I), u w ≠ 0) ∧
      ∀ x ∈ A', ∀ t ∈ I, F (Fin.snoc x t) =
        u (Fin.snoc x t) * ((t - m (Fin.last N)) ^ d +
          ∑ i : Fin d, a i x * (t - m (Fin.last N)) ^ (i : ℕ)) := by
  let f : Space (N + 1) → ℝ := fun z => F (m + z)
  have hf : AnalyticAt ℝ f 0 := analyticAt_translation F m (hF m hm)
  have hfeq (t : ℝ) : f (Fin.snoc (0 : Space N) t) =
      F (Fin.snoc (Fin.init m) (m (Fin.last N) + t)) := by
    dsimp [f]
    rw [m_add_snoc_zero]
  have horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space N) t)) 0 = (d : ℕ∞) := by
    have : (fun t : ℝ => f (Fin.snoc (0 : Space N) t)) =
        (fun t : ℝ => F (Fin.snoc (Fin.init m) (m (Fin.last N) + t))) := by
      funext t
      exact hfeq t
    rw [this, hd]
  obtain ⟨P, u_prep, _, hcoeff, hmonic, hu_an, _, hfactor⟩ :=
    AnalyticAt.exists_real_preparation hf horder
  have htend_fst : Tendsto (fun z : Space N × ℝ => z.1) (𝓝 (0 : Space N × ℝ)) (𝓝 (0 : Space N)) := by
    simpa only [Prod.fst_zero] using
      (continuous_fst (X := Space N) (Y := ℝ)).tendsto (0 : Space N × ℝ)
  have h1 : ∀ᶠ z in 𝓝 (0 : Space N × ℝ), (P z.1).Monic ∧ (P z.1).natDegree = d :=
    htend_fst.eventually hmonic
  have h2 : ∀ᶠ z in 𝓝 (0 : Space N × ℝ),
      ∀ i : Fin d, AnalyticAt ℝ (fun x => (P x).coeff (i : ℕ)) z.1 := by
    have h_ev : ∀ᶠ x in 𝓝 (0 : Space N), ∀ i : Fin d, AnalyticAt ℝ (fun x => (P x).coeff (i : ℕ)) x := by
      rw [eventually_all]
      intro i
      have hopen : IsOpen {x | AnalyticAt ℝ (fun x => (P x).coeff (i : ℕ)) x} :=
        isOpen_analyticAt ℝ (fun x => (P x).coeff (i : ℕ))
      have hmem : (0 : Space N) ∈ {x | AnalyticAt ℝ (fun x => (P x).coeff (i : ℕ)) x} :=
        hcoeff (i : ℕ)
      exact hopen.mem_nhds hmem
    exact htend_fst.eventually h_ev
  have h3 : ∀ᶠ z in 𝓝 (0 : Space N × ℝ), AnalyticAt ℝ u_prep z := by
    have hopen : IsOpen {z | AnalyticAt ℝ u_prep z} := isOpen_analyticAt ℝ u_prep
    exact hopen.mem_nhds hu_an
  have h4 : ∀ᶠ z in 𝓝 (0 : Space N × ℝ),
      u_prep z ≠ 0 ∧ f (Fin.snoc z.1 z.2) = (P z.1).eval z.2 * u_prep z := hfactor
  have h5 : ∀ᶠ z in 𝓝 (0 : Space N × ℝ), m + Fin.snoc z.1 z.2 ∈ U := by
    have hcont : Continuous (fun z : Space N × ℝ => m + Fin.snoc z.1 z.2) :=
      continuous_const.add (continuous_snocBox N)
    have htend := hcont.tendsto (0 : Space N × ℝ)
    have hz : m + Fin.snoc (0 : Space N × ℝ).1 (0 : Space N × ℝ).2 = m := by
      ext i
      simp only [Pi.add_apply, Prod.fst_zero, Prod.snd_zero]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    rw [hz] at htend
    exact htend (hU.mem_nhds hm)
  let W := {z : Space N × ℝ |
    ((P z.1).Monic ∧ (P z.1).natDegree = d) ∧
    (∀ i : Fin d, AnalyticAt ℝ (fun x => (P x).coeff (i : ℕ)) z.1) ∧
    AnalyticAt ℝ u_prep z ∧
    (u_prep z ≠ 0 ∧ f (Fin.snoc z.1 z.2) = (P z.1).eval z.2 * u_prep z) ∧
    (m + Fin.snoc z.1 z.2 ∈ U)}
  have hW : W ∈ 𝓝 (0 : Space N × ℝ) :=
    h1.and (h2.and (h3.and (h4.and h5)))
  rw [nhds_prod_eq, mem_prod_iff] at hW
  obtain ⟨U₁, hU₁, U₂, hU₂, hsubW⟩ := hW
  let A'₀ : Set (Space N) := interior U₁
  let I₀ : Set ℝ := interior U₂
  have hA'₀_open : IsOpen A'₀ := isOpen_interior
  have hI₀_open : IsOpen I₀ := isOpen_interior
  have hA'₀_zero : (0 : Space N) ∈ A'₀ := mem_interior_iff_mem_nhds.mpr hU₁
  have hI₀_zero : (0 : ℝ) ∈ I₀ := mem_interior_iff_mem_nhds.mpr hU₂
  have hbox_sub : A'₀ ×ˢ I₀ ⊆ W := by
    calc
      A'₀ ×ˢ I₀ ⊆ U₁ ×ˢ U₂ := by gcongr <;> apply interior_subset
      _ ⊆ W := hsubW
  let x₀ : Space N := Fin.init m
  let t₀ : ℝ := m (Fin.last N)
  let A' : Set (Space N) := (fun x => x - x₀) ⁻¹' A'₀
  let I : Set ℝ := (fun t => t - t₀) ⁻¹' I₀
  have hA'_init : Fin.init m ∈ A' := by
    change Fin.init m - x₀ ∈ A'₀
    simp [x₀, hA'₀_zero]
  have hI_last : m (Fin.last N) ∈ I := by
    change m (Fin.last N) - t₀ ∈ I₀
    simp [t₀, hI₀_zero]
  have hA'_op : IsOpen A' := hA'₀_open.preimage (continuous_sub_right x₀)
  have hI_op : IsOpen I := hI₀_open.preimage (continuous_sub_right t₀)
  let a : Fin d → Space N → ℝ := fun i x => (P (x - x₀)).coeff (i : ℕ)
  let u : Space (N + 1) → ℝ := fun w => u_prep (unSnocCLM N (w - m))
  have hsnoc_mem (x : Space N) (hx : x ∈ A') (t : ℝ) (ht : t ∈ I) :
      (x - x₀, t - t₀) ∈ W :=
    hbox_sub ⟨hx, ht⟩
  have hsub_U : (snocBox '' (A' ×ˢ I)) ⊆ U := by
    rintro w ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    dsimp [snocBox]
    have hWmem := hsnoc_mem x hx t ht
    have huU := hWmem.2.2.2.2
    have hvec : m + Fin.snoc (x - x₀) (t - t₀) = Fin.snoc x t := m_add_snoc_sub m x t
    rw [hvec] at huU
    exact huU
  have ha_an : ∀ i, AnalyticOnNhd ℝ (a i) A' := by
    intro i x hx
    have hx_zero : x - x₀ ∈ A'₀ := hx
    have hmem : (x - x₀, (0 : ℝ)) ∈ A'₀ ×ˢ I₀ := ⟨hx_zero, hI₀_zero⟩
    have hWmem := hbox_sub hmem
    have han := hWmem.2.1 i
    have htrans := analyticAt_sub_translation (fun y => (P y).coeff (i : ℕ)) x₀ (x - x₀) han
    have hxeq : x₀ + (x - x₀) = x := by abel
    rw [hxeq] at htrans
    exact htrans
  have hu_an' : AnalyticOnNhd ℝ u (snocBox '' (A' ×ˢ I)) := by
    rintro w ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    dsimp [snocBox]
    have hWmem := hsnoc_mem x hx t ht
    have han_prep := hWmem.2.2.1
    have hsnoc_eq : unSnocCLM N (Fin.snoc x t - m) = (x - x₀, t - t₀) := by
      have : Fin.snoc x t - m = Fin.snoc (x - x₀) (t - t₀) := snoc_sub_m m x t
      rw [this, unSnocCLM_apply_snoc]
    rw [← hsnoc_eq] at han_prep
    let u₀ : Space (N + 1) → ℝ := u_prep ∘ unSnocCLM N
    have hu₀_an : AnalyticAt ℝ u₀ (Fin.snoc x t - m) :=
      han_prep.comp ((unSnocCLM N).analyticAt (Fin.snoc x t - m))
    have htrans := analyticAt_sub_translation u₀ m (Fin.snoc x t - m) hu₀_an
    have hweq : m + (Fin.snoc x t - m) = Fin.snoc x t := by abel
    rw [hweq] at htrans
    exact htrans
  have hu_nz' : ∀ w ∈ snocBox '' (A' ×ˢ I), u w ≠ 0 := by
    rintro w ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    dsimp [snocBox]
    have hWmem := hsnoc_mem x hx t ht
    have hnz := hWmem.2.2.2.1.1
    have hsnoc_eq : unSnocCLM N (Fin.snoc x t - m) = (x - x₀, t - t₀) := by
      have : Fin.snoc x t - m = Fin.snoc (x - x₀) (t - t₀) := snoc_sub_m m x t
      rw [this, unSnocCLM_apply_snoc]
    dsimp [u]
    rw [hsnoc_eq]
    exact hnz
  have heq : ∀ x ∈ A', ∀ t ∈ I, F (Fin.snoc x t) =
      u (Fin.snoc x t) * ((t - m (Fin.last N)) ^ d +
        ∑ i : Fin d, a i x * (t - m (Fin.last N)) ^ (i : ℕ)) := by
    intro x hx t ht
    have hWmem := hsnoc_mem x hx t ht
    have hmonic_x := hWmem.1.1
    have hdeg_x := hWmem.1.2
    have hfactor_xt := hWmem.2.2.2.1.2
    have hf_val : f (Fin.snoc (x - x₀) (t - t₀)) = F (Fin.snoc x t) := by
      dsimp [f]
      rw [m_add_snoc_sub]
    have hu_val : u (Fin.snoc x t) = u_prep (x - x₀, t - t₀) := by
      dsimp [u]
      have : Fin.snoc x t - m = Fin.snoc (x - x₀) (t - t₀) := snoc_sub_m m x t
      rw [this, unSnocCLM_apply_snoc]
    have hpoly : (P (x - x₀)).eval (t - t₀) =
        (t - t₀) ^ d + ∑ i : Fin d, a i x * (t - t₀) ^ (i : ℕ) :=
      monic_eval_eq_sum (P (x - x₀)) hmonic_x hdeg_x (t - t₀)
    rw [hf_val] at hfactor_xt
    rw [hu_val]
    rw [hfactor_xt]
    rw [hpoly]
    rw [mul_comm]
  refine ⟨A', I, a, u, hA'_init, hI_last, hA'_op, hI_op, hsub_U, ha_an, hu_an', hu_nz', heq⟩

end Hilbert16.SetCells.Reduced
