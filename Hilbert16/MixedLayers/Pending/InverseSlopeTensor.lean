import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeNormal
import Hilbert16.MixedLayers.FastRecipe
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology


private lemma differentiableAt_iteratedDeriv_of_analytic {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (m : ℕ) :
    DifferentiableAt ℂ (iteratedDeriv m f) x := by
  have hc : ContDiffAt ℂ (((m + 1 : ℕ)) : WithTop ℕ∞) f x := hf.contDiffAt
  have hw : ContDiffWithinAt ℂ (((m + 1 : ℕ)) : WithTop ℕ∞) f (Set.univ : Set ℂ) x :=
    contDiffWithinAt_univ.mpr hc
  have hlt : ((m : ℕ) : WithTop ℕ∞) < (((m + 1 : ℕ)) : WithTop ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self m
  have hd := hw.differentiableWithinAt_iteratedDerivWithin (x := x) (m := m) hlt
    (by simp)
  have hd' : DifferentiableWithinAt ℂ (iteratedDeriv m f) Set.univ x := by
    rw [← iteratedDerivWithin_univ]
    exact hd
  rwa [differentiableWithinAt_univ] at hd'

private lemma iteratedDeriv_congr_eventuallyEq {f g : ℂ → ℂ} {x : ℂ}
    (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedDeriv n f x = iteratedDeriv n g x := by
  have h' : iteratedDeriv n f =ᶠ[𝓝 x] iteratedDeriv n g := by
    induction n with
    | zero => simpa [iteratedDeriv_zero] using h
    | succ n ih => simpa [iteratedDeriv_succ] using ih.deriv
  exact h'.eq_of_nhds

private lemma sum_choose_succ_shift (n : ℕ) (A B : ℕ → ℂ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * A (i + 1) * B (n - i)) +
      (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * A i * B (n + 1 - i)) =
    ∑ k ∈ Finset.range (n + 2), ((n + 1).choose k : ℂ) * A k * B (n + 1 - k) := by
  classical
  set c : ℕ → ℂ := fun i => (n.choose i : ℂ)
  set C : ℕ → ℂ := fun k => ((n + 1).choose k : ℂ)
  set x : ℂ := A 0 * B (n + 1)
  have hcoef : ∀ k ∈ Finset.range (n + 2), c (k - 1) + c k = C k + (if k = 0 then 1 else 0) := by
    intro k hk
    simp only [Finset.mem_range] at hk
    by_cases h0 : k = 0
    · subst h0
      simp [c, C]
    · by_cases hlast : k = n + 1
      · subst hlast
        simp [c, C]
      · have hk1 : 1 ≤ k := by omega
        have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
        have hs : (k - 1).succ = k := hsub
        have hC : C k = c (k - 1) + c k := by
          rw [show C k = ((n + 1).choose ((k - 1) + 1) : ℂ) by rw [hsub]]
          rw [Nat.choose_succ_succ]
          simp only [c, hs]
          push_cast
          ring
        rw [hC]
        simp [h0]
  have h1 : (∑ k ∈ Finset.range (n + 2), c (k - 1) * A k * B (n + 1 - k)) =
      x + ∑ i ∈ Finset.range (n + 1), c i * A (i + 1) * B (n - i) := by
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · simp [c, x]
    · refine Finset.sum_congr rfl (fun k hk => ?_)
      simp only [Finset.mem_range] at hk
      have hk1 : k + 1 - 1 = k := by omega
      have hk2 : n + 1 - (k + 1) = n - k := by omega
      rw [hk1, hk2]
  have h2 : (∑ k ∈ Finset.range (n + 2), c k * A k * B (n + 1 - k)) =
      ∑ i ∈ Finset.range (n + 1), c i * A i * B (n + 1 - i) := by
    rw [Finset.sum_range_succ]
    simp [c]
  have h3 : (∑ k ∈ Finset.range (n + 2), c (k - 1) * A k * B (n + 1 - k)) +
      (∑ k ∈ Finset.range (n + 2), c k * A k * B (n + 1 - k)) =
      (∑ k ∈ Finset.range (n + 2), C k * A k * B (n + 1 - k)) + x := by
    calc (∑ k ∈ Finset.range (n + 2), c (k - 1) * A k * B (n + 1 - k)) +
          (∑ k ∈ Finset.range (n + 2), c k * A k * B (n + 1 - k))
        = ∑ k ∈ Finset.range (n + 2),
            (c (k - 1) * A k * B (n + 1 - k) + c k * A k * B (n + 1 - k)) :=
          (Finset.sum_add_distrib).symm
      _ = ∑ k ∈ Finset.range (n + 2),
            (C k * A k * B (n + 1 - k) + (if k = 0 then A 0 * B (n + 1) else 0)) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [← add_mul, ← add_mul, hcoef k hk]
          by_cases h0 : k = 0
          · subst h0; simp; ring
          · simp [h0]
      _ = (∑ k ∈ Finset.range (n + 2), C k * A k * B (n + 1 - k)) +
            ∑ k ∈ Finset.range (n + 2), (if k = 0 then A 0 * B (n + 1) else 0) :=
          Finset.sum_add_distrib
      _ = (∑ k ∈ Finset.range (n + 2), C k * A k * B (n + 1 - k)) + x := by
          rw [Finset.sum_ite_eq']
          simp [x]
  have hx : x + ((∑ i ∈ Finset.range (n + 1), c i * A (i + 1) * B (n - i)) +
      (∑ i ∈ Finset.range (n + 1), c i * A i * B (n + 1 - i))) =
      x + ∑ k ∈ Finset.range (n + 2), C k * A k * B (n + 1 - k) := by
    rw [← add_assoc, ← h1, ← h2, h3, add_comm]
  exact add_left_cancel hx

private lemma iteratedDeriv_mul_of_analytic {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (fun z => f z * g z))
      (fun x => ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x) U := by
  induction n with
  | zero =>
    intro x hx
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x hx
    have hd : deriv (iteratedDeriv n (fun z => f z * g z)) x =
        deriv (fun y => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y) x :=
      (Set.EqOn.deriv ih hU) hx
    rw [iteratedDeriv_succ, hd]
    have hdiff : ∀ i ∈ Finset.range (n + 1),
        DifferentiableAt ℂ (fun y => (n.choose i : ℂ) * iteratedDeriv i f y *
          iteratedDeriv (n - i) g y) x := by
      intro i hi
      exact (DifferentiableAt.const_mul
        (differentiableAt_iteratedDeriv_of_analytic (hf x hx) i) _).mul
        (differentiableAt_iteratedDeriv_of_analytic (hg x hx) (n - i))
    rw [show (fun y => ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y)
      = (∑ i ∈ Finset.range (n + 1),
        fun y => (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y)
      from (Finset.sum_fn _ _).symm]
    rw [deriv_sum hdiff]
    have hstep : (∑ i ∈ Finset.range (n + 1),
          deriv (fun y => (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y) x) =
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv (i + 1) f x *
          iteratedDeriv (n - i) g x) +
        (∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * iteratedDeriv i f x *
          iteratedDeriv (n + 1 - i) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      have h1 : DifferentiableAt ℂ (iteratedDeriv i f) x :=
        differentiableAt_iteratedDeriv_of_analytic (hf x hx) i
      have h2 : DifferentiableAt ℂ (iteratedDeriv (n - i) g) x :=
        differentiableAt_iteratedDeriv_of_analytic (hg x hx) (n - i)
      have h3 : (fun y => (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y) =
          ((fun y => (n.choose i : ℂ) * iteratedDeriv i f y) *
            fun y => iteratedDeriv (n - i) g y) := rfl
      rw [h3, deriv_mul (h1.const_mul _) h2, deriv_const_mul _ h1]
      rw [show deriv (iteratedDeriv i f) x = iteratedDeriv (i + 1) f x from by
        rw [← iteratedDeriv_succ]]
      rw [show deriv (iteratedDeriv (n - i) g) x = iteratedDeriv (n - i + 1) g x from by
        rw [← iteratedDeriv_succ]]
      rw [show n - i + 1 = n + 1 - i by omega]
    rw [hstep, sum_choose_succ_shift n (fun k => iteratedDeriv k f x)
      (fun k => iteratedDeriv k g x)]

private lemma fastInfinityExtension_eventuallyEq_germ {f g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : AnalyticAt ℂ g 0) (hagree : ∀ h ∈ Metric.ball (0 : ℂ) ρ, h ≠ 0 → g h = f h⁻¹) :
    fastInfinityExtension f =ᶠ[𝓝 0] g := by
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Metric.ball (0 : ℂ) ρ, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ), ?_⟩
  intro h hh
  by_cases h0 : h = 0
  · subst h0
    simp only [fastInfinityExtension]
    have hball : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ Metric.ball (0 : ℂ) ρ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have heq : g =ᶠ[𝓝[≠] (0 : ℂ)] fun z => f z⁻¹ := by
      filter_upwards [eventually_mem_nhdsWithin, hball] with z hz hzb
      exact hagree z hzb (by simpa using hz)
    have hlim : Filter.Tendsto (fun z => f z⁻¹) (𝓝[≠] (0 : ℂ)) (𝓝 (g 0)) :=
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' heq
    exact hlim.limUnder_eq
  · simp only [fastInfinityExtension, ite_eq_right h0]
    exact (hagree h hh h0).symm

/-- Inverse-slope normality is preserved by products of families with independent indices, the degrees
adding. Source: `08-mixed.tex:1094–1118,1130–1135`. -/
theorem InverseSlopeNormal.tensor {S : MixedSpec} {ι κ : Type} {d : ι → ℕ} {e : κ → ℕ}
    {rE rv reta : ℝ} (hE : 0 ≤ rE)
    {f : ι → ℂ → FastEndpointOrdinaryPoint S → ℂ} {g : κ → ℂ → FastEndpointOrdinaryPoint S → ℂ}
    (hf : InverseSlopeNormal S d rE rv reta f) (hg : InverseSlopeNormal S e rE rv reta g) :
    InverseSlopeNormal S (fun i : ι × κ => d i.1 + e i.2) rE rv reta
      (fun i c y => f i.1 c y * g i.2 c y) := by
  classical
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  have hgermf : ∀ i : ι, ∃ (ρ : ℝ) (G : ℂ × FastEndpointOrdinaryPoint S → ℂ),
      0 < ρ ∧ AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) ρ → h ≠ 0 → y ∈ fastEndpointOrdinaryRoom S rv reta →
        G (h, y) = f i h⁻¹ y := by
    intro i
    obtain ⟨ρ, hρ, G, hA, hB⟩ := hf1 i
    exact ⟨ρ, G, hρ, hA, hB⟩
  have hgermg : ∀ j : κ, ∃ (ρ : ℝ) (G : ℂ × FastEndpointOrdinaryPoint S → ℂ),
      0 < ρ ∧ AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) ρ ×ˢ fastEndpointOrdinaryRoom S rv reta) ∧
      ∀ h y, h ∈ Metric.ball (0 : ℂ) ρ → h ≠ 0 → y ∈ fastEndpointOrdinaryRoom S rv reta →
        G (h, y) = g j h⁻¹ y := by
    intro j
    obtain ⟨ρ, hρ, G, hA, hB⟩ := hg1 j
    exact ⟨ρ, G, hρ, hA, hB⟩
  choose ρf gemf hρf hgemfana hgemfid using hgermf
  choose ρg gemg hρg hgemgana hgemgid using hgermg
  choose Bf hBfnn hBfsum hBfbd using hf2
  choose Bg hBgnn hBgsum hBgbd using hg2
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j⟩
    refine ⟨min (ρf i) (ρg j), lt_min (hρf i) (hρg j), fun z => gemf i z * gemg j z, ?_, ?_⟩
    · have h1 : AnalyticOnNhd ℂ (gemf i)
          (Metric.ball (0 : ℂ) (min (ρf i) (ρg j)) ×ˢ fastEndpointOrdinaryRoom S rv reta) :=
        (hgemfana i).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_left _ _)) (fun _ hx => hx))
      have h2 : AnalyticOnNhd ℂ (gemg j)
          (Metric.ball (0 : ℂ) (min (ρf i) (ρg j)) ×ˢ fastEndpointOrdinaryRoom S rv reta) :=
        (hgemgana j).mono (Set.prod_mono (Metric.ball_subset_ball (min_le_right _ _)) (fun _ hx => hx))
      exact h1.mul h2
    · intro h y hh hh0 hy
      show gemf i (h, y) * gemg j (h, y) = f i h⁻¹ y * g j h⁻¹ y
      rw [hgemfid i h y (Metric.ball_subset_ball (min_le_left _ _) hh) hh0 hy,
        hgemgid j h y (Metric.ball_subset_ball (min_le_right _ _) hh) hh0 hy]
  · intro p
    refine ⟨fun idx => ∑ a ∈ Finset.range (p + 1), Bf a idx.1 * Bg (p - a) idx.2, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩
      exact Finset.sum_nonneg (fun a ha => mul_nonneg (hBfnn a i) (hBgnn (p - a) j))
    · have hterm : ∀ a ∈ Finset.range (p + 1),
          Summable (fun idx : ι × κ =>
            (Bf a idx.1 * rE ^ d idx.1) * (Bg (p - a) idx.2 * rE ^ e idx.2)) := by
        intro a ha
        exact (hBfsum a).mul_of_nonneg (hBgsum (p - a))
          (fun i => mul_nonneg (hBfnn a i) (pow_nonneg hE _))
          (fun j => mul_nonneg (hBgnn (p - a) j) (pow_nonneg hE _))
      have hs := summable_sum hterm
      refine Summable.congr hs (fun idx => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [pow_add]
      ring
    · rintro ⟨i, j⟩ y hy
      set ρ : ℝ := min (ρf i) (ρg j) with hρdef
      have hρpos : 0 < ρ := lt_min (hρf i) (hρg j)
      have hmonoF : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (ρf i) :=
        Metric.ball_subset_ball (min_le_left _ _)
      have hmonoG : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (ρg j) :=
        Metric.ball_subset_ball (min_le_right _ _)
      have hsliceF : AnalyticOnNhd ℂ (fun h : ℂ => gemf i (h, y)) (Metric.ball (0 : ℂ) (ρf i)) := by
        intro x hx
        have hxa : AnalyticAt ℂ (gemf i) (x, y) := hgemfana i (x, y) ⟨hx, hy⟩
        have hid : AnalyticAt ℂ (fun z : ℂ => (z, y)) x :=
          (analyticAt_id (𝕜 := ℂ)).prod analyticAt_const
        simpa [Function.comp_def] using hxa.comp (f := fun z : ℂ => (z, y)) hid
      have hsliceG : AnalyticOnNhd ℂ (fun h : ℂ => gemg j (h, y)) (Metric.ball (0 : ℂ) (ρg j)) := by
        intro x hx
        have hxa : AnalyticAt ℂ (gemg j) (x, y) := hgemgana j (x, y) ⟨hx, hy⟩
        have hid : AnalyticAt ℂ (fun z : ℂ => (z, y)) x :=
          (analyticAt_id (𝕜 := ℂ)).prod analyticAt_const
        simpa [Function.comp_def] using hxa.comp (f := fun z : ℂ => (z, y)) hid
      have hanaF : AnalyticOnNhd ℂ (fun h : ℂ => gemf i (h, y)) (Metric.ball (0 : ℂ) ρ) :=
        hsliceF.mono hmonoF
      have hanaG : AnalyticOnNhd ℂ (fun h : ℂ => gemg j (h, y)) (Metric.ball (0 : ℂ) ρ) :=
        hsliceG.mono hmonoG
      have hleib := iteratedDeriv_mul_of_analytic (U := Metric.ball (0 : ℂ) ρ) Metric.isOpen_ball
        hanaF hanaG p (Metric.mem_ball_self hρpos)
      have hF : fastInfinityExtension (fun c => f i c y) =ᶠ[𝓝 0]
          (fun h => gemf i (h, y)) :=
        fastInfinityExtension_eventuallyEq_germ (hρf i)
          (hsliceF 0 (Metric.mem_ball_self (hρf i)))
          (fun h hh hh0 => hgemfid i h y hh hh0 hy)
      have hG : fastInfinityExtension (fun c => g j c y) =ᶠ[𝓝 0]
          (fun h => gemg j (h, y)) :=
        fastInfinityExtension_eventuallyEq_germ (hρg j)
          (hsliceG 0 (Metric.mem_ball_self (hρg j)))
          (fun h hh hh0 => hgemgid j h y hh hh0 hy)
      have hP : fastInfinityExtension (fun c => f i c y * g j c y) =ᶠ[𝓝 0]
          (fun h => gemf i (h, y) * gemg j (h, y)) := by
        refine fastInfinityExtension_eventuallyEq_germ hρpos ?_ ?_
        · exact (hsliceF 0 (Metric.mem_ball_self (hρf i))).mul
            (hsliceG 0 (Metric.mem_ball_self (hρg j)))
        · intro h hh hh0
          rw [hgemfid i h y (hmonoF hh) hh0 hy, hgemgid j h y (hmonoG hh) hh0 hy]
      have hderiv : iteratedDeriv p (fastInfinityExtension (fun c => f i c y * g j c y)) 0
          = iteratedDeriv p (fun h => gemf i (h, y) * gemg j (h, y)) 0 :=
        iteratedDeriv_congr_eventuallyEq hP p
      rw [hderiv, hleib, Finset.sum_div]
      have hterm2 : ∀ a ∈ Finset.range (p + 1),
          (p.choose a : ℂ) * iteratedDeriv a (fun h => gemf i (h, y)) 0 *
            iteratedDeriv (p - a) (fun h => gemg j (h, y)) 0 / (p.factorial : ℂ) =
          (iteratedDeriv a (fun h => gemf i (h, y)) 0 / (a.factorial : ℂ)) *
            (iteratedDeriv (p - a) (fun h => gemg j (h, y)) 0 / ((p - a).factorial : ℂ)) := by
        intro a ha
        have hap : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hfac : ((p.factorial : ℕ) : ℂ) =
            (p.choose a : ℂ) * (a.factorial : ℂ) * ((p - a).factorial : ℂ) := by
          have h := Nat.choose_mul_factorial_mul_factorial hap
          rw [← h]
          push_cast
          ring
        have hane : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
        have hbne : ((p - a).factorial : ℂ) ≠ 0 := by
          exact_mod_cast Nat.factorial_ne_zero (p - a)
        have hcne : (p.choose a : ℂ) ≠ 0 := by
          have : 0 < p.choose a := Nat.choose_pos hap
          exact_mod_cast this.ne'
        rw [hfac]
        field_simp
      rw [Finset.sum_congr rfl hterm2]
      have hbound : ∀ a ∈ Finset.range (p + 1),
          ‖(iteratedDeriv a (fun h => gemf i (h, y)) 0 / (a.factorial : ℂ)) *
            (iteratedDeriv (p - a) (fun h => gemg j (h, y)) 0 / ((p - a).factorial : ℂ))‖
          ≤ Bf a i * Bg (p - a) j := by
        intro a ha
        rw [norm_mul]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (hBfnn a i)
        · rw [← iteratedDeriv_congr_eventuallyEq hF a]
          exact hBfbd a i y hy
        · rw [← iteratedDeriv_congr_eventuallyEq hG (p - a)]
          exact hBgbd (p - a) j y hy
      calc ‖∑ a ∈ Finset.range (p + 1),
            (iteratedDeriv a (fun h => gemf i (h, y)) 0 / (a.factorial : ℂ)) *
              (iteratedDeriv (p - a) (fun h => gemg j (h, y)) 0 / ((p - a).factorial : ℂ))‖
          ≤ ∑ a ∈ Finset.range (p + 1),
            ‖(iteratedDeriv a (fun h => gemf i (h, y)) 0 / (a.factorial : ℂ)) *
              (iteratedDeriv (p - a) (fun h => gemg j (h, y)) 0 / ((p - a).factorial : ℂ))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ a ∈ Finset.range (p + 1), Bf a i * Bg (p - a) j :=
            Finset.sum_le_sum hbound

end Hilbert16.MixedLayers
