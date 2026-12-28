import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LeadingDifference
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealClasses
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Uniform affine exponential sums of the varied logarithms

Affine exponential sums of later logarithms with a controlled background
remainder satisfy the leading-term bounds of `AffineSum` sufficiently far out
on each path, and polylogarithmic jet bounds in terms of their values.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

/-- The varied logarithms as a family over nodes. -/
def logs (V : ControlledPathVariations X J) (q : ℕ) : Fin m → ℝ → ℝ := fun j => pathLog V q j

theorem logs_smooth (q : ℕ) (j : Fin m) : Smooth (logs V q j) := pathLog_smooth V q j

/-- Uniform exponential jets for all nodes from `j₀` on. -/
theorem uniform_exp_jets {j₀ : Fin m} (hg : ∀ j, j₀ ≤ j → Good V S j) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u =>
      ∀ j, j₀ ≤ j → JetsAt S K P (fun t => Real.exp (pathLog V q j t)) u) := by
  classical
  have hex : ∀ j : Fin m, ∃ C : ℝ, ∃ P : ℕ, 0 ≤ C ∧ (j₀ ≤ j →
      Tail (startOf V) (fun q u => JetsAt S C P (pathLog V q j) u)) := by
    intro j
    by_cases hj : j₀ ≤ j
    · obtain ⟨C, P, hC, ht⟩ := (hg j hj).jets
      exact ⟨C, P, hC, fun _ => ht⟩
    · exact ⟨0, 0, le_rfl, fun h => absurd h hj⟩
  choose C P hC ht using hex
  set Kj : Fin m → ℝ := fun j => (S.factorial : ℝ) * 4 ^ S * (1 + C j) ^ S
  set Pj : Fin m → ℕ := fun j => S * (P j + 1)
  have hKj : ∀ j, 0 ≤ Kj j := fun j => by simp only [Kj]; have := hC j; positivity
  refine ⟨∑ j, Kj j, ∑ j, Pj j, Finset.sum_nonneg fun j _ => hKj j, ?_⟩
  have hall : ∀ j : Fin m, Tail (startOf V) (fun q u => j₀ ≤ j →
      JetsAt S (∑ j, Kj j) (∑ j, Pj j) (fun t => Real.exp (pathLog V q j t)) u) := by
    intro j
    by_cases hj : j₀ ≤ j
    · refine ((ht j hj).and ((hg j hj).exp_le.and
        (Tail.start_ge (tendsto_startOf V) 0))).mono fun q u _ ⟨hjt, he, hu⟩ _ => ?_
      have h1 : 1 ≤ pathLog V q j u := (Real.one_le_exp hu.le).trans he
      have hexp := hjt.exp h1 (pathLog_smooth V q j) (hC j)
      refine hexp.mono ?_ ?_ (Real.one_le_exp (by linarith))
      · exact Finset.single_le_sum (f := Kj) (fun i _ => hKj i) (Finset.mem_univ j)
      · exact Finset.single_le_sum (f := Pj) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  exact (Tail.all hall).mono fun q u _ h j hj => h j hj

/-- The pointwise affine hypotheses hold uniformly. -/
theorem affineHyp_tail {c : Fin m → ℝ} {j₀ : Fin m} (hbefore : ∀ j, j < j₀ → c j = 0)
    (hpos : 0 < c j₀) (hg : ∀ j, j₀ ≤ j → Good V S j) {β : ℕ → ℝ → ℝ} {Cβ : ℝ}
    (hβv : Tail (startOf V) (fun q u => |β q u| ≤ Cβ))
    (hβd : Tail (startOf V) (fun q u => |deriv (β q) u| ≤ Cβ)) :
    Tail (startOf V) (fun q u => AffineHyp c (logs V q) (β q) j₀ u) := by
  have hr := affRatio_pos hpos
  have hr1 := affRatio_le_one hpos
  set M := -Real.log (affRatio c j₀)
  have hsmall : ∀ j : Fin m, Tail (startOf V) (fun q u => j₀ < j →
      Real.exp (pathLog V q j u) ≤ affRatio c j₀ * Real.exp (pathLog V q j₀ u)) := by
    intro j
    by_cases hj : j₀ < j
    · refine ((hg j₀ le_rfl).gap_large j hj M).mono fun q u _ hM _ => ?_
      simp only [gapFun] at hM
      calc Real.exp (pathLog V q j u) ≤ Real.exp (pathLog V q j₀ u + Real.log (affRatio c j₀)) :=
            Real.exp_le_exp.2 (by simp only [M] at hM; linarith)
        _ = affRatio c j₀ * Real.exp (pathLog V q j₀ u) := by
            rw [Real.exp_add, Real.exp_log hr]; ring
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hrate : ∀ j : Fin m, Tail (startOf V) (fun q u => j₀ < j →
      deriv (pathLog V q j) u ≤ deriv (pathLog V q j₀) u) := by
    intro j
    by_cases hj : j₀ < j
    · exact (rate_le_of_le hj.le (hg j₀ le_rfl)).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hnn : ∀ j : Fin m, Tail (startOf V) (fun q u => j₀ ≤ j → 0 ≤ deriv (pathLog V q j) u) := by
    intro j
    by_cases hj : j₀ ≤ j
    · refine ((hg j hj).growth.and (hg j hj).exp_le).mono fun q u _ ⟨h1, h2⟩ _ => ?_
      simp only at h1
      have := Real.exp_pos u; linarith
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  have hlead := hg j₀ le_rfl
  set T := Real.log (8 * (|Cβ| + 1) / c j₀ + 1)
  have hZ : Tail (startOf V) (fun q u =>
      8 * (|Cβ| + 1) / c j₀ ≤ Real.exp (pathLog V q j₀ u) ∧ 1 ≤ deriv (pathLog V q j₀) u) := by
    refine ((hlead.exp_le.and hlead.growth).and
      (Tail.start_ge (tendsto_startOf V) (max T 1))).mono fun q u _ ⟨⟨he, hgr⟩, hu⟩ => ?_
    simp only at hgr
    have hu1 : u ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
    constructor
    · have h1 : T ≤ pathLog V q j₀ u := by
        have := le_max_left T 1; linarith
      calc 8 * (|Cβ| + 1) / c j₀ ≤ 8 * (|Cβ| + 1) / c j₀ + 1 := by linarith
        _ = Real.exp T := (Real.exp_log (by positivity)).symm
        _ ≤ _ := Real.exp_le_exp.2 h1
    · have h2 : 2 ≤ Real.exp u := by
        have := Real.add_one_le_exp u; have := le_max_right T 1; linarith
      linarith
  refine ((((Tail.all hsmall).and (Tail.all hrate)).and (Tail.all hnn)).and
    ((hβv.and hβd).and hZ)).mono fun q u _ ⟨⟨⟨hs, hrt⟩, hn⟩, ⟨hv, hd⟩, hZ1, hd1⟩ => ?_
  have hZpos := Real.exp_pos (pathLog V q j₀ u)
  have hbig : |Cβ| ≤ c j₀ / 8 * Real.exp (pathLog V q j₀ u) := by
    rw [div_le_iff₀ hpos] at hZ1
    nlinarith
  refine ⟨hbefore, hpos, fun j hj => hs j hj, fun j hj => hrt j hj, fun j hj => hn j hj, ?_, ?_⟩
  · exact hv.trans ((le_abs_self _).trans hbig)
  · refine hd.trans ((le_abs_self _).trans (hbig.trans ?_))
    have h0 : 0 ≤ c j₀ / 8 * Real.exp (pathLog V q j₀ u) := by positivity
    calc c j₀ / 8 * Real.exp (pathLog V q j₀ u)
        = c j₀ / 8 * Real.exp (pathLog V q j₀ u) * 1 := (mul_one _).symm
      _ ≤ c j₀ / 8 * Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u :=
          mul_le_mul_of_nonneg_left hd1 h0
      _ = _ := by simp only [logs]; ring

/-- Uniform estimates for an affine exponential sum of the varied logarithms. -/
theorem affine_estimates {c : Fin m → ℝ} {j₀ : Fin m} (hbefore : ∀ j, j < j₀ → c j = 0)
    (hpos : 0 < c j₀) (hg : ∀ j, j₀ ≤ j → Good V S j) {β : ℕ → ℝ → ℝ} (hβs : ∀ q, Smooth (β q))
    {Cβ : ℝ} (hCβ : 0 ≤ Cβ)
    (hβ : Tail (startOf V) (fun q u => ∀ r, r ≤ S + 1 → |iteratedDeriv r (β q) u| ≤ Cβ))
    {E : ℕ → ℝ → ℝ} (hE : ∀ q u, startOf V q < u → E q u = affSum c (logs V q) (β q) u) :
    Tail (startOf V) (fun q u =>
      3 / 4 * c j₀ * Real.exp (pathLog V q j₀ u) ≤ E q u ∧
      E q u ≤ 2 * coeffMass c * Real.exp (pathLog V q j₀ u) ∧
      3 / 4 * c j₀ * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u) ≤ deriv (E q) u ∧
      deriv (E q) u ≤ 2 * coeffMass c * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u)) ∧
    UJets V S E ∧ Tail (startOf V) (fun q u => Real.exp u ≤ E q u) ∧ UGrowth V E := by
  have hβv : Tail (startOf V) (fun q u => |β q u| ≤ Cβ) :=
    hβ.mono fun q u _ h => by simpa using h 0 (Nat.zero_le _)
  have hβd : Tail (startOf V) (fun q u => |deriv (β q) u| ≤ Cβ) :=
    hβ.mono fun q u _ h => by simpa [iteratedDeriv_one] using h 1 (by omega)
  have hhyp := affineHyp_tail (V := V) hbefore hpos hg hβv hβd
  have hsm : ∀ q, Smooth (affSum c (logs V q) (β q)) := fun q =>
    affSum_smooth (fun j => logs_smooth q j) (hβs q)
  have hbounds : Tail (startOf V) (fun q u =>
      3 / 4 * c j₀ * Real.exp (pathLog V q j₀ u) ≤ E q u ∧
      E q u ≤ 2 * coeffMass c * Real.exp (pathLog V q j₀ u) ∧
      3 / 4 * c j₀ * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u) ≤ deriv (E q) u ∧
      deriv (E q) u ≤ 2 * coeffMass c *
        (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u)) := by
    refine hhyp.mono fun q u hu h => ?_
    have hv := affSum_bounds h
    have hd := affSum_deriv_bounds (fun j => logs_smooth q j) (hβs q) h
    rw [hE q u hu, deriv_eq_of_eqOn (hE q) hu]
    exact ⟨hv.1, hv.2, hd.1, hd.2⟩
  have hlead := hg j₀ le_rfl
  have hM : c j₀ ≤ coeffMass c := by
    have := abs_le_coeffMass c j₀; rwa [abs_of_pos hpos] at this
  -- large leading scale
  have hZbig : ∀ R : ℝ, Tail (startOf V) (fun q u => R ≤ pathLog V q j₀ u) := by
    intro R
    refine (hlead.exp_le.and (Tail.start_ge (tendsto_startOf V) R)).mono fun q u _ ⟨he, hu⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  have hexp_le : Tail (startOf V) (fun q u => Real.exp u ≤ E q u) := by
    refine ((hbounds.and hlead.exp_le).and (hZbig (8 / (3 * c j₀)))).mono
      fun q u _ ⟨⟨⟨h1, _⟩, he⟩, hR⟩ => ?_
    set f := pathLog V q j₀ u
    have hf0 : 0 ≤ f := le_trans (by positivity) hR
    have hq := Real.quadratic_le_exp_of_nonneg hf0
    have hcf : 1 ≤ 3 * c j₀ / 8 * f := by
      have := mul_le_mul_of_nonneg_left hR (show 0 ≤ 3 * c j₀ / 8 by positivity)
      rwa [show 3 * c j₀ / 8 * (8 / (3 * c j₀)) = 1 by field_simp] at this
    have : f ≤ 3 / 4 * c j₀ * Real.exp f := by
      calc f = 1 * f := (one_mul f).symm
        _ ≤ (3 * c j₀ / 8 * f) * f := mul_le_mul_of_nonneg_right hcf hf0
        _ = 3 / 4 * c j₀ * (f ^ 2 / 2) := by ring
        _ ≤ 3 / 4 * c j₀ * Real.exp f :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hgrowth : UGrowth V E := by
    refine ((hbounds.and hlead.growth).and (hlead.exp_le.and
      (Tail.start_ge (tendsto_startOf V) (8 * coeffMass c / (3 * c j₀) + 1)))).mono
      fun q u _ ⟨⟨⟨_, h2, h3, _⟩, hgr⟩, he, hu⟩ => ?_
    simp only at hgr ⊢
    have hZ := Real.exp_pos (pathLog V q j₀ u)
    have hΛ : 4 * coeffMass c / (3 * c j₀) ≤ deriv (pathLog V q j₀) u := by
      have : 8 * coeffMass c / (3 * c j₀) ≤ Real.exp u := by
        have := Real.add_one_le_exp u; linarith
      have : 0 ≤ coeffMass c := coeffMass_nonneg c
      have : 4 * coeffMass c / (3 * c j₀) = (8 * coeffMass c / (3 * c j₀)) / 2 := by ring
      linarith
    have : coeffMass c ≤ 3 / 4 * c j₀ * deriv (pathLog V q j₀) u := by
      rw [div_le_iff₀ (by positivity)] at hΛ; nlinarith
    have : coeffMass c * Real.exp (pathLog V q j₀ u) ≤
        3 / 4 * c j₀ * (Real.exp (pathLog V q j₀ u) * deriv (pathLog V q j₀) u) := by
      nlinarith
    linarith
  -- jets
  obtain ⟨K, P, hK, hjK⟩ := uniform_exp_jets hg
  set lam := min (3 / 4 * c j₀) 1 with hlam
  have hlam0 : 0 < lam := lt_min (by positivity) one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  have hjets : UJets V S E := by
    refine ⟨(coeffMass c * K + Cβ) / lam * 2 ^ P, P, by
      have := coeffMass_nonneg c; positivity, ?_⟩
    have T3 : Tail (startOf V) (fun q u => ∀ j : Fin m, j₀ ≤ j →
        pathLog V q j u ≤ pathLog V q j₀ u ∧ Real.exp u ≤ pathLog V q j u) := by
      refine Tail.all (fun j => ?_)
      by_cases hj : j₀ ≤ j
      · exact ((value_le_of_le hj hlead).and (hg j hj).exp_le).mono fun _ _ _ h _ => h
      · exact Tail.of_forall fun _ _ _ h' => absurd h' hj
    refine (((hjK.and hβ).and (hbounds.and (hZbig (Real.log (1 / lam ^ 2) + 1)))).and T3).mono
      fun q u hu ⟨⟨⟨hjq, hβq⟩, ⟨hb1, _⟩, hR⟩, hvals⟩ => ?_
    have hle : ∀ j, j₀ ≤ j → pathLog V q j u ≤ pathLog V q j₀ u := fun j hj => (hvals j hj).1
    have hnn : ∀ j, j₀ ≤ j → 0 ≤ pathLog V q j u := fun j hj =>
      le_trans (Real.exp_pos u).le (hvals j hj).2
    have hraw := affSum_jets (fun j => logs_smooth q j) (hβs q) hbefore hK hCβ hjq hle hnn
      (fun r _ hr => hβq r (by omega))
    have hZ1 : 1 ≤ Real.exp (pathLog V q j₀ u) := Real.one_le_exp (hnn j₀ le_rfl)
    have hEge : 1 / lam ≤ E q u := by
      have h1 : 1 / lam ^ 2 ≤ Real.exp (pathLog V q j₀ u) := by
        calc 1 / lam ^ 2 = Real.exp (Real.log (1 / lam ^ 2)) := (Real.exp_log (by positivity)).symm
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have h2 : lam * Real.exp (pathLog V q j₀ u) ≤ E q u :=
        le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) hb1
      have h3 : lam * (1 / lam ^ 2) = 1 / lam := by field_simp
      nlinarith
    have hconv := jetsAt_of_le_mul (g := affSum c (logs V q) (β q)) hlam0 hlam1
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le)
        (by rw [← hE q u hu]; exact hb1)) hZ1 (by rw [← hE q u hu]; exact hEge)
      (by have := coeffMass_nonneg c; positivity) hraw
    exact JetsAt.congr (hE q) hu hconv
  exact ⟨hbounds, hjets, hexp_le, hgrowth⟩

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
