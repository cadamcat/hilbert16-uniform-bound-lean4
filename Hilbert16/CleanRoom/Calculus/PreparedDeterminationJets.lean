import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ComparisonPrimitivePath
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
/-! # Real jets of an actual holomorphic flag determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- On its chosen domain a determination with holomorphic backgrounds
has holomorphic logarithms, by the actual triangular rule and the
retained free path. Source: `02-flags.tex:338–364,389–404,508–518`. -/
theorem BandDetermination.analytic_logs_of_background (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    (i : Fin m) : AnalyticOnNhd ℂ (D.logarithm i) D.domain := by
  intro z hz
  suffices all : ∀ distance (i : Fin m), m - i.val = distance → AnalyticAt ℂ (D.logarithm i) z from
    all _ i rfl
  have onDomain : ∀ᶠ w in 𝓝 z, w ∈ D.domain := D.domain_open.mem_nhds hz
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro i hi
    by_cases free : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := free
      have analytic : AnalyticAt ℂ (fun w => P.freeLog w l) z :=
        ((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
          (P.freeLog_analytic z (retained hz))
      exact analytic.congr (onDomain.mono fun w hw => (D.free_identity w hw l).symm)
    · have terms (j : Fin m) :
          AnalyticAt ℂ (fun w => (F.coefficient i j : ℂ) * Complex.exp (D.logarithm j w)) z := by
        by_cases later : i < j
        · have smaller : m - j.val < distance := by
            have := Fin.lt_def.mp later
            have := j.isLt
            omega
          exact analyticAt_const.mul (earlier _ smaller j rfl).cexp'
        · rw [F.triangular i j (le_of_not_gt later)]
          simpa only [Complex.ofReal_zero, zero_mul] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
      have formula := (Finset.analyticAt_fun_sum Finset.univ (fun j _ => terms j)).add (background i z hz)
      exact formula.congr (onDomain.mono fun w hw => (D.dependency_identity w hw i free).symm)

/-- With its prescribed real background values, the determination
equals its actual real reference at the same column. Source:
`02-flags.tex:338–364,389–399`. -/
theorem BandDetermination.logarithm_ofReal (D : BandDetermination P) {u : ℝ}
    (started : P.start < u) (hit : (u : ℂ) ∈ D.domain)
    (background : ∀ i, D.background u i = (P.referenceBackground u i : ℂ))
    (i : Fin m) : D.logarithm i u = (P.referenceLog i u : ℂ) := by
  suffices all : ∀ distance (i : Fin m), m - i.val = distance →
      D.logarithm i u = (P.referenceLog i u : ℂ) from
    all _ i rfl
  intro distance
  induction distance using Nat.strong_induction_on with
  | h distance earlier =>
    intro i hi
    by_cases free : i ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := free
      rw [D.free_identity _ hit l]
      apply Complex.ext
      · simpa only [Complex.ofReal_re] using (P.free_agreement l u started).symm
      · simpa only [Complex.ofReal_im] using P.freeLog_real u started l
    · rw [D.dependency_identity _ hit i free, P.dependent_agreement i u started free,
        Complex.ofReal_add, Complex.ofReal_sum, background i]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      by_cases later : i < j
      · have smaller : m - j.val < distance := by
          have := Fin.lt_def.mp later
          have := j.isLt
          omega
        rw [earlier _ smaller j rfl]
      · simp only [F.triangular i j (le_of_not_gt later), Complex.ofReal_zero, zero_mul]

/-- At an actual old real column, the holomorphic logarithm supplies
the real jet of the chosen reference. Source:
`02-flags.tex:352–365,389–407,532–552`. -/
theorem BandDetermination.referenceJet_eq_iteratedDeriv (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    {u : ℝ} (started : P.start < u) (hit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (i : Fin m) (r : ℕ) :
    realJet r (fun t => (P.referenceLog i t : ℂ)) u = iteratedDeriv r (D.logarithm i) (u : ℂ) := by
  have within : ∀ᶠ t : ℝ in 𝓝 u, (t : ℂ) ∈ D.domain :=
    Complex.continuous_ofReal.continuousAt.eventually (D.domain_open.mem_nhds hit)
  have germ : (fun t : ℝ => (P.referenceLog i t : ℂ)) =ᶠ[𝓝 u] (fun t : ℝ => D.logarithm i t) := by
    filter_upwards [Ioi_mem_nhds started, within, realBackground] with t past ht same
    exact (BandDetermination.logarithm_ofReal D past ht same i).symm
  have line := holomorphicLine_realJet D.domain_open (BandDetermination.analytic_logs_of_background D retained background i)
    u 1 0 r (by simpa only [mul_one, zero_add] using hit)
  have jet : realJet r (fun t : ℝ => (P.referenceLog i t : ℂ)) u =
      realJet r (fun t : ℝ => D.logarithm i t) u := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using germ.iteratedDeriv_eq r
  exact jet.trans (by simpa only [mul_one, zero_add, one_pow, one_mul] using line)

#print axioms BandDetermination.analytic_logs_of_background
#print axioms BandDetermination.logarithm_ofReal
#print axioms BandDetermination.referenceJet_eq_iteratedDeriv

end Hilbert16.CleanRoom
