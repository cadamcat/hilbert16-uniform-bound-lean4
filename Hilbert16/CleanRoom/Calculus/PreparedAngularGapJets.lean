import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.PreparedNonadjacentGapBounds
/-! # The finite jet of a signed angular gap -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- At one native angular point, successive gaps bound the derivatives
of every later ordered pair. The summation uses the exact signed
difference before taking norms.
Source: `02-flags.tex:369–385,495–505,532–552`. -/
theorem BandDetermination.norm_gapJet_le_of_adjacent (D : BandDetermination P)
    {z : ℂ} (hit : z ∈ D.domain) (analytic : ∀ l, AnalyticOnNhd ℂ (D.logarithm l) D.domain)
    (band : Fin m) (r power : ℕ) {C : ℝ} (Cnonnegative : 0 ≤ C)
    (floors : ∀ i j, i < j → 1 ≤ P.referenceLog i z.re - P.referenceLog j z.re)
    (adjacent : ∀ i j, band ≤ i → j.val = i.val + 1 →
      ‖iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
        C * (P.referenceLog i z.re - P.referenceLog j z.re) *
          (1 + Real.log (P.referenceLog i z.re - P.referenceLog j z.re)) ^ power) :
    ∀ i j, band ≤ i → i < j →
      ‖iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) z‖ ≤
        C * (P.referenceLog i z.re - P.referenceLog j z.re) *
          (1 + Real.log (P.referenceLog i z.re - P.referenceLog j z.re)) ^ power := by
  let read (i j : Fin m) := if band ≤ i then
    ‖iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) z‖ else 0
  have nonnegative (i j : Fin m) : 0 ≤ read i j := by
    unfold read
    split <;> positivity
  have triangle (i j l : Fin m) (ij : i < j) (_ : j < l) : read i l ≤ read i j + read j l := by
    by_cases kept : band ≤ i
    · have kept' := kept.trans ij.le
      simp only [read, if_pos kept, if_pos kept']
      let g := fun w => D.logarithm i w - D.logarithm j w
      let h := fun w => D.logarithm j w - D.logarithm l w
      have gAnalytic : AnalyticAt ℂ g z := (analytic i z hit).sub (analytic j z hit)
      have hAnalytic : AnalyticAt ℂ h z := (analytic j z hit).sub (analytic l z hit)
      have eq : (fun w => D.logarithm i w - D.logarithm l w) = g + h := by
        funext w
        change D.logarithm i w - D.logarithm l w =
          (D.logarithm i w - D.logarithm j w) + (D.logarithm j w - D.logarithm l w)
        ring
      rw [eq, iteratedDeriv_add gAnalytic.contDiffAt hAnalytic.contDiffAt]
      exact norm_add_le _ _
    · change (if band ≤ i then _ else 0) ≤ read i j + read j l
      rw [if_neg kept]
      exact add_nonneg (nonnegative i j) (nonnegative j l)
  have short (i j : Fin m) (next : j.val = i.val + 1) :
      read i j ≤ C * (P.referenceLog i z.re - P.referenceLog j z.re) *
        (1 + Real.log (P.referenceLog i z.re - P.referenceLog j z.re)) ^ power := by
    by_cases kept : band ≤ i
    · simpa only [read, if_pos kept] using adjacent i j kept next
    · simp only [read, if_neg kept]
      have order : i < j := Fin.lt_def.mpr (by omega)
      have positive := floors i j order
      have logNonnegative := Real.log_nonneg positive
      positivity
  intro i j kept ordered
  have result := realGap_polylog_of_adjacent (fun l => P.referenceLog l z.re)
    read Cnonnegative power floors triangle short i j ordered
  simpa only [read, if_pos kept] using result

/-- The real acceleration is the second complex derivative of the
actual determination at a real column.
Source: `02-flags.tex:352–365,389–404`. -/
theorem BandDetermination.secondDeriv_eq_realAcceleration (D : BandDetermination P)
    (retained : D.domain ⊆ P.domain)
    (background : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    {u : ℝ} (started : P.start < u) (hit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (i : Fin m) :
    iteratedDeriv 2 (D.logarithm i) (u : ℂ) = (↑(deriv (P.rate i) u : ℝ) : ℂ) := by
  have first : deriv (fun v => (P.referenceLog i v : ℂ)) = fun v => (P.rate i v : ℂ) := by
    funext v
    have h : HasDerivAt (P.referenceLog i) (P.rate i v) v :=
      ((P.referenceLog_smooth i).differentiable (by simp) v).hasDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v h).deriv
  have smooth : ContDiff ℝ 2 (P.referenceLog i) := (P.referenceLog_smooth i).of_le (by simp)
  have rate : HasDerivAt (P.rate i) (deriv (P.rate i) u) u := smooth.differentiable_deriv_two u |>.hasDerivAt
  have second : deriv (fun v => (P.rate i v : ℂ)) u = (↑(deriv (P.rate i) u : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u rate).deriv
  have jet := BandDetermination.referenceJet_eq_iteratedDeriv D retained background started hit realBackground i 2
  change deriv (deriv (fun v => (P.referenceLog i v : ℂ))) u = _ at jet
  rw [first, second] at jet
  exact jet.symm

#print axioms BandDetermination.norm_gapJet_le_of_adjacent
#print axioms BandDetermination.secondDeriv_eq_realAcceleration

end Hilbert16.CleanRoom
