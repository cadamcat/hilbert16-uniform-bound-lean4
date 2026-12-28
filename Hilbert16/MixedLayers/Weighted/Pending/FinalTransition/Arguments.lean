import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Scalar
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.ShiftPerturb
import Hilbert16.MixedLayers.Weighted.Pending.LaterTransition.SameStage
import Hilbert16.OneRateLayers.FlagPresentation
/-! # Small surviving arguments after perturbation -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem firstIndex_eq_find {q : ℕ} {ν : Space q}
    (h : ∃ l : ℕ, ∃ hl : l < q, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

theorem zero_before_first {q : ℕ} {ν : Space q} {l : ℕ}
    (hl : l < q) (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < q, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [firstIndex_eq_find hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

theorem mass_row {E : FlagChartExtension D} (P : FlagPresentation E) (s : Fin P.count) :
    ∑ l, |P.exponent s l| ≤ ∑ t, ∑ l, |P.exponent t l| :=
  Finset.single_le_sum (f := fun t => ∑ l, |P.exponent t l|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)

/-- A lower bound on the real exponent at the centre remains sufficient on a small motion ball. -/
theorem argument_perturb {E : FlagChartExtension D} (P : FlagPresentation E)
    (j : ℕ) (x y : ComplexSpace (n + k)) (Kf rho logTerm : ℝ)
    (hKf : 0 ≤ Kf) (hrho : 0 ≤ rho)
    (hlog : Kf * Real.exp (-logTerm) ≤ rho / 4)
    (hfac : ∀ s, ‖P.factor s (complexOrdinaryPart y)‖ ≤ Kf)
    (hmove : ∀ l : Fin m, j ≤ l.val → ‖flagScales E y l - flagScales E x l‖ ≤ rho)
    (hcenter : ∀ s, j ≤ flagFirstIndex (P.exponent s) →
      (∑ t, ∑ l, |P.exponent t l|) * rho + logTerm ≤
        ∑ l, P.exponent s l * (flagScales E x l).re) :
    ∀ s, j ≤ flagFirstIndex (P.exponent s) → ‖P.argument s y‖ ≤ rho / 4 := by
  intro s hs
  have hpert := real_perturb j (∑ t, ∑ l, |P.exponent t l|) rho (P.exponent s)
    (flagScales E x) (flagScales E y) (mass_row P s) hrho
    (fun l hl => zero_before_first l.isLt (lt_of_lt_of_le hl hs)) hmove
  have hsplit : (∑ l, P.exponent s l *
      ((flagScales E y l).re - (flagScales E x l).re)) =
      (∑ l, P.exponent s l * (flagScales E y l).re) -
      (∑ l, P.exponent s l * (flagScales E x l).re) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hsplit] at hpert
  apply sameStage_argument_small_of_real P s y Kf (rho / 4) logTerm hKf hlog (hfac s)
  linarith [(abs_le.mp hpert).1, hcenter s hs]

theorem ordinary_sub_le (x y : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  exact norm_le_pi_norm (x - y) (Fin.castAdd k i)

end Hilbert16.MixedLayers.FinalTransitionProof
