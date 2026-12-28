import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FamilyTransition
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TermTransitionEarly
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The transition of a finite family of prefactor terms with early perturbations -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
/-- Regrouping a difference of a weighted sum and a weighted double sum over a common index set. -/
private lemma family_regroup_sum_early {ι κ : Type*} (S : Finset ι) (T : Finset κ) (o A : ι → ℂ)
    (w : κ → ℂ) (B : κ → ι → ℂ) :
    (∑ e ∈ S, o e * A e) - ∑ c ∈ T, w c * ∑ e ∈ S, o e * B c e =
      ∑ e ∈ S, o e * (A e - ∑ c ∈ T, w c * B c e) := by
  have h1 : ∑ c ∈ T, w c * ∑ e ∈ S, o e * B c e = ∑ e ∈ S, o e * ∑ c ∈ T, w c * B c e := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

/-- A finite sum of exponentials `exp (-(r p) Z)` with `cut ≤ r p` and `0 ≤ Re Z` is at most
the cardinality times `exp (-cut Re Z)`. -/
private lemma dropped_exp_sum_le_early {κ : Type*} (s : Finset κ) (r : κ → ℝ) (cut : ℝ) (Z : ℂ)
    (hZ : 0 ≤ Z.re) (hr : ∀ p ∈ s, cut ≤ r p) :
    ∑ p ∈ s, ‖Complex.exp (-((r p : ℝ) : ℂ) * Z)‖ ≤ (s.card : ℝ) * Real.exp (-(cut * Z.re)) := by
  have h : ∀ p ∈ s, ‖Complex.exp (-((r p : ℝ) : ℂ) * Z)‖ ≤ Real.exp (-(cut * Z.re)) := by
    intro p hp
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : (-((r p : ℝ) : ℂ) * Z).re = -(r p * Z.re) := by
      simp [Complex.mul_re]
    rw [hre]
    have := mul_le_mul_of_nonneg_right (hr p hp) hZ
    linarith
  calc ∑ p ∈ s, ‖Complex.exp (-((r p : ℝ) : ℂ) * Z)‖
      ≤ ∑ _p ∈ s, Real.exp (-(cut * Z.re)) := Finset.sum_le_sum h
    _ = (s.card : ℝ) * Real.exp (-(cut * Z.re)) := by
      rw [Finset.sum_const, nsmul_eq_mul]

/-- `paramExtract_family_transition` (`FamilyTransition.lean`) with the kernels bounded only on the perturbations
of the arguments early at band `j + 1`, and with the explicit constant `1 + (4/3)^count`.

Proof sketch: as in the proof of `paramExtract_family_transition` (helper proof in `FamilyTransition.lean`) with
`paramExtract_term_transition_early` (`TermTransitionEarly.lean`) in place of `paramExtract_term_transition`
(no choice of constants). Source: `07-regular.tex:478–509`; `06-additive.tex:1366–1434`. -/
theorem paramExtract_family_transition_early {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ)
    {ι : Type*} (S : Finset ι) (ν : ι → Space m) :
      ∀ (f : ι → (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (o : ι → ℂ)
        (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
        (U : ι → Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n))),
        (∀ e ∈ S, IsOpen (U e) ∧ AnalyticOnNhd ℂ (f e) (U e) ∧
          ∀ y ∈ P.room, (y.1, (qFn x, y.2)) ∈ U e) →
        ∀ (terms : Finset ℝ) (M : ι → ℝ) (ρ W : ℝ), (∀ c ∈ terms, c < cut) →
        (∀ e ∈ S, ∀ a, a < cut - ν e ⟨j, hj⟩ →
          (∃ β, P.Matches (j + 1) hj (Fin.snoc (α - restrictSpacePrefix j hj.le (ν e)) a) β) →
          a + ν e ⟨j, hj⟩ ∈ terms) →
        0 < ρ → ρ ≤ 1 → 1 ≤ W →
        (∀ e ∈ S, ∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
          (∀ t, P.Early (j + 1) t → ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
          (∀ t, ¬ P.Early (j + 1) t → y.1 t = (P.pointAt (j + 1) x).1 t) →
            y ∈ P.room ∧ ‖f e (y.1, (qFn x, y.2))‖ ≤ M e) →
        (∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4) →
        (∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) →
        0 ≤ (flagScales E x ⟨j, hj⟩).re →
        ‖(∑ e ∈ S, o e * (flagShiftFrom E j (ν e) x *
              paramExtract P (f e) qFn j hj.le (α - restrictSpacePrefix j hj.le (ν e)) x)) -
            ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales E x ⟨j, hj⟩) *
              ∑ e ∈ S, o e * (flagShiftFrom E (j + 1) (ν e) x *
                paramExtract P (f e) qFn (j + 1) hj
                  ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj (ν e)) x)‖ ≤
          ∑ e ∈ S, ‖o e‖ * ‖flagShiftFrom E (j + 1) (ν e) x‖ *
            ((1 + (4 / 3 : ℝ) ^ P.count) * M e * (W / ρ) ^ (P.matchDegree j hj.le (α - restrictSpacePrefix j hj.le (ν e)) +
                P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩) + 1) *
              ((P.droppedPairs j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)
                (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩))).card : ℝ)) *
          Real.exp (-(cut * (flagScales E x ⟨j, hj⟩).re)) := by
  intro f o qFn x U hUS terms M ρ W htermsCut htermsCover hρ hρle hW hpoly harg hshift hre
  have hWρ : 0 ≤ W / ρ := div_nonneg (by linarith) hρ.le
  rw [family_regroup_sum_early]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨hUo, hUa, hUroom⟩ := hUS e he
  have hM0 : 0 ≤ M e := le_trans (norm_nonneg _)
    (hpoly e he (P.pointAt (j + 1) x) rfl (fun t _ => by rw [sub_self, norm_zero]; exact hρ.le)
      (fun t _ => rfl)).2
  have hterm := (paramExtract_term_transition_early P hcount j hj α (ν e) cut).2 (f e) qFn x hUo hUa hUroom
    terms (M e) ρ W htermsCut (htermsCover e he) hρ hρle hW (hpoly e he) harg hshift
  have hdrop := dropped_exp_sum_le_early
    (P.droppedPairs j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)
      (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)))
    (fun p => ν e ⟨j, hj⟩ + P.nodeExponent j hj (p.1 + p.2)) cut (flagScales E x ⟨j, hj⟩) hre
    (fun p hp => (paramExtract_term_transition_early P hcount j hj α (ν e) cut).1 p hp)
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hterm (norm_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdrop ?_) (norm_nonneg _)) (norm_nonneg _)) (le_of_eq ?_)
  · exact mul_nonneg (mul_nonneg (by positivity) hM0) (pow_nonneg hWρ _)
  · ring

end Hilbert16.AdditiveA
