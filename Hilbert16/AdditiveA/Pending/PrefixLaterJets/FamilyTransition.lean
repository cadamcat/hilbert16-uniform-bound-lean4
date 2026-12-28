import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TermTransition
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The transition of a finite family of prefactor terms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Regrouping a difference of a weighted sum and a weighted double sum over a common index set. -/
private lemma family_regroup_sum {ι κ : Type*} (S : Finset ι) (T : Finset κ) (o A : ι → ℂ)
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
private lemma dropped_exp_sum_le {κ : Type*} (s : Finset κ) (r : κ → ℝ) (cut : ℝ) (Z : ℂ)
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

/-- Summing `paramExtract_term_transition` over a finite family of prefactor terms `e ∈ S` with
shifts `ν e`, ordinary factors `o e`, kernels `f e` and a common set of retained children: the
transition of `Σ_e o_e · shift_j(ν_e) · paramExtract_j` against its children is at most
`Σ_e ‖o_e‖ ‖shift_{j+1}(ν_e)‖ Cst_e M_e (W/ρ)^{N_e} · #dropped_e · exp (-cut Re Z_j)`.

Proof sketch: take `Cst e` from `paramExtract_term_transition P hcount j hj α (ν e) cut`
(`TermTransition.lean`; `Classical.choose`, nonnegative). Expand the children sum by
`Finset.mul_sum`, `Finset.sum_comm`, and write the left side as `Σ_e o_e · (term transition of e)`
(`Finset.mul_sum`, `Finset.sum_sub_distrib`, `mul_sub`, `ring_nf` termwise). Triangle inequality
(`norm_sum_le`, `norm_mul`) and the term bound of `paramExtract_term_transition` with the hypotheses for
`e`. For each dropped pair `p`, `cut ≤ ν_e j + nodeExponent (p.1 + p.2)` (first conjunct of the same lemma),
so `‖exp (-(a : ℂ) Z_j)‖ = exp (-a Re Z_j) ≤ exp (-cut Re Z_j)` (`Complex.norm_exp`, `hre : 0 ≤ Re Z_j`,
`mul_le_mul_of_nonneg_right`); sum over the dropped pairs (`Finset.sum_le_card_nsmul`).
Source: `07-regular.tex:478–509`; `06-additive.tex:1366–1434`. -/
theorem paramExtract_family_transition {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (j : ℕ) (hj : j < m) (α : Space j) (cut : ℝ)
    {ι : Type*} (S : Finset ι) (ν : ι → Space m) :
    ∃ Cst : ι → ℝ, (∀ e, 0 ≤ Cst e) ∧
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
          (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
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
            (Cst e * M e * (W / ρ) ^ (P.matchDegree j hj.le (α - restrictSpacePrefix j hj.le (ν e)) +
                P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩) + 1) *
              ((P.droppedPairs j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)
                (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩))).card : ℝ)) *
          Real.exp (-(cut * (flagScales E x ⟨j, hj⟩).re)) := by
  choose Cst hCst0 hCst using fun e : ι => (paramExtract_term_transition P hcount j hj α (ν e) cut).2
  refine ⟨Cst, hCst0, ?_⟩
  intro f o qFn x U hUS terms M ρ W htermsCut htermsCover hρ hρle hW hpoly harg hshift hre
  have hWρ : 0 ≤ W / ρ := div_nonneg (by linarith) hρ.le
  rw [family_regroup_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he => ?_)
  obtain ⟨hUo, hUa, hUroom⟩ := hUS e he
  have hM0 : 0 ≤ M e := le_trans (norm_nonneg _)
    (hpoly e he (P.pointAt (j + 1) x) rfl fun t => by rw [sub_self, norm_zero]; exact hρ.le).2
  have hterm := hCst e (f e) qFn x hUo hUa hUroom terms (M e) ρ W htermsCut (htermsCover e he)
    hρ hρle hW (hpoly e he) harg hshift
  have hdrop := dropped_exp_sum_le
    (P.droppedPairs j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)
      (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le (ν e)) (cut - ν e ⟨j, hj⟩)))
    (fun p => ν e ⟨j, hj⟩ + P.nodeExponent j hj (p.1 + p.2)) cut (flagScales E x ⟨j, hj⟩) hre
    (fun p hp => (paramExtract_term_transition P hcount j hj α (ν e) cut).1 p hp)
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left hterm (norm_nonneg _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hdrop ?_) (norm_nonneg _)) (norm_nonneg _)) (le_of_eq ?_)
  · exact mul_nonneg (mul_nonneg (hCst0 e) hM0) (pow_nonneg hWρ _)
  · ring

end Hilbert16.AdditiveA
