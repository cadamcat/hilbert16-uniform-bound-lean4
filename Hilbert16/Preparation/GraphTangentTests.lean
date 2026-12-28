import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.Deriv.Shift
import Hilbert16.Preparation.AnalyticSlices
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCells
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableZeroExtension
import Hilbert16.Preparation.DerivativeDefinabilityStatement
import Hilbert16.Preparation.GraphTangentSigns
import Hilbert16.Preparation.Statements
/-!
# Global tangent tests for analytic graphs

A definable extension of a graph function supplies a global scalar
test for tangency. On each open scalar slice its directional derivative
agrees with the ordinary derivative of the original graph function.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology

/-- Moving the last coordinate is translation along its coordinate vector. -/
theorem snoc_add_lastCoordinate {k : ℕ} (p : Space k) (t s : ℝ) :
    Fin.snoc p (t + s) =
      Fin.snoc p t + s • Pi.single (Fin.last k) (1 : ℝ) := by
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp

/-- The initial coordinates of an appended plane point retain its first coordinate. -/
theorem init_append_plane {k : ℕ} (p : Space k) (z : Space 2) :
    Fin.init (n := k + 1) (α := fun _ => ℝ) (Fin.append (m := k) (n := 2) p z) =
      Fin.snoc (n := k) (α := fun _ => ℝ) p (z 0) := by
  have hs : Fin.append (m := k) (n := 2) p z =
      Fin.snoc (n := k + 1) (α := fun _ => ℝ)
        (Fin.append (m := k) (n := 1) p (Fin.init (n := 1) (α := fun _ => ℝ) z))
        (z (Fin.last 1)) := by
    rw [← Fin.append_snoc, Fin.snoc_init_self]
  rw [hs, Fin.init_snoc]
  exact Fin.append_right_eq_snoc p (Fin.init (n := 1) (α := fun _ => ℝ) z)

/-- Agreement on an open scalar slice identifies its derivative with a global extension's. -/
theorem deriv_lastCoordinate_eq {k : ℕ} {B : Set (Space (k + 1))}
    {f g : Space (k + 1) → ℝ} (hgf : ∀ x ∈ B, g x = f x)
    (p : Space k) (hBo : IsOpen {y : Space 1 | Fin.append p y ∈ B})
    (t : ℝ) (ht : Fin.snoc p t ∈ B) :
    deriv (fun s : ℝ => g (Fin.snoc p t + s • Pi.single (Fin.last k) 1)) 0 =
      deriv (fun r : ℝ => f (Fin.snoc p r)) t := by
  have hIo : IsOpen {r : ℝ | Fin.snoc p r ∈ B} := by
    convert hBo.preimage (continuous_pi (fun _ : Fin 1 => continuous_id)) using 1
    ext r
    simp only [mem_preimage, mem_ofPred_eq, Fin.append_right_eq_snoc, id_eq]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, Fin.snoc p (t + s) ∈ B := by
    have hcont : Continuous (fun s : ℝ => t + s) := continuous_const.add continuous_id
    exact (hIo.preimage hcont).mem_nhds (by simpa only [mem_preimage, mem_ofPred_eq,
      add_zero] using ht)
  have heq : (fun s : ℝ => g (Fin.snoc p t + s • Pi.single (Fin.last k) 1))
      =ᶠ[𝓝 0] (fun s : ℝ => f (Fin.snoc p (t + s))) := by
    filter_upwards [hnear] with s hs
    rw [← snoc_add_lastCoordinate]
    exact hgf _ hs
  rw [heq.deriv_eq]
  simpa only [add_zero] using
    (deriv_comp_const_add (fun r : ℝ => f (Fin.snoc p r)) t 0)

/-- A global definable graph test controls tangent signs on every open scalar graph slice. -/
theorem IsAnalyticCell.exists_graph_tangent_test
    {k : ℕ} {B : Set (Space (k + 1))} (hB : IsAnalyticCell B)
    (f : Space (k + 1) → ℝ) (hf : GloballySubanalyticOn B f)
    (ha : AnalyticOn ℝ f B) (hderiv : DefinableDirectionalDerivatives)
    (V : Space (k + 2) → Space 2)
    (hV : ∀ i, GloballySubanalyticOn univ (fun z => V z i)) :
    ∃ T : Space (k + 2) → ℝ, GloballySubanalyticOn univ T ∧
      ∀ (p : Space k) (I : Set ℝ) (γ : ℝ → Space 2),
        IsRegularAnalyticArc I γ →
        IsOpen {y : Space 1 | Fin.append p y ∈ B} →
        (∀ t ∈ I, Fin.snoc p (γ t 0) ∈ B ∧
          γ t 1 = f (Fin.snoc p (γ t 0))) →
        HasConstantSign (fun t => T (Fin.append p (γ t))) I →
        HasConstantSign (fun t =>
          V (Fin.append p (γ t)) 0 * deriv γ t 1 -
            V (Fin.append p (γ t)) 1 * deriv γ t 0) I := by
  obtain ⟨g, hg, hgf, _⟩ :=
    definable_zero_extension_proof (k + 1) B f hB.globallySubanalytic hf
  let D : Space (k + 1) → ℝ :=
    fun x => deriv (fun s : ℝ => g (x + s • Pi.single (Fin.last k) 1)) 0
  have hD : GloballySubanalyticOn univ D := hderiv (k + 1) g hg _
  have hDi : GloballySubanalyticOn univ
      (fun z : Space (k + 2) => D (Fin.init (n := k + 1) (α := fun _ => ℝ) z)) := by
    change GloballySubanalyticOn univ
      (fun z : Space (k + 2) => D (fun j : Fin (k + 1) => z j.castSucc))
    simpa only [mem_univ, ofPred_true] using
      hD.coordinatePreimage (m := k + 2) Fin.castSucc
  let H : Fin 3 → Space (k + 2) → ℝ :=
    ![fun z => V z 0, fun z => D (Fin.init (n := k + 1) z),
    fun z => V z 1]
  have hH (i : Fin 3) : GloballySubanalyticOn univ (H i) := by
    fin_cases i
    · exact hV 0
    · exact hDi
    · exact hV 1
  let T : Space (k + 2) → ℝ :=
    fun z => V z 0 * D (Fin.init (n := k + 1) z) - V z 1
  have hT : GloballySubanalyticOn univ T := by
    apply (GloballySubanalyticOn.polynomialCombination GloballySubanalytic.univ H hH
        (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) -
          MvPolynomial.X (2 : Fin 3))).congr
    intro z _
    change MvPolynomial.eval (fun i => H i z)
      (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X (1 : Fin 3) -
        MvPolynomial.X (2 : Fin 3)) = T z
    rw [MvPolynomial.eval_sub, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      MvPolynomial.eval_X, MvPolynomial.eval_X]
    rfl
  refine ⟨T, hT, ?_⟩
  intro p I γ hγ hBo hgraph htest
  let φ : ℝ → ℝ := fun r => f (Fin.snoc p r)
  have haslice : AnalyticOnNhd ℝ (fun y : Space 1 => f (Fin.append p y))
      {y : Space 1 | Fin.append p y ∈ B} :=
    hBo.analyticOn_iff_analyticOnNhd.mp
      (AnalyticOn.fixedParameters (k := k) (n := 1) ha p)
  have hφ : AnalyticOnNhd ℝ φ ((fun t => γ t 0) '' I) := by
    rintro r ⟨t, ht, rfl⟩
    have hmem : Fin.append p (fun _ : Fin 1 => γ t 0) ∈ B := by
      simpa only [Fin.append_right_eq_snoc] using (hgraph t ht).1
    have hu : AnalyticAt ℝ (fun r : ℝ => (fun _ : Fin 1 => r)) (γ t 0) :=
      analyticAt_pi_iff.mpr (fun _ => analyticAt_id)
    simpa only [Function.comp_def, Fin.append_right_eq_snoc, φ] using
      (haslice _ hmem).comp hu
  apply hγ.hasConstantSign_tangent_of_graph φ hφ (fun t ht => (hgraph t ht).2)
    (fun z => V (Fin.append p z))
  have heq (t : ℝ) (ht : t ∈ I) :
      T (Fin.append p (γ t)) =
        V (Fin.append p (γ t)) 0 * deriv φ (γ t 0) - V (Fin.append p (γ t)) 1 := by
    dsimp only [T]
    rw [init_append_plane]
    have hd := deriv_lastCoordinate_eq hgf p hBo (γ t 0) (hgraph t ht).1
    change D (Fin.snoc p (γ t 0)) = deriv φ (γ t 0) at hd
    rw [hd]
  rcases htest with hneg | hzero | hpos
  · left
    intro t ht
    exact lt_of_eq_of_lt (heq t ht).symm (hneg t ht)
  · right; left
    intro t ht
    exact (heq t ht).symm.trans (hzero t ht)
  · right; right
    intro t ht
    exact lt_of_lt_of_eq (hpos t ht) (heq t ht)

end Hilbert16.Preparation
