import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Transport
import Hilbert16.Preparation.Isolation
import Hilbert16.Preparation.Statements
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
noncomputable section

namespace Hilbert16.Graphs

open Set
open scoped Topology

/-- The independent derivative words of analytic functions are analytic. -/
theorem independentJet_analyticOnNhd {n : ℕ} {U : Set (Hilbert16.Blueprint.Space n)}
    (hU : IsOpen U) (word : List (Fin n)) (f : Hilbert16.Blueprint.Space n → ℝ)
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (Hilbert16.Blueprint.independentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      dsimp [Hilbert16.Blueprint.independentJet]
      have hderiv : AnalyticOnNhd ℝ
          (fun x => fderiv ℝ (Hilbert16.Blueprint.independentJet rest f) x) U :=
        ih.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp_analyticOnNhd hderiv

/-- Projection to the original block of a finite tuple. -/
def firstBlockCLM (n q : ℕ) :
    Hilbert16.Blueprint.Space (n + q) →L[ℝ] Hilbert16.Blueprint.Space n :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd q i)

/-- Projection to the adjoined block of a finite tuple. -/
def lastBlockCLM (n q : ℕ) :
    Hilbert16.Blueprint.Space (n + q) →L[ℝ] Hilbert16.Blueprint.Space q :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j)

end Hilbert16.Graphs

namespace Hilbert16.Blueprint.Packages

open Set
open scoped Topology

theorem finite_jet_graphs_proof (n q : ℕ) (U : Set (Space n)) (hU : IsOpen U)
    (f : Fin q → Space n → ℝ) (hf : ∀ j, AnalyticOnNhd ℝ (f j) U)
    (words : Fin q → List (Fin n)) :
    ∃ G : RegularGraph n q, G.base = U ∧
      ∀ x ∈ U, G.branch x = fun j => independentJet (words j) (f j) x := by
  let jets : Space n → Space q := fun x j => independentJet (words j) (f j) x
  have hjets : AnalyticOnNhd ℝ jets U := by
    apply AnalyticOnNhd.pi
    intro j
    exact Hilbert16.Graphs.independentJet_analyticOnNhd hU (words j) (f j) (hf j)
  let first : Space (n + q) →L[ℝ] Space n := Hilbert16.Graphs.firstBlockCLM n q
  let last : Space (n + q) →L[ℝ] Space q := Hilbert16.Graphs.lastBlockCLM n q
  let ambient : Set (Space (n + q)) := {z | first z ∈ U}
  let equation : Space (n + q) → Space q := fun z => last z - jets (first z)
  have hfirst (x : Space n) (y : Space q) : first (Fin.append x y) = x := by
    funext i
    simp [first, Hilbert16.Graphs.firstBlockCLM]
  have hlast (x : Space n) (y : Space q) : last (Fin.append x y) = y := by
    funext j
    simp [last, Hilbert16.Graphs.lastBlockCLM]
  have hequation_analytic : AnalyticOnNhd ℝ equation ambient := by
    apply AnalyticOnNhd.sub
    · exact last.analyticOnNhd ambient
    · exact hjets.comp (first.analyticOnNhd ambient) (by intro z hz; exact hz)
  refine ⟨⟨U, hU, jets, hjets, equation, ambient, ?_, hequation_analytic, ?_, ?_, ?_⟩,
    rfl, ?_⟩
  · exact IsOpen.preimage first.continuous hU
  · intro x hx
    refine ⟨?_, ?_⟩
    · change first (Fin.append x (jets x)) ∈ U
      rw [hfirst]
      exact hx
    · simp [equation, hfirst, hlast]
  · intro x hx
    have hrestrict : (fun y => equation (Fin.append x y)) = fun y => y - jets x := by
      funext y
      simp [equation, hfirst, hlast]
    have hidderiv : fderiv ℝ (fun y : Space q => y - jets x) (jets x) =
        ContinuousLinearMap.id ℝ (Space q) := by
      have h := hasFDerivAt_sub_const (𝕜 := ℝ) (x := jets x) (jets x)
      exact h.fderiv
    rw [hrestrict, hidderiv]
    change Function.Bijective (fun y : Space q => y)
    exact Function.bijective_id
  · intro x hx y hy hzero
    have hval : y - jets x = 0 := by
      simpa [equation, hfirst, hlast] using hzero
    exact sub_eq_zero.mp hval
  · intro x hx
    rfl

#print axioms Hilbert16.Blueprint.Packages.finite_jet_graphs_proof

end Hilbert16.Blueprint.Packages
