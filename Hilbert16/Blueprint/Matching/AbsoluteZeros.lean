import Hilbert16.Blueprint.Interfaces.AnalyticExtensionNoAccumulation
import Hilbert16.Blueprint.Interfaces.LocalAnalyticFiniteness
import Hilbert16.Blueprint.Interfaces.RegularGraphRecovery
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Preparation.Statements
/-! # Sequential resolutions of retained matching zeros -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- A bounded analytic resolution retains the original points as the first
coordinates of an exact regular graph. Its analytic equations have the same
local zero germs, with an open restriction retaining the original domain.
Source: 11-counting.tex:551–702,704–936. -/
structure AnalyticZeroGraphResolution {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  added : ℕ
  graph : RegularGraph (a + n + extra) added
  graph_admissible : ∀ q, sequence (subsequence q) ∈ graph.base
  limit : Space ((a + n + extra) + added)
  converges : Tendsto (fun q => Fin.append (sequence (subsequence q)) (graph.branch (sequence (subsequence q)))) atTop (𝓝 limit)
  equationCount : ℕ
  equation : Space ((a + n + extra) + added) → Space equationCount
  analytic : AnalyticAt ℝ equation limit
  domain : Set (Space ((a + n + extra) + added))
  domain_open : IsOpen domain
  retains : ∀ z ∈ domain, (fun j => z (Fin.castAdd added j)) ∈ G.domain
  zero_germ : ∀ q, ∃ U : Set (Space ((a + n + extra) + added)),
    IsOpen U ∧ Fin.append (sequence (subsequence q)) (graph.branch (sequence (subsequence q))) ∈ U ∧
      ∀ z ∈ U, (z ∈ domain ∧ equation z = 0) ↔
        z ∈ (fun x => Fin.append x (graph.branch x)) '' (G.zeros ∩ graph.base)

/-- Local graph recovery transfers isolation to the cleared analytic system.
No graph Jacobian or declared divisor is assumed nonzero at the limit.
Source: 11-counting.tex:669–702. -/
theorem AnalyticZeroGraphResolution.isolated {a n m extra : ℕ}
    {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
    {sequence : ℕ → Space (a + n + extra)} (R : AnalyticZeroGraphResolution G sequence)
    (q : ℕ) (h : IsIsolated G.zeros (sequence (R.subsequence q))) :
    Preparation.IsIsolatedZeroWithin R.equation R.domain
      (Fin.append (sequence (R.subsequence q)) (R.graph.branch (sequence (R.subsequence q)))) := by
  have hinter : IsIsolated (G.zeros ∩ R.graph.base) (sequence (R.subsequence q)) := by
    obtain ⟨hzero, W, hW, hxW, hiso⟩ := h
    exact ⟨⟨hzero, R.graph_admissible q⟩, W, hW, hxW, fun y hy hyW => hiso y hy.1 hyW⟩
  have hlift := (Packages.regular_graph_recovery R.graph G.zeros (sequence (R.subsequence q))
    (R.graph_admissible q)).mpr hinter
  obtain ⟨U, hU, hxU, hequiv⟩ := R.zero_germ q
  have hpoint := (hequiv _ hxU).mpr hlift.1
  obtain ⟨_, W, hW, hxW, hiso⟩ := hlift
  refine ⟨hpoint.1, hpoint.2, U ∩ W, ?_, ?_⟩
  · exact (hU.inter hW).mem_nhds ⟨hxU, hxW⟩
  · intro y hy hyD hyF
    exact hiso y ((hequiv y hy.1).mp ⟨hyD, hyF⟩) hy.2

/-- The concrete sequential alternative used after the terminal boundary
reductions and the retestable recipe elimination. It concerns every fixed
generated system, with all old parameters and new coordinates retained.
Source: 11-counting.tex:704–936. -/
def TerminalSequentialResolution {a n m : ℕ} (S : OpenSystem a n m) : Prop :=
  ∀ extra (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)),
    Function.Injective sequence → (∀ q, sequence q ∈ G.zeros) →
    Nonempty (AnalyticZeroGraphResolution G sequence) ∨
      ∃ q, ¬ IsIsolated G.zeros (sequence q)


/-- An infinite isolated zero set supplies a distinct sequence. Its resolved
analytic lift contradicts local analytic finiteness, while the other
alternative directly contradicts isolation.
Source: 11-counting.tex:704–936. -/
theorem absolute_zero_of_terminal_resolution {a n m : ℕ} (S : OpenSystem a n m)
    (hresolution : TerminalSequentialResolution S) : S.AbsoluteZeroClosure := by
  classical
  intro extra G
  by_contra hinfinite
  let e : ℕ ↪ {x // x ∈ isolatedPoints G.zeros} := Set.Infinite.natEmbedding (isolatedPoints G.zeros) hinfinite
  let sequence : ℕ → Space (a + n + extra) := fun q => (e q).val
  have hinj : Function.Injective sequence := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hiso : ∀ q, IsIsolated G.zeros (sequence q) := fun q => (e q).property
  rcases hresolution extra G sequence hinj (fun q => (hiso q).1) with hR | hbad
  · let R := hR.some
    have hlift : Function.Injective (fun q => Fin.append (sequence (R.subsequence q)) (R.graph.branch (sequence (R.subsequence q)))) := by
      intro i j hij
      apply R.strictMono.injective
      apply hinj
      funext l
      simpa only [Fin.append_left] using congrFun hij (Fin.castAdd R.added l)
    exact Packages.analytic_extension_no_accumulation Packages.local_analytic_finiteness
      _ _ R.equation R.domain R.limit
      (fun q => Fin.append (sequence (R.subsequence q)) (R.graph.branch (sequence (R.subsequence q))))
      R.analytic R.domain_open hlift (fun q => R.isolated q (hiso (R.subsequence q))) R.converges
  · obtain ⟨q, hq⟩ := hbad
    exact hq (hiso q)

#print axioms AnalyticZeroGraphResolution.isolated
#print axioms absolute_zero_of_terminal_resolution

end Hilbert16.Blueprint
