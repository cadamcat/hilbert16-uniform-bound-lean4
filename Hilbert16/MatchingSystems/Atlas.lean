import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.AbsoluteClosure
import Hilbert16.Blueprint.Matching.WordData.ComponentSeparation
import Hilbert16.Blueprint.Matching.WordData.OpenWordAtlas
import Hilbert16.Blueprint.Matching.WordData.TargetRegular
import Hilbert16.Blueprint.Matching.WordData.WordMatchingSystem
import Hilbert16.Blueprint.Matching.WordData.WordMinorChart
import Hilbert16.Blueprint.Matching.WordData.WordRepresentation
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.MatchingSystems.MinorCharts
import Hilbert16.MatchingSystems.Minors
/-!
# The regular matching atlas

The charts of the atlas are the maximal-minor charts of all words. A target representation
lies in the chart of a nonzero maximal minor, which exists by full row rank at hyperbolic
targets. Component separation on each minor chart gives the orbit injection, and generated
absolute-zero closure passes from each word to its charts.
-/

noncomputable section

namespace Hilbert16.MatchingSystems

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- Chart indices: a word together with a selection of unknown columns. -/
abbrev ChartIndex {d : ℕ} (A : OpenWordAtlas d) : Type :=
  Σ j : Fin A.count,
    (Fin ((A.word j).links + (A.word j).auxiliary) ↪ Fin (2 * (A.word j).links + (A.word j).auxiliary))

/-- A target representation in one chart of the atlas. -/
def chartRepresentation {d : ℕ} (A : OpenWordAtlas d) (i : ChartIndex A)
    (V : PolynomialVectorField) (C : Set Plane)
    (x : Space (2 * (A.word i.1).links + (A.word i.1).auxiliary)) : Prop :=
  V.DegreeLE d ∧ IsHyperbolicOrbit V C ∧ Nonempty (WordRepresentation (A.word i.1) V C x) ∧
    x ∈ (wordMinorChart (A.word i.1) i.2).system.fiber ((A.word i.1).parameter V)

theorem exists_chartRepresentation {d : ℕ} (A : OpenWordAtlas d) (hregular : A.TargetRegular)
    {V : PolynomialVectorField} {C : Set Plane} (hV : V.DegreeLE d) (hC : IsHyperbolicOrbit V C)
    (hsq : C ⊆ square) (hexc : C ∉ A.exceptions V) :
    ∃ i : ChartIndex A, ∃ x, chartRepresentation A i V C x := by
  obtain ⟨j, x, ⟨R⟩⟩ := A.complete V hV C hC hsq hexc
  obtain ⟨c, hc⟩ := exists_minor_det_ne_zero _ (hregular V hV j C x hC R)
  exact ⟨⟨j, c⟩, x, hV, hC, ⟨R⟩, mem_chartSystem_fiber _ c R.zero hc⟩

theorem chartRepresentation_injection {d : ℕ} (A : OpenWordAtlas d)
    (hcomponents : A.ComponentSeparation) (i : ChartIndex A) {V : PolynomialVectorField}
    {C D : Set Plane} {x y : Space (2 * (A.word i.1).links + (A.word i.1).auxiliary)}
    (hx : chartRepresentation A i V C x) (hy : chartRepresentation A i V D y)
    (hcomp : connectedComponentIn
        ((wordMinorChart (A.word i.1) i.2).system.fiber ((A.word i.1).parameter V)) x =
      connectedComponentIn
        ((wordMinorChart (A.word i.1) i.2).system.fiber ((A.word i.1).parameter V)) y) :
    C = D :=
  hcomponents V hx.1 i.1 (wordMinorChart (A.word i.1) i.2) C D x y hx.2.1 hy.2.1
    hx.2.2.1.some hy.2.2.1.some hx.2.2.2 hy.2.2.2 hcomp

end Hilbert16.MatchingSystems

open Hilbert16.Blueprint Hilbert16.MatchingSystems in
/-- Select the finitely many maximal minors, retain their determinant margins
and original equations, and choose target representatives. Generated absolute
zeros pass to these charts. Component separation supplies the orbit injection.
Source: 11-counting.tex:475–538,611–702. -/
theorem Hilbert16.Blueprint.Packages.regular_matching_atlas_proof {d : ℕ} (A : OpenWordAtlas d)
    (hregular : A.TargetRegular) (hcomponents : A.ComponentSeparation)
    (hzero : ∀ j, (A.word j).system.AbsoluteZeroClosure) :
    ∃ B : MatchingAtlas d, B.AbsoluteZero := by
  classical
  let e : ChartIndex A ≃ Fin (Fintype.card (ChartIndex A)) := Fintype.equivFin _
  let B : MatchingAtlas d :=
    { count := Fintype.card (ChartIndex A)
      parameterDimension := fun k => (A.word (e.symm k).1).parameters
      unknownDimension := fun k => 2 * (A.word (e.symm k).1).links + (A.word (e.symm k).1).auxiliary
      equationCount := fun k => (A.word (e.symm k).1).links + (A.word (e.symm k).1).auxiliary
      system := fun k => (wordMinorChart (A.word (e.symm k).1) (e.symm k).2).system
      regular := fun k => (wordMinorChart (A.word (e.symm k).1) (e.symm k).2).row_regular
      parameter := fun k => (A.word (e.symm k).1).parameter
      representation := fun k V C x => chartRepresentation A (e.symm k) V C x
      representation_zero := fun _ _ _ _ h => h.2.2.2
      exceptionalBound := A.exceptionBound
      exceptional := A.exceptions
      exceptional_bound := A.exception_count
      complete := by
        intro V C hV hC hsq hexc
        obtain ⟨i, x, hx⟩ := exists_chartRepresentation A hregular hV hC hsq hexc
        refine ⟨e i, ?_⟩
        rw [Equiv.symm_apply_apply]
        exact ⟨x, hx⟩
      component_injection := by
        intro k V C D x y _ _ _ hx hy hcomp
        exact chartRepresentation_injection A hcomponents (e.symm k) hx hy hcomp }
  refine ⟨B, fun k => ?_⟩
  exact chartSystem_absoluteZeroClosure _ _ (hzero _)

#print axioms Hilbert16.Blueprint.Packages.regular_matching_atlas_proof
