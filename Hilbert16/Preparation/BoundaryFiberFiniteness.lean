import Mathlib.Analysis.Analytic.Within
import Hilbert16.Preparation.AnalyticSlices
import Hilbert16.Preparation.CellTangentTests
import Hilbert16.Preparation.DefinableFiberClosure
import Hilbert16.Preparation.FiberCellFamilies
import Hilbert16.Preparation.FrontierFiberTopology
import Hilbert16.Preparation.PlanarCellGeometry
import Hilbert16.Preparation.Refinement
import Hilbert16.Preparation.RootCells
import Hilbert16.Preparation.Statements
import Hilbert16.Preparation.SubordinateRefinementTests
/-!
# Uniform boundary fibers from analytic cell refinement

Refining a finite frontier partition together with its parent tangent
tests gives uniformly many disjoint point and regular arc pieces.
Each arc retains the analytic test functions, tangent determinant sign,
and the zero or nonzero alternative for the vector field.
-/

namespace Hilbert16.Preparation

open Set

/-- Analytic cell refinement implies uniform finiteness of all required boundary pieces. -/
theorem uniformBoundaryFiberFiniteness_of_analyticCellRefinement
    (h : AnalyticCellRefinement) : UniformBoundaryFiberFiniteness := by
  classical
  intro k M N S f V hS hf hV
  let X : Set (Space (k + 2)) := {w | ∃ i : Fin M,
    (fun j : Fin 2 => w (Fin.natAdd k j)) ∈
      frontier (planeFiber (S i) (fun a : Fin k => w (a.castAdd 2)))}
  have hX : GloballySubanalytic X := GloballySubanalytic.planeFiberFrontiers S hS
  have hXmem (p : Space k) (z : Space 2) :
      Fin.append p z ∈ X ↔ ∃ i, z ∈ frontier (planeFiber (S i) p) := by
    change (∃ i, (fun j : Fin 2 => Fin.append p z (Fin.natAdd k j)) ∈
      frontier (planeFiber (S i) (fun a : Fin k => Fin.append p z (a.castAdd 2)))) ↔ _
    simp only [Fin.append_left, Fin.append_right]
  obtain ⟨P⟩ := h.exists_partition hX
  have hparent (i : Fin P.count) := (P.analyticCell i).exists_fiber_tangent_test V hV
  choose T hTdef hTcontrol using hparent
  let fV : Fin (N + 2) → Space (k + 2) → ℝ := Fin.append f (fun i z => V z i)
  have hfV (i : Fin (N + 2)) : GloballySubanalyticOn univ (fV i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [fV, Fin.append_left] using hf j
    · simpa only [fV, Fin.append_right] using hV j
  let g : Fin ((N + 2) + P.count) → Space (k + 2) → ℝ := Fin.append fV T
  have hg (i : Fin ((N + 2) + P.count)) : GloballySubanalyticOn univ (g i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [g, Fin.append_left] using hfV j
    · simpa only [g, Fin.append_right] using hTdef j
  obtain ⟨D, parent, hsub, htests⟩ := h.exists_subordinate_partition_with_signs
    hX P.cell P.definableCell P.cover g hg
  refine ⟨D.count, ?_⟩
  intro p
  obtain ⟨c, e, hc, hcell, hcover, hdisjoint⟩ := D.exists_fixedParameters_cells p
  let piece : Fin c → Set (Space 2) := fun j => planeFiber (D.cell (e j)) p
  have hparentSub (i : Fin P.count) : planeFiber (P.cell i) p ⊆
      {z : Space 2 | ∃ a, z ∈ frontier (planeFiber (S a) p)} := by
    intro z hz
    exact (hXmem p z).mp ((P.cover (Fin.append p z)).mpr ⟨i, hz⟩)
  have hparentThin (i : Fin P.count) : interior (planeFiber (P.cell i) p) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzX := interior_mono (hparentSub i) hz
    rw [h.interior_planeFiberFrontiers S hS p] at hzX
    exact hzX
  have hpieceParent (j : Fin c) : piece j ⊆ planeFiber (P.cell (parent (e j))) p := by
    intro z hz
    exact hsub (e j) hz
  have hprops (j : Fin c) (i : Fin ((N + 2) + P.count)) :
      AnalyticOn ℝ (fun z => g i (Fin.append p z)) (piece j) ∧
        HasConstantSign (fun z => g i (Fin.append p z)) (piece j) := by
    refine ⟨AnalyticOn.fixedParameters (htests (e j) i).1 p, ?_⟩
    rcases (htests (e j) i).2 with hneg | hzero | hpos
    · left
      intro z hz
      exact hneg (Fin.append p z) hz
    · right; left
      intro z hz
      exact hzero (Fin.append p z) hz
    · right; right
      intro z hz
      exact hpos (Fin.append p z) hz
  refine ⟨c, piece, hc, ?_, hdisjoint, ?_⟩
  · intro z
    exact (hXmem p z).symm.trans (hcover z)
  · intro j
    have hgeometry : (∃ a : Space 2, piece j = {a}) ∨
        ∃ (I : Set ℝ) (γ : ℝ → Space 2),
          IsRegularAnalyticArc I γ ∧ piece j = γ '' I := by
      refine (hcell j).planar_cases.resolve_left ?_
      intro hopen
      change IsOpen (piece j) at hopen
      obtain ⟨x, hx⟩ := (hcell j).nonempty
      have hxin : x ∈ interior (piece j) := by rwa [hopen.interior_eq]
      have hxparent := interior_mono (hpieceParent j) hxin
      rw [hparentThin (parent (e j))] at hxparent
      exact hxparent
    rcases hgeometry with hpoint | ⟨I, γ, hγ, himage⟩
    · exact Or.inl hpoint
    · right
      refine ⟨I, γ, hγ, himage, ?_, ?_, ?_⟩
      · intro i
        have hfi : AnalyticOn ℝ (fun z => f i (Fin.append p z)) (piece j) ∧
            HasConstantSign (fun z => f i (Fin.append p z)) (piece j) := by
          simpa only [g, fV, Fin.append_left] using
            hprops j ((i.castAdd 2).castAdd P.count)
        have hmaps : MapsTo γ I (piece j) := by
          intro t ht
          rw [himage]
          exact mem_image_of_mem γ ht
        refine ⟨hγ.1.analyticOn_iff_analyticOnNhd.mp ?_, hfi.2⟩
        exact hfi.1.comp hγ.2.2.2.1.analyticOn hmaps
      · have hmaps : MapsTo γ I (piece j) := by
          intro t ht
          rw [himage]
          exact mem_image_of_mem γ ht
        have hsign : HasConstantSign
            (fun z => T (parent (e j)) (Fin.append p z)) (piece j) := by
          simpa only [g, Fin.append_right] using
            (hprops j (Fin.natAdd (N + 2) (parent (e j)))).2
        have hparam : HasConstantSign
            (fun t => T (parent (e j)) (Fin.append p (γ t))) I := by
          rcases hsign with hneg | hzero | hpos
          · left
            intro t ht
            exact hneg (γ t) (hmaps ht)
          · right; left
            intro t ht
            exact hzero (γ t) (hmaps ht)
          · right; right
            intro t ht
            exact hpos (γ t) (hmaps ht)
        exact hTcontrol (parent (e j)) p I γ (hparentThin (parent (e j))) hγ
          (fun t ht => hpieceParent j (hmaps ht)) hparam
      · have hcoords (i : Fin 2) :
            HasConstantSign (fun z => V (Fin.append p z) i) (piece j) := by
          simpa only [g, fV, Fin.append_left, Fin.append_right] using
            (hprops j ((Fin.natAdd N i).castAdd P.count)).2
        by_cases hall : ∀ i : Fin 2, ∀ z ∈ piece j, V (Fin.append p z) i = 0
        · left
          intro z hz
          ext i
          exact hall i z hz
        · right
          intro z hz hzero
          apply hall
          intro i y hy
          have hzi : V (Fin.append p z) i = 0 := congrFun hzero i
          rcases hcoords i with hneg | hczero | hpos
          · exact False.elim ((ne_of_lt (hneg z hz)) hzi)
          · exact hczero y hy
          · exact False.elim ((ne_of_gt (hpos z hz)) hzi)

end Hilbert16.Preparation
