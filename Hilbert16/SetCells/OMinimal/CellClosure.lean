import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.ContinuousOn
import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.OMinimal.CellCharts
/-!
# Closures of analytic cells

An analytic cylindrical cell whose closure has interior points is open.
The closure of a cell lies over the closure of its base, and projection
to the first coordinates is open, so the base closure has interior points
and the base is open by induction. A graph of a continuous function over
an open base is relatively closed over that base, so an open set in its
closure would lie in the graph, which is impossible. Bands, half-spaces
and cylinders over an open base with continuous boundaries are open.

A cell all of whose coordinates are free is open as well.
-/

namespace Hilbert16.SetCells.OMinimal

open Hilbert16.Preparation Set

theorem continuous_init {n : ℕ} : Continuous (fun z : Space (n + 1) => (Fin.init z : Space n)) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_last {n : ℕ} : Continuous (fun z : Space (n + 1) => z (Fin.last n)) :=
  continuous_apply _

/-- Projection to the first coordinates is an open map. -/
theorem isOpenMap_init {n : ℕ} : IsOpenMap (fun z : Space (n + 1) => (Fin.init z : Space n)) := by
  intro O hO
  rw [Metric.isOpen_iff] at hO ⊢
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨ε, hε, hball⟩ := hO z hz
  refine ⟨ε, hε, fun b hb => ⟨Fin.snoc b (z (Fin.last n)), hball ?_, Fin.init_snoc _ _⟩⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [Fin.snoc_last, dist_self]
    exact hε
  · simp only [Fin.snoc_castSucc]
    have := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hb) j
    exact this

/-- The closure of a set over `B` lies over the closure of `B`. -/
theorem init_mem_closure {n : ℕ} {E : Set (Space (n + 1))} {B : Set (Space n)}
    (hE : ∀ z ∈ E, Fin.init z ∈ B) {z : Space (n + 1)} (hz : z ∈ closure E) :
    Fin.init z ∈ closure B := by
  have := map_mem_closure continuous_init hz (fun w hw => hE w hw)
  exact this

/-- Interior points of the closure of a set over `B` give interior points of
the closure of `B`. -/
theorem interior_closure_base_nonempty {n : ℕ} {E : Set (Space (n + 1))} {B : Set (Space n)}
    (hE : ∀ z ∈ E, Fin.init z ∈ B) (h : (interior (closure E)).Nonempty) :
    (interior (closure B)).Nonempty := by
  obtain ⟨z, hz⟩ := h
  refine ⟨Fin.init z, ?_⟩
  have hopen := isOpenMap_init (n := n) _ (isOpen_interior (s := closure E))
  refine interior_maximal ?_ hopen (mem_image_of_mem _ hz)
  rintro _ ⟨w, hw, rfl⟩
  exact init_mem_closure hE (interior_subset hw)

/-- An open set inside the closure of `B` meets `B`. -/
theorem nonempty_inter_of_subset_closure {X : Type*} [TopologicalSpace X] {U B : Set X}
    (hU : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ closure B) : (U ∩ B).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact mem_closure_iff.mp (hsub hx) U hU hx

/-- Over an open base, a set cut out by continuous strict inequalities is open. -/
theorem isOpen_of_continuousOn_lt {n : ℕ} {B : Set (Space n)} (hB : IsOpen B)
    {f g : Space n → ℝ} (hf : ContinuousOn f B) (hg : ContinuousOn g B) :
    IsOpen {z : Space (n + 1) | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} ∧
    IsOpen {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} := by
  have hS : IsOpen ((fun z : Space (n + 1) => (Fin.init z : Space n)) ⁻¹' B) :=
    hB.preimage continuous_init
  have hfS : ContinuousOn (fun z : Space (n + 1) => f (Fin.init z))
      ((fun z : Space (n + 1) => (Fin.init z : Space n)) ⁻¹' B) :=
    hf.comp continuous_init.continuousOn (fun _ h => h)
  have hgS : ContinuousOn (fun z : Space (n + 1) => g (Fin.init z))
      ((fun z : Space (n + 1) => (Fin.init z : Space n)) ⁻¹' B) :=
    hg.comp continuous_init.continuousOn (fun _ h => h)
  constructor
  · have h := (continuous_last.continuousOn.sub hfS).isOpen_inter_preimage hS
      (isOpen_Ioi (a := (0 : ℝ)))
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]
  · have h := (hgS.sub continuous_last.continuousOn).isOpen_inter_preimage hS
      (isOpen_Ioi (a := (0 : ℝ)))
    convert h using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]

/-- A cell whose closure has interior points is open. -/
theorem IsAnalyticCell.isOpen_of_interior_closure {N : ℕ} {E : Set (Space N)}
    (hE : IsAnalyticCell E) (h : (interior (closure E)).Nonempty) : IsOpen E := by
  induction hE with
  | point => exact isOpen_univ
  | @graph n B hB f _ ha ih =>
      exfalso
      have hBopen : IsOpen B := ih (interior_closure_base_nonempty (fun z hz => hz.1) h)
      have hfc : ContinuousOn f B := ha.continuousOn
      set E := {z : Space (n + 1) | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}
        with hEdef
      have hrel : ∀ z ∈ closure E, Fin.init z ∈ B → z ∈ E := by
        intro z hz hzB
        refine ⟨hzB, ?_⟩
        by_contra hne
        have hcont : ContinuousAt (fun w : Space (n + 1) => w (Fin.last n) - f (Fin.init w)) z :=
          continuous_last.continuousAt.sub
            ((hfc.continuousAt (hBopen.mem_nhds hzB)).comp continuous_init.continuousAt)
        have hne' : (fun w : Space (n + 1) => w (Fin.last n) - f (Fin.init w)) z ≠ 0 :=
          sub_ne_zero.mpr hne
        have hev := hcont.eventually_ne hne'
        obtain ⟨w, hw, hwE⟩ := mem_closure_iff_nhds.mp hz _ hev
        exact hw (sub_eq_zero.mpr hwE.2)
      obtain ⟨z₀, hz₀⟩ := h
      let O := interior (closure E) ∩ (fun z : Space (n + 1) => (Fin.init z : Space n)) ⁻¹' B
      have hOopen : IsOpen O := isOpen_interior.inter (hBopen.preimage continuous_init)
      have hOne : O.Nonempty := by
        have hU := isOpenMap_init (n := n) _ (isOpen_interior (s := closure E))
        have hsub : (fun z : Space (n + 1) => (Fin.init z : Space n)) '' interior (closure E) ⊆
            closure B := by
          rintro _ ⟨w, hw, rfl⟩
          exact init_mem_closure (fun z hz => hz.1) (interior_subset hw)
        obtain ⟨b, ⟨w, hw, rfl⟩, hb⟩ :=
          nonempty_inter_of_subset_closure hU ⟨_, mem_image_of_mem _ hz₀⟩ hsub
        exact ⟨w, hw, hb⟩
      obtain ⟨z, hzO⟩ := hOne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOopen z hzO
      let w : Space (n + 1) := Fin.snoc (Fin.init z) (z (Fin.last n) + ε / 2)
      have hwball : w ∈ Metric.ball z ε := by
        rw [Metric.mem_ball, dist_pi_lt_iff hε]
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp only [w, Fin.snoc_last, Real.dist_eq]
          rw [show z (Fin.last n) + ε / 2 - z (Fin.last n) = ε / 2 by ring, abs_of_pos (by linarith)]
          linarith
        · simp only [w, Fin.snoc_castSucc, Fin.init, dist_self]
          exact hε
      have hzE := hrel z (interior_subset hzO.1) hzO.2
      have hwO := hball hwball
      have hwE := hrel w (interior_subset hwO.1) hwO.2
      have h1 := hzE.2
      have h2 := hwE.2
      simp only [w, Fin.init_snoc, Fin.snoc_last] at h2
      linarith
  | @band n B hB f g _ _ haf hag hlt ih =>
      have hBopen : IsOpen B := ih (interior_closure_base_nonempty (fun z hz => hz.1) h)
      have h12 := isOpen_of_continuousOn_lt hBopen haf.continuousOn hag.continuousOn
      convert h12.1.inter h12.2 using 1
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff]
      tauto
  | @upperRegion n B hB f _ ha ih =>
      have hBopen : IsOpen B := ih (interior_closure_base_nonempty (fun z hz => hz.1) h)
      exact (isOpen_of_continuousOn_lt hBopen ha.continuousOn ha.continuousOn).1
  | @lowerRegion n B hB f _ ha ih =>
      have hBopen : IsOpen B := ih (interior_closure_base_nonempty (fun z hz => hz.1) h)
      exact (isOpen_of_continuousOn_lt hBopen ha.continuousOn ha.continuousOn).2
  | @cylinder n B hB ih =>
      have hBopen : IsOpen B := ih (interior_closure_base_nonempty (fun z hz => hz) h)
      exact hBopen.preimage continuous_init

/-- A set projecting openly onto all coordinates is open. -/
theorem isOpen_of_openProj_univ {N : ℕ} {E : Set (Space N)} (hE : OpenProj E univ) :
    IsOpen E := by
  rw [Metric.isOpen_iff]
  intro z hz
  obtain ⟨ε, hε, hEε⟩ := hE z hz 1 one_pos
  refine ⟨ε, hε, fun u hu => ?_⟩
  obtain ⟨w, hw, hagree, _⟩ := hEε u (fun k _ => by
    have := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hu) k
    rwa [Real.dist_eq] at this)
  have : w = u := funext fun k => hagree k (mem_univ k)
  rwa [← this]

/-- A cell with all coordinates free is open. -/
theorem IsAnalyticCell.isOpen_of_freeSet_eq_univ {N : ℕ} {E : Set (Space N)}
    (hE : IsAnalyticCell E) (h : freeSet E = univ) : IsOpen E := by
  have := IsAnalyticCell.openProj hE
  rw [h] at this
  exact isOpen_of_openProj_univ this

end Hilbert16.SetCells.OMinimal
