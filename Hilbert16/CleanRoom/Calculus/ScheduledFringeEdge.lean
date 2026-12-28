import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GermTransfer
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.PacketCalculus.OutputEstimates
/-! # The inner edge of the owning fringe

On a fixed column the comparison threshold is unchanged.
Approach the edge vertically inside the fringe. A representative
at the limiting point gives the same germ jets nearby.
Source: `03-separation.tex:115–172`, `04-calculus.tex:494–537,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {sign : Bool} {j : Fin m} {z : ℂ}

def AtFringeEdge (B : BandRoom sign) (z : ℂ) : Prop :=
  B.good z.re - B.collarWidth z.re ≤ signedHeight sign z

theorem AtFringeEdge.approach {B : BandRoom sign} (edge : AtFringeEdge B z)
    (hz : z ∈ B.belowSide) :
    z ∈ closure {w : ℂ | w ∈ B.fringe ∧ w.re = z.re} := by
  unfold AtFringeEdge at edge
  rcases le_or_gt (B.side z.re) (signedHeight sign z) with hi | hi
  · have a := (B.ordered z.re hz.1.1).2.1
    have d := B.collar_positive z.re hz.1.1
    have e := B.side_positive z.re hz.1.1
    exact subset_closure ⟨⟨hz.1, by linarith, hz.2⟩, rfl⟩
  let v (t : ℝ) := atHeight sign z.re t
  have real (t : ℝ) : (v t).re = z.re := by simp [v, atHeight]
  have height (t : ℝ) : signedHeight sign (v t) = t := by
    cases sign <;> simp [v, atHeight, signedHeight, lateralSign]
  have cont : Continuous v := by unfold v atHeight; fun_prop
  have atZ : v (signedHeight sign z) = z := by
    apply Complex.ext <;> cases sign <;> simp [v, atHeight, signedHeight, lateralSign]
  have close : signedHeight sign z ∈ closure (Ioo (signedHeight sign z) (B.side z.re)) := by
    rw [closure_Ioo hi.ne]
    exact ⟨le_rfl, hi.le⟩
  have near := image_closure_subset_closure_image cont (mem_image_of_mem v close)
  rw [atZ] at near
  refine closure_mono ?_ near
  rintro _ ⟨t, ⟨ht, small⟩, rfl⟩
  refine ⟨?_, real t⟩
  simp only [BandRoom.fringe, BandRoom.domain, mem_setOf_eq, height, real]
  have upper := (B.ordered z.re hz.1.1).2.2
  have side := B.side_positive z.re hz.1.1
  exact ⟨⟨hz.1.1, hz.1.2.1.trans ht, by linarith⟩, edge.trans_lt ht, small.le⟩

theorem AtFringeEdge.germBound (T : PacketTest F n b R)
    (edge : AtFringeEdge (T.geometry.room sign j) z)
    (hz : z ∈ (T.geometry.room sign j).belowSide)
    (f : LiftedFunction Tag (n + k)) (tag : Tag) (u : List (ComplexDerivativeSlot (n + k))) (G : ℝ)
    (bound : ∀ w ∈ (T.geometry.room sign j).fringe, w.re = z.re →
      ‖germJet f tag (T.input w) u‖ ≤ Real.exp (G * ((T.geometry.determination sign j).scale j w).re)) :
    ‖germJet f tag (T.input z) u‖ ≤ Real.exp (G * ((T.geometry.determination sign j).scale j z).re) := by
  classical
  by_cases rep : Nonempty (RepresentativeAt f tag (T.input z))
  · obtain ⟨r, hr, htag⟩ := rep.some
    let D := T.geometry.determination sign j
    let J (w : ℂ) := ‖complexIndependentJet u (f.value r) (T.input w)‖
    let B (w : ℂ) := Real.exp (G * (D.scale j w).re)
    have input := Series.room_input_continuous T hz.1
    have left : ContinuousAt J z :=
      ((smooth_jets_differentiable _ _ (f.domain_open r) (f.smooth r) u _ hr).continuousAt.comp input).norm
    have logCont : ContinuousAt (D.logarithm j) z :=
      (D.logarithm_smooth j).continuousOn.continuousAt
        (D.domain_open.mem_nhds (T.geometry.domain_inside sign j hz.1))
    have right : ContinuousAt B z := by unfold B BandDetermination.scale; fun_prop
    have lift (w : ℂ) (inside : T.input w ∈ f.domain r) :
        germJet f tag (T.input w) u = complexIndependentJet u (f.value r) (T.input w) :=
      germJet_eq (⟨r, inside, htag⟩ : RepresentativeAt f tag (T.input w)) u
    rw [lift z hr]
    change J z ≤ B z
    by_contra! h
    have neighborhood := (input.eventually ((f.domain_open r).eventually_mem hr)).and
      (right.eventually_lt left h)
    obtain ⟨w, ⟨inside, greater⟩, fringe, same⟩ :=
      (mem_closure_iff_nhds.mp (edge.approach hz)) _ neighborhood
    exact greater.not_ge (by simpa only [lift w inside] using bound w fringe same)
  · rw [germJet, dite_eq_right rep, norm_zero]
    exact (Real.exp_pos _).le

#print axioms AtFringeEdge.approach
#print axioms AtFringeEdge.germBound

end Hilbert16.CleanRoom.Route
