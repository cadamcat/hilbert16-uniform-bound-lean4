import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.Separation.GoodPhase
/-! # The bound at the upper edge of an entering collar

Take limits within a single vertical line. All threshold and lead
conditions, and the join cost, keep exactly the same arguments.
Source: `03-separation.tex:115–147,1053–1115`, `04-calculus.tex:494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {s : Bool} {j q : Fin m}
  {z : ℂ} {f : ℂ → ℂ} {B : ℝ}

theorem fringeEdge (next : j.val + 1 = q.val) (past : G.commonStart < z.re)
    (edge : signedHeight s z = fringeFloor G s j q z.re)
    (cont : ContinuousAt f z)
    (inside : ∀ v ∈ (G.room s j).collar, v.re = z.re → ‖f v‖ ≤ B) :
    ‖f z‖ ≤ B := by
  let R := G.room s j
  let a := R.good z.re
  let b := signedHeight s z
  have started : R.start < z.re := by unfold R; rwa [G.common_start]
  have upper : b = a + R.collarWidth z.re := edge.trans (fringeFloor_eq _ _ next past)
  have width := R.collar_positive _ started
  have lt : a < b := by linarith
  let v (u : ℝ) := atHeight s z.re u
  have same : v b = z := atHeight_signedHeight s z
  have regular : Continuous v := by unfold v atHeight; fun_prop
  have tends : Tendsto v (𝓝[<] b) (𝓝 z) := by
    have h : Tendsto v (𝓝[<] b) (𝓝 (v b)) :=
      (regular.continuousAt).continuousWithinAt
    rwa [same] at h
  apply le_of_tendsto (cont.norm.tendsto.comp tends)
  filter_upwards [Ioo_mem_nhdsLT lt] with u hu
  have real : (v u).re = z.re := atHeight_re _ _ _
  have level : signedHeight s (v u) = u := signedHeight_atHeight _ _ _
  apply inside _ _ real
  have order := R.ordered _ started
  have side := R.side_positive _ started
  change v u ∈ R.collar
  unfold BandRoom.collar BandRoom.domain
  simp only [mem_setOf_eq, real, level]
  unfold a at upper hu
  refine ⟨⟨started, ?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;> linarith [hu.1, hu.2, order.1, order.2.1, order.2.2]

#print axioms fringeEdge

end Hilbert16.CleanRoom.Route
