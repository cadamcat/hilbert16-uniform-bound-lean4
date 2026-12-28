import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.LogExpBound
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Triangular induction on the current scales

Read a free scale as its independent coordinate. For a dependent scale,
take its logarithm before differentiation. Only later scales and its
bounded background enter this row. The original slice is used throughout.
Source: `02-flags.tex:25–49`, `05-elimination.tex:120–131,156–173,508–526`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LogJetBound

open Filter Set Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T : Type} {m k n order p : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) {S : ℕ → Set (Space (n + k))} {w : ℕ → ℝ}
  {z : ℕ → Space (n + k)} {c : ℝ}

theorem scale_smooth (j : Fin m) :
    ContDiffOn ℝ ⊤ (fun x => C.realScaleFunction x j) C.realDomain :=
  (contDiffOn_pi (Φ := C.realScaleFunction)).mp
    (fun x hx => (C.realScale_analytic x hx).contDiffAt.contDiffWithinAt) j

theorem background_smooth (j : Fin m) :
    ContDiffOn ℝ ⊤ (fun x => C.realBackgroundFunction x j) C.realDomain :=
  (contDiffOn_pi (Φ := C.realBackgroundFunction)).mp
    (fun x hx => (C.realBackground_analytic x hx).contDiffAt.contDiffWithinAt) j

theorem scales (first : Fin m)
    (inside : ∀ᶠ i in atTop, S i ⊆ C.realDomain)
    (pos : ∀ᶠ i in atTop, 0 < w i) (lim : Tendsto w atTop (𝓝 0)) (power : 1 ≤ p)
    (one : 1 ≤ order)
    (balls : ∀ᶠ i in atTop, Convex ℝ (S i) ∧ z i ∈ S i ∧ S i ⊆ ball (z i) (c * w i ^ p))
    {B : ℝ} (hB : 0 ≤ B)
    (val : ∀ᶠ i in atTop, ∀ j, first ≤ j → C.realScaleFunction (z i) j ≤
      B * (1 + |Real.log (w i)|))
    (bg : ∀ j, j ∉ range F.freeNode →
      LogJetBound S w order (fun y => C.realBackgroundFunction y j)) :
    ∀ j, first ≤ j → LogJetBound S w order (fun y => C.realScaleFunction y j) := by
  refine downward_induction first (fun j => LogJetBound S w order
    (fun y => C.realScaleFunction y j)) fun j hj ih => ?_
  by_cases free : j ∈ range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    refine ⟨1, zero_le_one, 0, ?_⟩
    filter_upwards [inside] with i hi x hx d lo _
    have eq : (fun y => C.realScaleFunction y (F.freeNode l)) =ᶠ[𝓝 x]
        fun y => y (Fin.natAdd n l) := by
      filter_upwards [C.realDomain_open.mem_nhds (hi hx)] with y hy
      exact Target.independent C y hy l
    rw [(eq.iteratedFDeriv ℝ d).eq_of_nhds, pow_zero, mul_one]
    exact norm_iteratedFDeriv_coord_le _ x lo
  let row := fun y => ∑ l, F.coefficient j l * C.realScaleFunction y l
  let f := fun y => row y + C.realBackgroundFunction y j
  have sm : ContDiffOn ℝ ⊤ row C.realDomain :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (scale_smooth C l)
  have smooth : ContDiffOn ℝ ⊤ f C.realDomain := sm.add (background_smooth C j)
  have rowBound : LogJetBound S w order row := by
    refine linear (F.coefficient j) (fun l y => C.realScaleFunction y l) ?_ ?_
    · filter_upwards [inside] with i hi x hx l
      exact ((scale_smooth C l).contDiffAt (C.realDomain_open.mem_nhds (hi hx))).of_le (by simp)
    · intro l nz
      exact ih l (lt_of_not_ge (fun le => nz (F.triangular j l le)))
  have jets : LogJetBound S w order f := by
    apply rowBound.add (bg j free)
    filter_upwards [inside] with i hi x hx
    have mem := C.realDomain_open.mem_nhds (hi hx)
    exact ⟨(sm.contDiffAt mem).of_le (by simp),
      ((background_smooth C j).contDiffAt mem).of_le (by simp)⟩
  have expEq (y) (hy : y ∈ C.realDomain) : Real.exp (f y) = C.realScaleFunction y j := by
    unfold f row
    rw [← Target.dependent C y hy j free]
    exact Real.exp_log (by rw [C.realScale_identity y hy]; exact Real.exp_pos _)
  have anchor : ∀ᶠ i in atTop, Real.exp (f (z i)) ≤ B * (1 + |Real.log (w i)|) := by
    filter_upwards [balls, inside, val] with i hb hi hv
    rw [expEq _ (hi hb.2.1)]
    exact hv j hj
  apply (jets.exp_at_center C.realDomain_open smooth inside pos lim power one balls hB anchor).congr
  filter_upwards [inside] with i hi x hx
  filter_upwards [C.realDomain_open.mem_nhds (hi hx)] with y hy
  exact (expEq y hy).symm

#print axioms scales

end Hilbert16.CleanRoom.LogJetBound
