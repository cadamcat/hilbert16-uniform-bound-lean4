import Mathlib.Analysis.Calculus.Deriv.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
/-! # The large exceptional rate after ordinary interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The exceptional lower speed bound transfers at the original geometry
constant when the free logarithms and their tuning data are retained and the
dependent nodes have no uncapped datum. Source `02-flags.tex:288–336` and
`03-separation.tex:959–980`. -/
theorem initialPath_exceptional_large_speed
    {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F} (G : AngularGeometry P)
    (constant : 4 ≤ G.constant) (freeLog : P.freeLog = Q.freeLog) (anchor : Q.anchor = P.anchor)
    (uncapped : ∀ l, Q.uncappedAnchor (F.freeNode l) = P.uncappedAnchor (F.freeNode l))
    (dependent : ∀ i, i ∉ Set.range F.freeNode → Q.uncappedAnchor i = none)
    (sign : Bool) (j : Fin m) (positive : 0 < j.val) {u : ℝ}
    (oldLate : G.commonStart < u) (newLate : Q.start < u)
    (large : G.constant < Q.enteringExceptional j) :
    Real.exp (Q.enteringExceptional j) * Real.exp (u - Q.anchor) / G.constant ≤
      Q.rate ⟨j.val - 1, by omega⟩ u := by
  let prev : Fin m := ⟨j.val - 1, by omega⟩
  have entering (S : FreePath F) : S.enteringExceptional j = S.exceptional prev := by
    simp only [FreePath.enteringExceptional, dite_eq_left positive, prev]
  by_cases free : prev ∈ Set.range F.freeNode
  · obtain ⟨l, index⟩ := free
    have sameExceptional : Q.exceptional prev = P.exceptional prev := by
      simp only [← index, FreePath.exceptional, uncapped]
    have agree : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u] Q.referenceLog (F.freeNode l) := by
      filter_upwards [Ioi_mem_nhds (G.path_start.trans_lt oldLate), Ioi_mem_nhds newLate] with v hvP hvQ
      rw [P.free_agreement l v hvP, Q.free_agreement l v hvQ, freeLog]
    have sameRate : P.rate prev u = Q.rate prev u := by
      rw [← index]
      exact agree.deriv_eq
    have sameEntering : Q.enteringExceptional j = P.enteringExceptional j := by
      rw [entering Q, entering P, sameExceptional]
    rw [sameEntering, anchor, ← sameRate]
    exact G.exceptional_large_speed sign j positive u (by rwa [G.common_start])
      (by rwa [sameEntering] at large)
  · rw [entering Q, FreePath.exceptional, dependent prev free] at large
    linarith only [constant, large]

#print axioms initialPath_exceptional_large_speed

end Hilbert16.FramePolynomial.ChartRoomAssembly
