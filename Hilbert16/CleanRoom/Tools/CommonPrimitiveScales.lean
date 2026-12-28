import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.UnusedScales
import Hilbert16.EliminationNumerics.MonomialTools
/-! # Equality of scale functions for two primitive tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationNumerics

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketCore U F n b}

/-- On common real inputs the free scales coincide. Equality of every
remaining background determines equality of all dependent scales by
the triangular equations, irrespective of the selected packet tags. -/
theorem common_scales_of_backgrounds {x : Space (n+k)} (hc : x ∈ C.realDomain) (hd : x ∈ D.realDomain)
    (bg : ∀ i, i ∉ range F.freeNode → C.realBackgroundFunction x i = D.realBackgroundFunction x i) :
    C.realScaleFunction x = D.realScaleFunction x := by
  have posC (i : Fin m) : 0 < C.realScaleFunction x i := by
    rw [C.realScale_identity x hc]; exact Real.exp_pos _
  have posD (i : Fin m) : 0 < D.realScaleFunction x i := by
    rw [D.realScale_identity x hd]; exact Real.exp_pos _
  funext i
  suffices ∀ l : Fin m, i ≤ l → C.realScaleFunction x l = D.realScaleFunction x l from this i le_rfl
  apply downward_induction i (fun l => C.realScaleFunction x l = D.realScaleFunction x l)
  intro l _ ih
  by_cases free : l ∈ range F.freeNode
  · obtain ⟨j,rfl⟩ := free
    rw [Target.independent C x hc,Target.independent D x hd]
  have sum : (∑ j, F.coefficient l j * C.realScaleFunction x j) =
      ∑ j, F.coefficient l j * D.realScaleFunction x j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases zero : F.coefficient l j = 0
    · rw [zero,zero_mul,zero_mul]
    rw [ih j (lt_of_not_ge (fun le => zero (F.triangular l j le)))]
  apply Real.log_injOn_pos (posC l) (posD l)
  rw [Target.dependent C x hc l free,Target.dependent D x hd l free,sum,bg l free]

#print axioms common_scales_of_backgrounds

end Hilbert16.CleanRoom
