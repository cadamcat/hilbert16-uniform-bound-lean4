import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The tangent norm of a layout with all additions exogenous

With no records, every independent input that is not an old free
input appears in the square. The tangent in the remaining old free
inputs is zero. Source: `05-elimination.tex:84–98,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} {Q : Segment X J E}

/-- The full start tangent has no larger norm than the square tangent. -/
theorem no_record_tangent_bound (L : Layout Q e 0) {a : ℕ} {x : Space (X.n+e)}
    (inside : x ∈ L.domain a) (v : Space (X.n+e)) :
    ‖L.tangent a x v‖ ≤ ‖fderiv ℝ (L.square a) x v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  by_cases retained : j ∈ range Q.retention.position
  · obtain ⟨i,rfl⟩ := retained
    induction i using Fin.addCases with
    | left i =>
      have eq := L.square_tangent inside v (Fin.castAdd e i)
      rw [squarePosition,Fin.addCases_left] at eq
      rw [Retention.position,Fin.addCases_left,← eq]
      exact norm_le_pi_norm _ _
    | right i =>
      rw [Retention.position,Fin.addCases_right,L.free_tangent inside v i,norm_zero]
      exact norm_nonneg _
  · rcases (L.added j).mpr retained with ⟨i,_⟩ | ⟨i,rfl⟩
    · exact Fin.elim0 i
    · have eq := L.square_tangent inside v (Fin.natAdd X.n i)
      rw [squarePosition,Fin.addCases_right] at eq
      rw [← eq]
      exact norm_le_pi_norm _ _

/-- Inserting fixed old free inputs leaves the independent tangent
norm unchanged. -/
theorem assembleLinear_lower (L : Layout Q e 0) (v : Space (X.n+e)) : ‖v‖ ≤ ‖L.assembleLinear v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  have eq : L.assembleLinear v (L.perm (Fin.castAdd X.k j)) = v j := by
    simp [Layout.assembleLinear]
  rw [← eq]
  exact norm_le_pi_norm _ _

#print axioms no_record_tangent_bound
#print axioms assembleLinear_lower

end Hilbert16.CleanRoom.Layout
