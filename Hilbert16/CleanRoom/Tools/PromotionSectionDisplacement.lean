import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PhysicalFloor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
/-! # The exact displacement to the lower zero section

At each selected physical anchor all coordinates except the last
ordinary coordinate are unchanged. The lower section has the
same entire free input, and the distance is the absolute physical
transverse value. Source: `05-elimination.tex:120–135,233–245,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SectionOf
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J : Endpoint source} (h : SectionOf I J)

/-- The selected lower anchor lifts to the exact zero-coordinate
replacement of the corresponding physical ambient anchor. -/
theorem zero_section_anchor (a : ℕ) :
    I.inputAt J h.2.2.2.1 (J.anchors.point a) = Function.update
      (I.anchors.point (I.indexAt J h.2.2.2.1 a)) h.transverseIndex 0 := by
  obtain ⟨_,_,_,read,zero⟩ := Endpoint.restrict_inputAt h.2.2.2.1 h.2.2.2.2
  funext i
  rcases h.cases_index i with rfl | ⟨j,rfl⟩
  · rw [Function.update_self]
    exact zero _ _ rfl
  · rw [Function.update_of_ne (h.ne_transverse j)]
    have pos : ((h.inclusion j).val < J.n ∧ j.val = (h.inclusion j).val) ∨
        (J.n < (h.inclusion j).val ∧ j.val+1 = (h.inclusion j).val) := by
      rw [h.inclusion_val]
      split <;> omega
    rw [read _ _ _ pos]
    exact (Endpoint.restrict_anchors h.2.2.2.1 h.2.2.2.2 _ _ _ pos).symm

/-- In the independent free slice the distance of the actual
projection is exactly the absolute transverse coordinate. -/
theorem zero_section_displacement (a : ℕ) :
    let x := I.anchors.point (I.indexAt J h.2.2.2.1 a)
    let y := I.inputAt J h.2.2.2.1 (J.anchors.point a)
    y ∈ frozenSlice id (fun _ => x) a ∧ dist y x = |x h.transverseIndex| := by
  intro x y
  have eq : y = Function.update x h.transverseIndex 0 := h.zero_section_anchor a
  refine ⟨?_,?_⟩
  · intro j
    have ne : Fin.natAdd I.n j ≠ h.transverseIndex := by
      intro eq
      have e := congrArg Fin.val eq
      change I.n+j.val = J.n at e
      have dim := h.1
      omega
    change y (Fin.natAdd I.n j) = x (Fin.natAdd I.n j)
    rw [eq,Function.update_of_ne ne]
  · apply le_antisymm
    · apply (dist_pi_le_iff (abs_nonneg (x h.transverseIndex))).mpr
      intro j
      rw [eq]
      by_cases hj : j = h.transverseIndex
      · subst j
        rw [Function.update_self,Real.dist_eq,zero_sub,abs_neg]
      · rw [Function.update_of_ne hj,dist_self]
        exact abs_nonneg _
    · have hdist := dist_le_pi_dist y x h.transverseIndex
      rw [eq,Function.update_self,Real.dist_eq,zero_sub,abs_neg] at hdist
      rw [eq]
      exact hdist

#print axioms zero_section_anchor
#print axioms zero_section_displacement

end Hilbert16.CleanRoom.SectionOf
