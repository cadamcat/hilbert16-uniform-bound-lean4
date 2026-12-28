import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionAnchors
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AlignedThicknessCommitment
/-! # Exact common free and ordinary inputs at the projected section

A final restriction replaces just the last ordinary input by zero
and keeps every other anchor coordinate. Pulling that section back
through an aligned active block preserves all its independent free
reference values. Source: `05-elimination.tex:233–245,636–649,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J : Endpoint source}

/-- The non-transverse coordinates of the section are exactly the
corresponding coordinates of the actual ambient anchor. -/
theorem SectionOf.anchor_inclusion (sec : SectionOf V J) (a : ℕ) (j : Fin (J.n+J.k)) :
    V.anchors.point (V.indexAt J sec.2.2.2.1 a) (sec.inclusion j) = J.anchors.point a j := by
  apply Endpoint.restrict_anchors sec.2.2.2.1 sec.2.2.2.2
  rw [sec.inclusion_val]
  split_ifs <;> omega

/-- The actual section input is the ambient anchor with a single
ordinary coordinate set to zero. -/
theorem SectionOf.anchor_displacement (sec : SectionOf V J) (a : ℕ) :
    dist (V.inputAt J sec.2.2.2.1 (J.anchors.point a))
      (V.anchors.point (V.indexAt J sec.2.2.2.1 a)) ≤
      |V.anchors.point (V.indexAt J sec.2.2.2.1 a) sec.transverseIndex| := by
  obtain ⟨_,_,_,read,zero⟩ := Endpoint.restrict_inputAt sec.2.2.2.1 sec.2.2.2.2
  apply (dist_pi_le_iff (abs_nonneg _)).mpr
  intro i
  rcases sec.cases_index i with rfl | ⟨j,rfl⟩
  · rw [zero _ _ rfl,Real.dist_eq,zero_sub,abs_neg] <;> exact le_rfl
  · have eq := read (J.anchors.point a) (sec.inclusion j) j (by rw [sec.inclusion_val]; split_ifs <;> omega)
    rw [eq,sec.anchor_inclusion,dist_self]
    exact abs_nonneg _

/-- An active block aligned with its completed references and the
actual following restriction preserve all earlier free samples
on the common section clock. -/
theorem Segment.aligned_section_free (B : Segment X I V) (aligned : I.AnchorsKept V B.earlier)
    (sec : SectionOf V J) :
    ∀ᶠ a in atTop, ∀ j : Fin I.k,
      I.field.freeInput (I.anchors.point (I.indexAt J (B.earlier.trans sec.2.2.2.1) a)) j =
        J.field.freeInput (J.anchors.point a) (Fin.cast (B.sameFree.trans sec.2.1) j) := by
  filter_upwards [(Endpoint.indexAt_strictMono sec.2.2.2.1).tendsto_atTop.eventually aligned] with a fixed j
  change I.anchors.point (I.indexAt J (B.earlier.trans sec.2.2.2.1) a) (Fin.natAdd I.n j) = _
  rw [Endpoint.indexAt_trans B.earlier sec.2.2.2.1,Function.comp_apply,← fixed,B.earlier.read_free B.sameFree]
  let l := Fin.natAdd J.n (Fin.cast (B.sameFree.trans sec.2.1) j)
  have same : sec.inclusion l = Fin.natAdd V.n (Fin.cast B.sameFree j) := by
    change sec.inclusion (Fin.natAdd J.n (Fin.cast (B.sameFree.trans sec.2.1) j)) = _
    rw [SectionOf.inclusion,Fin.addCases_right,Fin.cast_cast] <;> rfl
  rw [← same]
  exact sec.anchor_inclusion a l

#print axioms SectionOf.anchor_inclusion
#print axioms SectionOf.anchor_displacement
#print axioms Segment.aligned_section_free

end Hilbert16.CleanRoom
