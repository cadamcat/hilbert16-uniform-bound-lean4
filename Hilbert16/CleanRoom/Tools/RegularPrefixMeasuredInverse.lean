import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.PhysicalPrefixRecordTangent
import Hilbert16.CleanRoom.Tools.RegularPrefixDifferential
import Hilbert16.CleanRoom.Tools.RegularPrefixSquare
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # The measured inverse after the completed regular prefix

The suffix and whole calculation have the same independent
coordinates and record functions. Their two inverse bounds apply
on a common fixed power source ball. At fixed physical output
the inverse-record tangent is exactly that of the suffix, so a
fixed smaller image ball retains the measured accuracy. Source:
`05-elimination.tex:943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} {B : Segment X X Y} {C : Segment X J K} {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r}
  {ρ : ℕ → ℝ} {order accuracy : ℕ} {old new : Powers}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured inverse records of the actual global layout are
inherited from the actual suffix. Only its image power is raised,
by a fixed amount obtained from the two given inverse profiles. -/
theorem record_accuracy_of_regular_prefix (physical : B.Hits) (plain : B.Plain)
    (ordinary : X.n=Y.n) (free : X.k=Y.k) (perm : HEq L.perm M.perm)
    (record : ∀ x, L.record x = M.record x)
    (clock : (C.extend S.suffix).index = B.index ∘ S.index)
    (map : ∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x))
    (hits : S.Hits) (one : 1 ≤ order) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (lower : M.Bounds ρ order old (some accuracy)) (upper : L.Bounds ρ order new none) :
    L.Bounds ρ order (new.recordImage (max old.tangentSource new.tangentSource)) (some accuracy) := by
  rcases X with ⟨TagX,MX,KX,NX,dX,FX,bX,YX,AX,HX⟩
  rcases Y with ⟨TagY,MY,KY,NY,dY,FY,bY,YY,AY,HY⟩
  change NX=NY at ordinary
  change KX=KY at free
  subst NY KY
  have same := eq_of_heq perm
  have anchor : L.anchor = M.anchor := by
    funext a j
    change E.anchors.point a (L.perm (Fin.castAdd KX j)) = E.anchors.point a (M.perm (Fin.castAdd KX j))
    rw [same]
  obtain ⟨c₁,K₁,hc₁,hK₁,below⟩ := lower.inverse_tangent_room one unit
  obtain ⟨c₂,K₂,hc₂,hK₂,above⟩ := upper.inverse_tangent_room one unit
  let c := min c₁ c₂
  let radius := max old.tangentSource new.tangentSource
  refine upper.record_accuracy_from_source one unit ⟨c,K₁,lt_min hc₁ hc₂,hK₁,?_⟩
  filter_upwards [unit,below,above] with a hu hl ht z hz
  have lowerMem : z ∈ ball (M.anchor a) (c₁*ρ a^old.tangentSource) := by
    rw [← anchor]
    exact ball_subset_ball (mul_le_mul (min_le_left _ _)
      (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_left _ _)) (pow_nonneg hu.1.le _) hc₁.le) hz
  have upperMem : z ∈ ball (L.anchor a) (c₂*ρ a^new.tangentSource) :=
    ball_subset_ball (mul_le_mul (min_le_right _ _)
      (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_right _ _)) (pow_nonneg hu.1.le _) hc₂.le) hz
  obtain ⟨domM,invM,_,_,small⟩ := hl z lowerMem
  obtain ⟨domL,invL,_,_,_⟩ := ht z upperMem
  let physicalMap (u : Space NX) : Space NX :=
    fun j => B.input (Fin.append u (fun j : Fin KX => AY.point (S.index a) (Fin.natAdd NX j))) (Fin.castAdd KX j)
  have factor : L.square a =ᶠ[𝓝 z] (fun u => Fin.append (physicalMap (sourceBlock u)) (unknownBlock u)) ∘ M.square a := by
    filter_upwards [(L.domain_open a).mem_nhds domL] with u hu
    have read := square_of_regular_prefix (L := L) (M := M) physical plain rfl rfl perm clock map hits a u hu
    exact read.2.2
  have reading : L.output a =ᶠ[𝓝 z] M.output a := by
    filter_upwards [(L.domain_open a).mem_nhds domL] with u hu
    have read := square_of_regular_prefix (L := L) (M := M) physical plain rfl rfl perm clock map hits a u hu
    change L.record (L.assemble a u) = M.record (M.assemble a u)
    rw [read.1]
    exact record _
  have physDiff : DifferentiableAt ℝ physicalMap (sourceBlock (e := e) (M.square a z)) :=
    M.prefix_physical_differentiable physical hits a domM
  have eq := physical_prefix_record_tangent factor reading (M.square_differentiable domM) physDiff invL invM
  refine ⟨domL,?_⟩
  rw [eq]
  exact small accuracy rfl

#print axioms record_accuracy_of_regular_prefix

end Hilbert16.CleanRoom.Layout
