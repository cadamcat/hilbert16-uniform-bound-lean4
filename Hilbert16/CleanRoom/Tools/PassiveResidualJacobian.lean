import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.PassiveResidualPermutation
import Hilbert16.CleanRoom.Tools.PassiveResidualSquare
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
/-! # The inverse bound after adjoining a passive residual -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux
open scoped Topology

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E J D : Endpoint source}
  {C : Segment X I E} {V : Segment X J D}
  {L : Layout C 0 r} {M : Layout V 1 r} {q : Retention E D} {v : Fin (D.n + D.k)}
  {fresh : v ∉ range q.position} {size : D.n + D.k = E.n + E.k + 1}

private def addIdentityBlock (B : Space n →L[ℝ] Space n) : Space (n + 1) →L[ℝ] Space (n + 1) :=
  (srcIncl n 1).comp (B.comp (srcProj n 1)) + (unkIncl n 1).comp (unkProj n 1)

private theorem addIdentityBlock_apply (B : Space n →L[ℝ] Space n) (z : Space (n + 1)) :
    addIdentityBlock B z = Fin.append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z) :=
  (append_eq_add _ _).symm

private theorem addIdentityBlock_inverse (B : Space n →L[ℝ] Space n) (inv : B.IsInvertible) :
    (addIdentityBlock B).IsInvertible ∧ (addIdentityBlock B).inverse = addIdentityBlock B.inverse := by
  have right : (addIdentityBlock B).comp (addIdentityBlock B.inverse) = .id ℝ _ := by
    ext z : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, addIdentityBlock_apply]
    rw [sourceBlock_append (B.inverse (Elimination.sourceBlock z)) (Elimination.unknownBlock z),
      unknownBlock_append (B.inverse (Elimination.sourceBlock z)) (Elimination.unknownBlock z), inv.self_apply_inverse]
    exact append_blocks z
  have left : (addIdentityBlock B.inverse).comp (addIdentityBlock B) = .id ℝ _ := by
    ext z : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, addIdentityBlock_apply]
    rw [sourceBlock_append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z),
      unknownBlock_append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z), inv.inverse_apply_self]
    exact append_blocks z
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse right left, ContinuousLinearMap.inverse_eq right left⟩

private theorem norm_addIdentityBlock (B : Space n →L[ℝ] Space n) : ‖addIdentityBlock B‖ ≤ max ‖B‖ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _))
  intro z
  rw [addIdentityBlock_apply]
  apply (norm_append_le _ _).trans
  apply max_le
  · exact (B.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (norm_sourceBlock_le z)
      (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _)))
  · exact (norm_unknownBlock_le z).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

private theorem hasFDerivAt_addIdentityBlock {f : Space n → Space n} {B : Space n →L[ℝ] Space n}
    {z : Space (n + 1)} (derivative : HasFDerivAt f B (Elimination.sourceBlock z)) :
    HasFDerivAt (fun x => Fin.append (f (Elimination.sourceBlock x)) (Elimination.unknownBlock x)) (addIdentityBlock B) z := by
  have first := (srcIncl n 1).hasFDerivAt.comp z
    (derivative.comp z (srcProj n 1).hasFDerivAt)
  have last : HasFDerivAt (fun x => unkIncl n 1 (Elimination.unknownBlock x))
      ((unkIncl n 1).comp (unkProj n 1)) z := ((unkIncl n 1).comp (unkProj n 1)).hasFDerivAt
  let g (x : Space (n + 1)) := srcIncl n 1 (f (Elimination.sourceBlock x)) + unkIncl n 1 (Elimination.unknownBlock x)
  have both : HasFDerivAt g (addIdentityBlock B) z := first.add last
  have eq : g = fun x => Fin.append (f (Elimination.sourceBlock x)) (Elimination.unknownBlock x) :=
    funext fun _ => (append_eq_add _ _).symm
  exact eq ▸ both

private theorem physical_eq_square (a : ℕ) (z : Space X.n) : L.physical a z = L.square a z := by
  funext j
  have index : (Fin.castAdd 0 j : Fin (X.n + 0)) = j := Fin.ext rfl
  change _ = Fin.append (L.physical a z) (Elimination.unknownBlock (n := X.n) (p := 0) z) j
  rw [← index]
  exact (Fin.append_left _ _ _).symm

/-- Keeping the added parameter fixed adds an identity block to the
earlier square. The same inverse power works on the selected
physical width, with a larger constant if necessary. -/
theorem addPassive_jacobian (perm : M.perm = L.addPassivePermutation q v fresh size)
    {t : ℕ → ℕ} (ht : StrictMono t) (clock : ∀ a, V.index a = C.index (t a))
    (compare : ∀ x ∈ D.field.core.realDomain, V.input x = C.input (q.project x))
    (hit : V.Hits) (earlierHit : C.Hits)
    (points : ∀ᶠ a in atTop, q.project (D.anchors.point a) = E.anchors.point (t a))
    {ρ : ℕ → ℝ} {loss : ℕ} (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (bound : L.JacobianBound id L.anchor ρ loss) :
    M.JacobianBound id M.anchor (ρ ∘ t) loss := by
  obtain ⟨K, hK, bound⟩ := bound
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [points, ht.tendsto_atTop.eventually unit, ht.tendsto_atTop.eventually bound] with a anchors hu h
  simp only [id_eq] at h
  have oldDomain : L.anchor (t a) ∈ L.domain (t a) := by
    change L.assemble (t a) (L.anchor (t a)) ∈ E.field.core.realDomain
    rw [L.assemble_anchor earlierHit]
    exact E.anchors.admissible _
  have newDomain : M.anchor a ∈ M.domain a := by
    change M.assemble a (M.anchor a) ∈ D.field.core.realDomain
    rw [M.assemble_anchor hit]
    exact D.anchors.admissible _
  have anchor : Elimination.sourceBlock (M.anchor a) = L.anchor (t a) := by
    funext j
    have read := congrFun anchors (L.perm (Fin.castAdd X.k j))
    rw [q.project_eq, coordinateSelector_apply] at read
    simpa only [Elimination.sourceBlock, anchor, perm, addPassivePermutation_ordinary] using read
  have earlierDeriv : HasFDerivAt (L.square (t a))
      (fderiv ℝ (L.square (t a)) (L.anchor (t a))) (Elimination.sourceBlock (M.anchor a)) := by
    rw [anchor]
    exact (L.square_differentiable oldDomain).hasFDerivAt
  have derivative := hasFDerivAt_addIdentityBlock earlierDeriv
  have near : M.square a =ᶠ[𝓝 (M.anchor a)] fun z =>
      Fin.append (L.square (t a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z) := by
    filter_upwards [(M.domain_open a).mem_nhds newDomain] with z inside
    rw [addPassive_square perm compare (clock a) z inside, physical_eq_square]
    rfl
  change (fderiv ℝ (M.square a) (M.anchor a)).IsInvertible ∧
    ‖(fderiv ℝ (M.square a) (M.anchor a)).inverse‖ ≤ (K + 1) * (ρ (t a) ^ loss)⁻¹
  rw [near.fderiv_eq, derivative.fderiv]
  obtain ⟨invertible, inverse⟩ := addIdentityBlock_inverse _ h.1
  refine ⟨invertible, ?_⟩
  rw [inverse]
  apply (norm_addIdentityBlock _).trans
  have power : 0 < ρ (t a) ^ loss := pow_pos hu.1 _
  apply max_le
  · exact h.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inv_nonneg.mpr power.le))
  · have one : 1 ≤ (ρ (t a) ^ loss)⁻¹ := (one_le_inv₀ power).mpr (pow_le_one₀ hu.1.le hu.2)
    exact one.trans (le_mul_of_one_le_left (inv_nonneg.mpr power.le) (by linarith))

#print axioms addPassive_jacobian

end Hilbert16.CleanRoom.Layout
