import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CorrectedJacobian
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.PassiveResidualJacobian
import Hilbert16.CleanRoom.Tools.PassiveResidualSquare
import Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplay.Blocks
/-! # The inverse bound of a member with one added input

A layout with one exogenous input whose active and free coordinates are those
of an earlier layout, placed by positions through which the new calculation
reads the earlier one exactly, has the square of the earlier layout with an
identity block for the exogenous input. So it inherits the inverse Jacobian
bound along the clock which matches the two.
Source: `05-elimination.tex:84–98,233–249,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.PackageProofs.ChronologicalReplayDomains.RegularReplayAux
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private def identityBlock {n : ℕ} (B : Space n →L[ℝ] Space n) : Space (n + 1) →L[ℝ] Space (n + 1) :=
  (srcIncl n 1).comp (B.comp (srcProj n 1)) + (unkIncl n 1).comp (unkProj n 1)

private theorem identityBlock_apply {n : ℕ} (B : Space n →L[ℝ] Space n) (z : Space (n + 1)) :
    identityBlock B z = Fin.append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z) :=
  (append_eq_add _ _).symm

private theorem identityBlock_inverse {n : ℕ} (B : Space n →L[ℝ] Space n) (inv : B.IsInvertible) :
    (identityBlock B).IsInvertible ∧ (identityBlock B).inverse = identityBlock B.inverse := by
  have right : (identityBlock B).comp (identityBlock B.inverse) = .id ℝ _ := by
    ext z : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, identityBlock_apply]
    rw [sourceBlock_append (B.inverse (Elimination.sourceBlock z)) (Elimination.unknownBlock z),
      unknownBlock_append (B.inverse (Elimination.sourceBlock z)) (Elimination.unknownBlock z), inv.self_apply_inverse]
    exact append_blocks z
  have left : (identityBlock B.inverse).comp (identityBlock B) = .id ℝ _ := by
    ext z : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, identityBlock_apply]
    rw [sourceBlock_append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z),
      unknownBlock_append (B (Elimination.sourceBlock z)) (Elimination.unknownBlock z), inv.inverse_apply_self]
    exact append_blocks z
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse right left, ContinuousLinearMap.inverse_eq right left⟩

private theorem norm_identityBlock {n : ℕ} (B : Space n →L[ℝ] Space n) : ‖identityBlock B‖ ≤ max ‖B‖ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _))
  intro z
  rw [identityBlock_apply]
  apply (norm_append_le _ _).trans
  apply max_le
  · exact (B.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (norm_sourceBlock_le z)
      (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _)))
  · exact (norm_unknownBlock_le z).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

private theorem hasFDerivAt_identityBlock {n : ℕ} {f : Space n → Space n} {B : Space n →L[ℝ] Space n}
    {z : Space (n + 1)} (derivative : HasFDerivAt f B (Elimination.sourceBlock z)) :
    HasFDerivAt (fun x => Fin.append (f (Elimination.sourceBlock x)) (Elimination.unknownBlock x))
      (identityBlock B) z := by
  have first := (srcIncl n 1).hasFDerivAt.comp z
    (derivative.comp z (srcProj n 1).hasFDerivAt)
  have last : HasFDerivAt (fun x => unkIncl n 1 (Elimination.unknownBlock x))
      ((unkIncl n 1).comp (unkProj n 1)) z := ((unkIncl n 1).comp (unkProj n 1)).hasFDerivAt
  let g (x : Space (n + 1)) := srcIncl n 1 (f (Elimination.sourceBlock x)) + unkIncl n 1 (Elimination.unknownBlock x)
  have both : HasFDerivAt g (identityBlock B) z := first.add last
  have eq : g = fun x => Fin.append (f (Elimination.sourceBlock x)) (Elimination.unknownBlock x) :=
    funext fun _ => (append_eq_add _ _).symm
  exact eq ▸ both

variable {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E} {r : ℕ}

private theorem physical_eq_square' (L : Layout B 0 r) (a : ℕ) (z : Space X.n) : L.physical a z = L.square a z := by
  funext j
  have index : (Fin.castAdd 0 j : Fin (X.n + 0)) = j := Fin.ext rfl
  change _ = Fin.append (L.physical a z) (Elimination.unknownBlock (n := X.n) (p := 0) z) j
  rw [← index]
  exact (Fin.append_left _ _ _).symm

/-- Reading the assembled point of the new layout at the positions of the old
one forgets exactly the exogenous input. -/
theorem lifted_assemble (L : Layout B 0 r) (M : Layout C 1 r) (pos : Fin (V.n + V.k) → Fin (E.n + E.k))
    (ord : ∀ j : Fin X.n, M.perm (Fin.castAdd X.k (Fin.castAdd 1 j)) = pos (L.perm (Fin.castAdd X.k j)))
    (free : ∀ j : Fin X.k, M.perm (Fin.natAdd (X.n + 1) j) = pos (L.perm (Fin.natAdd X.n j)))
    {a t : ℕ} (clock : C.index a = B.index t) (z : Space (X.n + 1)) :
    (fun l => M.assemble a z (pos l)) = L.assemble t (fun j => z (Fin.castAdd 1 j)) := by
  funext l
  obtain ⟨l, rfl⟩ := L.perm.surjective l
  induction l using Fin.addCases with
  | left j =>
    have read := ord j
    change M.assemble a z (pos (L.perm (Fin.castAdd X.k j))) = _
    rw [← read]
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_left]
  | right j =>
    have read := free j
    change M.assemble a z (pos (L.perm (Fin.natAdd X.n j))) = _
    rw [← read]
    simp only [assemble, Equiv.symm_apply_apply, Fin.append_right, clock]

set_option maxHeartbeats 2000000 in
/-- The new layout inherits the inverse Jacobian bound of the old one along
the matching clock. -/
theorem lifted_jacobian (L : Layout B 0 r) (M : Layout C 1 r) (pos : Fin (V.n + V.k) → Fin (E.n + E.k))
    (ord : ∀ j : Fin X.n, M.perm (Fin.castAdd X.k (Fin.castAdd 1 j)) = pos (L.perm (Fin.castAdd X.k j)))
    (free : ∀ j : Fin X.k, M.perm (Fin.natAdd (X.n + 1) j) = pos (L.perm (Fin.natAdd X.n j)))
    {t : ℕ → ℕ} (ht : StrictMono t) (clock : ∀ a, C.index a = B.index (t a))
    (compare : ∀ x ∈ E.field.core.realDomain, C.input x = B.input (fun l => x (pos l)))
    (hit : C.Hits) (earlierHit : B.Hits)
    (points : ∀ᶠ a in atTop, (fun l => E.anchors.point a (pos l)) = V.anchors.point (t a))
    {ρ : ℕ → ℝ} {loss : ℕ} (unit : ∀ᶠ a in atTop, 0 < ρ a ∧ ρ a ≤ 1)
    (bound : L.JacobianBound id L.anchor ρ loss) :
    M.JacobianBound id M.anchor (ρ ∘ t) loss := by
  obtain ⟨K, hK, bound⟩ := bound
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [points, ht.tendsto_atTop.eventually unit, ht.tendsto_atTop.eventually bound] with a anchors hu h
  simp only [id_eq] at h
  have oldDomain : L.anchor (t a) ∈ L.domain (t a) := by
    change L.assemble (t a) (L.anchor (t a)) ∈ V.field.core.realDomain
    rw [L.assemble_anchor earlierHit]
    exact V.anchors.admissible _
  have newDomain : M.anchor a ∈ M.domain a := by
    change M.assemble a (M.anchor a) ∈ E.field.core.realDomain
    rw [M.assemble_anchor hit]
    exact E.anchors.admissible _
  have anchor : Elimination.sourceBlock (M.anchor a) = L.anchor (t a) := by
    funext j
    have read := congrFun anchors (L.perm (Fin.castAdd X.k j))
    have hj := ord j
    simp only [Elimination.sourceBlock, Layout.anchor] at read ⊢
    rw [hj]
    exact read
  have earlierDeriv : HasFDerivAt (L.square (t a))
      (fderiv ℝ (L.square (t a)) (L.anchor (t a))) (Elimination.sourceBlock (M.anchor a)) := by
    rw [anchor]
    exact (L.square_differentiable oldDomain).hasFDerivAt
  have derivative := hasFDerivAt_identityBlock earlierDeriv
  have near : M.square a =ᶠ[𝓝 (M.anchor a)] fun z =>
      Fin.append (L.square (t a) (Elimination.sourceBlock z)) (Elimination.unknownBlock z) := by
    filter_upwards [(M.domain_open a).mem_nhds newDomain] with z inside
    have assembled := lifted_assemble L M pos ord free (clock a) z
    rw [square, physical, compare _ inside, assembled, ← physical_eq_square']
    rfl
  change (fderiv ℝ (M.square a) (M.anchor a)).IsInvertible ∧
    ‖(fderiv ℝ (M.square a) (M.anchor a)).inverse‖ ≤ (K + 1) * (ρ (t a) ^ loss)⁻¹
  rw [near.fderiv_eq, derivative.fderiv]
  obtain ⟨invertible, inverse⟩ := identityBlock_inverse _ h.1
  refine ⟨invertible, ?_⟩
  rw [inverse]
  apply (norm_identityBlock _).trans
  have power : 0 < ρ (t a) ^ loss := pow_pos hu.1 _
  apply max_le
  · exact h.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (inv_nonneg.mpr power.le))
  · have one : 1 ≤ (ρ (t a) ^ loss)⁻¹ := (one_le_inv₀ power).mpr (pow_le_one₀ hu.1.le hu.2)
    exact one.trans (le_mul_of_one_le_left (inv_nonneg.mpr power.le) (by linarith))

#print axioms lifted_assemble
#print axioms lifted_jacobian

end Hilbert16.CleanRoom.Layout
