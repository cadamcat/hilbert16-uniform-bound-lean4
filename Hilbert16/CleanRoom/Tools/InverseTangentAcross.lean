import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutAssembly
import Hilbert16.CleanRoom.LayoutReadingJets
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetainedInputsInverse
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AcrossInputDerivatives
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.LayoutTangentAt
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RetestRegularJacobianPerturbation
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.ImplicitRoots.Contraction
/-! # The inverse Jacobian in a room across the added free scales

The inverse norm at the anchor and the uniform second derivative bound of
the chronological input map control the square Jacobian on the original
free slice. Shrinking by a power fixed by the anchor inverse bound keeps
the normalized variation below one half.
Source: `05-elimination.tex:184–229,495–506,935–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination ContinuousLinearMap
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {C : Segment X I E} (L : Layout C e r)
  {ρ : ℕ → ℝ} {π order : ℕ} {p : Powers} {accuracy : Option ℕ}

private theorem selector_contracts {N M : ℕ} (f : Fin M → Fin N) :
    ‖coordinateSelector (𝕜 := ℝ) f‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => norm_le_pi_norm v (f j)

private theorem squareAt_fderiv_eq {g : Space X.k} {z : Space (X.n + e)}
    (inside : L.assembleAt g z ∈ E.field.core.realDomain) :
    fderiv ℝ (L.squareAt g) z = coordinateSelector (𝕜 := ℝ) L.squarePosition ∘L
      ((fderiv ℝ C.atStart (L.assembleAt g z)) ∘L L.assembleLinear) := by
  rw [← L.tangentAt_eq_comp inside]
  ext v j
  exact L.squareAt_tangent inside v j

private theorem outputAt_fderiv_eq {g : Space X.k} {z : Space (X.n + e)}
    (inside : L.assembleAt g z ∈ E.field.core.realDomain) :
    fderiv ℝ (L.outputAt g) z = coordinateSelector (𝕜 := ℝ) L.records ∘L
      ((fderiv ℝ C.atStart (L.assembleAt g z)) ∘L L.assembleLinear) := by
  rw [← L.tangentAt_eq_comp inside]
  ext v j
  exact L.outputAt_tangent inside v j

private theorem comp_contracts {s : ℕ} (f : Fin s → Fin (I.n + I.k))
    (D : Space (E.n + E.k) →L[ℝ] Space (I.n + I.k)) :
    ‖coordinateSelector (𝕜 := ℝ) f ∘L (D ∘L L.assembleLinear)‖ ≤ ‖D‖ := by
  refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (selector_contracts f)).trans ?_)
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) L.assembleLinear_norm)

theorem inverse_tangent_across (room : L.RoomAcrossAdded ρ π)
    (bounds : L.Bounds ρ order p accuracy) (one : 1 ≤ order)
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) :
    let q := max π (p.inverseDerivative 1)
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop, ∀ g : Space X.k,
      (∀ j, g (X.oldFree j) = L.frozenValue i (X.oldFree j)) →
      (∀ j, dist (g j) (L.frozenValue i j) < c * ρ i ^ q) →
      ∀ z ∈ ball (L.anchor i) (c * ρ i ^ q),
        L.assembleAt g z ∈ E.field.core.realDomain ∧
          (fderiv ℝ (L.squareAt g) z).IsInvertible ∧
          ‖(fderiv ℝ (L.squareAt g) z).inverse‖ ≤ K * (ρ i ^ p.inverseDerivative 1)⁻¹ ∧
          ‖fderiv ℝ (L.outputAt g) z‖ ≤ K := by
  let β := p.inverseDerivative 1
  let q := max π β
  obtain ⟨d, D, hd, hD, jets⟩ := L.input_derivatives_across room unit
  obtain ⟨b, B, hb, hB, initial⟩ := bounds.inverse_tangent_room one unit
  let c := min d (1 / (2 * (B * D)))
  have hc : 0 < c := lt_min hd (by positivity)
  have hsmall : B * D * c ≤ 1 / 2 := by
    calc
      _ ≤ B * D * (1 / (2 * (B * D))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp [ne_of_gt hB, ne_of_gt hD] <;> ring
  refine ⟨c, max (2 * B) D, hc, hD.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [unit, jets, initial] with i hu hjet hinit g hg hbox z hz
  have sub : c * ρ i ^ q ≤ d * ρ i ^ π :=
    mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_left _ _))
      (pow_nonneg hu.1.le _) hd.le
  have sub' : c * ρ i ^ q ≤ c * ρ i ^ β :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 (le_max_right _ _)) hc.le
  let S := region L.assembledAnchor ρ π (frozenSlice E.oldFree L.assembledAnchor) d i
  have point : L.assembleAt g z ∈ S := L.assembleAt_mem_root_region i hg
    (fun j => (hbox j).trans_le sub) (mem_ball.mpr ((mem_ball.mp hz).trans_le sub))
  have center : L.assembledAnchor i ∈ S :=
    ⟨mem_ball_self (mul_pos hd (pow_pos hu.1 _)), frozenSlice_anchor _ _ _⟩
  have close := (L.assembleAt_near_assembledAnchor i (mul_pos hc (pow_pos hu.1 _)) (mem_ball.mp hz) hbox).trans_le sub'
  have atCenter : L.assembleAt (L.frozenValue i) (L.anchor i) = L.assembledAnchor i := rfl
  have real := hjet.1 point
  have realCenter : L.assembleAt (L.frozenValue i) (L.anchor i) ∈ E.field.core.realDomain := by
    rw [atCenter]
    exact hjet.1 center
  let F₀ := fderiv ℝ (L.square i) (L.anchor i)
  let F₁ := fderiv ℝ (L.squareAt g) z
  have diff : ‖F₁ - F₀‖ ≤ D * dist (L.assembleAt g z) (L.assembledAnchor i) := by
    change ‖fderiv ℝ (L.squareAt g) z - fderiv ℝ (L.square i) (L.anchor i)‖ ≤ _
    rw [← L.squareAt_frozen, L.squareAt_fderiv_eq real, L.squareAt_fderiv_eq realCenter,
      atCenter, ← comp_sub, ← sub_comp]
    exact (L.comp_contracts _ _).trans (hjet.2.2 _ point _ center)
  obtain ⟨_, ⟨A, hA⟩, oldBound, _, _⟩ := hinit _ (mem_ball_self (mul_pos hb (pow_pos hu.1 _)))
  change A.toContinuousLinearMap = F₀ at hA
  have oldInv : ‖A.symm.toContinuousLinearMap‖ ≤ B * (ρ i ^ β)⁻¹ := by
    change ‖F₀.inverse‖ ≤ B * (ρ i ^ β)⁻¹ at oldBound
    rwa [← hA, inverse_equiv] at oldBound
  have budget : B * (ρ i ^ β)⁻¹ * ‖F₁ - A.toContinuousLinearMap‖ ≤ 1 / 2 := by
    rw [hA]
    calc
      _ ≤ B * (ρ i ^ β)⁻¹ * (D * (c * ρ i ^ β)) :=
        mul_le_mul_of_nonneg_left (diff.trans (mul_le_mul_of_nonneg_left close.le hD.le))
          (mul_nonneg hB.le (inv_nonneg.mpr (pow_nonneg hu.1.le _)))
      _ = B * D * c := by field_simp [ne_of_gt hu.1] <;> ring
      _ ≤ _ := hsmall
  obtain ⟨J, hJ, normJ⟩ := ImplicitRoots.near_identity_equiv A F₁
    (ImplicitRoots.derivative_close_of_difference A F₁ oldInv budget)
  refine ⟨real, ⟨J, hJ⟩, ?_, ?_⟩
  · change ‖F₁.inverse‖ ≤ _
    rw [← hJ, inverse_equiv]
    calc
      _ ≤ 2 * ‖A.symm.toContinuousLinearMap‖ := normJ
      _ ≤ 2 * (B * (ρ i ^ β)⁻¹) := mul_le_mul_of_nonneg_left oldInv (by norm_num)
      _ = (2 * B) * (ρ i ^ β)⁻¹ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (pow_nonneg hu.1.le _))
  · rw [L.outputAt_fderiv_eq real]
    exact (L.comp_contracts _ _).trans ((hjet.2.1 _ point).trans (le_max_right _ _))

#print axioms inverse_tangent_across

end Hilbert16.CleanRoom.Layout
