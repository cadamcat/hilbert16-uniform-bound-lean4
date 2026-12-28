import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-!
# Ordinary rooms and requests under an affine ordinary change

The complex affine ordinary change is a homeomorphism with inverse the change
built from the inverse linear part. Ordinary rooms pull back along it, and a
finite request keeps every field except its ordinary room.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {m n k : ℕ}

theorem complexLinear_ext_single {f g : ComplexSpace n →L[ℂ] ComplexSpace n}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  ext1 z
  have hz : z = ∑ i, z i • (Pi.single i (1 : ℂ) : ComplexSpace n) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  simp only [map_sum, map_smul, h]

theorem single_eq_ofReal (i : Fin n) :
    (Pi.single i (1 : ℂ) : ComplexSpace n) = fun j => ((Pi.single i (1 : ℝ) : Space n) j : ℂ) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem complexOrdinaryLinear_comp (A B : Space n →L[ℝ] Space n) :
    complexOrdinaryLinear (A.comp B) = (complexOrdinaryLinear A).comp (complexOrdinaryLinear B) := by
  apply complexLinear_ext_single
  intro i
  rw [ContinuousLinearMap.comp_apply, single_eq_ofReal, complexOrdinaryLinear_real,
    complexOrdinaryLinear_real, complexOrdinaryLinear_real, ContinuousLinearMap.comp_apply]

theorem complexAffineOrdinary_left_inv (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (z : ComplexSpace n) :
    complexAffineOrdinary c b L.symm (complexAffineOrdinary b c L z) = z := by
  have hcomp : (complexOrdinaryLinear L.symm.toContinuousLinearMap).comp
      (complexOrdinaryLinear L.toContinuousLinearMap) = ContinuousLinearMap.id ℂ _ := by
    rw [← complexOrdinaryLinear_comp]
    have : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Space n) := by
      ext x i; simp
    rw [this, complexOrdinaryLinear_id]
  have hz : complexOrdinaryLinear L.symm.toContinuousLinearMap
      (complexOrdinaryLinear L.toContinuousLinearMap z) = z := by
    rw [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply]
  have hconst := complexOrdinaryLinear_real L.symm.toContinuousLinearMap (b - L c)
  simp only [complexAffineOrdinary, map_add, hz]
  rw [show (fun i => (((b - L c) i : ℝ) : ℂ)) = fun j => (((b - L c) : Space n) j : ℂ) from rfl,
    hconst]
  funext i
  simp only [Pi.add_apply, ContinuousLinearEquiv.coe_coe, map_sub,
    ContinuousLinearEquiv.symm_apply_apply, Pi.sub_apply]
  push_cast
  ring

theorem complexAffineOrdinary_right_inv (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (z : ComplexSpace n) :
    complexAffineOrdinary b c L (complexAffineOrdinary c b L.symm z) = z := by
  have h := complexAffineOrdinary_left_inv c b L.symm z
  simpa using h

/-- The complex affine ordinary change as a homeomorphism. -/
def complexAffineHomeomorph (b c : Space n) (L : Space n ≃L[ℝ] Space n) :
    ComplexSpace n ≃ₜ ComplexSpace n where
  toFun := complexAffineOrdinary b c L
  invFun := complexAffineOrdinary c b L.symm
  left_inv := complexAffineOrdinary_left_inv b c L
  right_inv := complexAffineOrdinary_right_inv b c L
  continuous_toFun := complexAffineOrdinary_continuous b c L
  continuous_invFun := complexAffineOrdinary_continuous c b L.symm

theorem complexAffineOrdinary_combo (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (x y : ComplexSpace n) {t s : ℝ} (hts : t + s = 1) :
    complexAffineOrdinary b c L (t • x + s • y) =
      t • complexAffineOrdinary b c L x + s • complexAffineOrdinary b c L y := by
  have hM : complexOrdinaryLinear L.toContinuousLinearMap (t • x + s • y) =
      t • complexOrdinaryLinear L.toContinuousLinearMap x +
        s • complexOrdinaryLinear L.toContinuousLinearMap y := by
    rw [map_add, ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
  simp only [complexAffineOrdinary, hM, smul_add]
  have hc : (fun i => (((b - L c) i : ℝ) : ℂ)) =
      t • (fun i => (((b - L c) i : ℝ) : ℂ)) + s • (fun i => (((b - L c) i : ℝ) : ℂ)) := by
    rw [← add_smul, hts, one_smul]
  conv_lhs => rw [hc]
  abel

theorem complexAffineOrdinary_dist (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (x y : ComplexSpace n) :
    dist (complexAffineOrdinary b c L x) (complexAffineOrdinary b c L y) ≤
      ‖complexOrdinaryLinear L.toContinuousLinearMap‖ * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have : complexAffineOrdinary b c L x - complexAffineOrdinary b c L y =
      complexOrdinaryLinear L.toContinuousLinearMap (x - y) := by
    simp only [complexAffineOrdinary, map_sub]
    abel
  rw [this]
  exact (complexOrdinaryLinear L.toContinuousLinearMap).le_opNorm _

/-- The selected positive distance for a pair of nested ordinary rooms.
Source: `04-calculus.tex:46–50`. -/
def canonicalSlack (smaller larger : Set (ComplexSpace n)) : ℝ := by
  classical
  exact if h : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ closure smaller, Metric.ball x ε ⊆ larger
    then h.choose else 1

theorem canonicalSlack_spec {smaller larger : Set (ComplexSpace n)}
    (compact : IsCompact (closure smaller)) (opened : IsOpen larger) (inside : closure smaller ⊆ larger) :
    0 < canonicalSlack smaller larger ∧
      ∀ x ∈ closure smaller, Metric.ball x (canonicalSlack smaller larger) ⊆ larger := by
  obtain ⟨ε, positive, thick⟩ := compact.exists_thickening_subset_open opened inside
  have existsSlack : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure smaller, Metric.ball x δ ⊆ larger :=
    ⟨ε, positive, fun _ hx => (Metric.ball_subset_thickening hx ε).trans thick⟩
  unfold canonicalSlack
  rw [dite_eq_left existsSlack]
  exact existsSlack.choose_spec

/-- Canonicalize the positive distance while keeping both nested sets. -/
def normalizeOrdinaryRoom {b : Space n} (O : OrdinaryRoom n b) : OrdinaryRoom n b :=
  { O with
    slack := canonicalSlack O.smaller O.larger
    slack_positive := (canonicalSlack_spec O.compact_closure O.larger_open O.closure_inside).1
    slack_ball := (canonicalSlack_spec O.compact_closure O.larger_open O.closure_inside).2 }

/-- The two room sets and their slack determine the ordinary room. -/
theorem ordinaryRoom_eq {b : Space n} {O V : OrdinaryRoom n b}
    (small : O.smaller = V.smaller) (large : O.larger = V.larger) (slack : O.slack = V.slack) :
    O = V := by
  cases O
  cases V
  cases small
  cases large
  cases slack
  rfl

/-- Pull an ordinary room back along the affine change. -/
def affineRoom (b c : Space n) (L : Space n ≃L[ℝ] Space n) (O : OrdinaryRoom n b) :
    OrdinaryRoom n c := by
  let A := complexAffineHomeomorph b c L
  have compact (U : Set (ComplexSpace n)) (h : IsCompact (closure U)) :
      IsCompact (closure (A ⁻¹' U)) := by
    rw [← A.preimage_closure]
    exact A.isCompact_preimage.mpr h
  have inside : closure (A ⁻¹' O.smaller) ⊆ A ⁻¹' O.larger := by
    rw [← A.preimage_closure]
    exact Set.preimage_mono O.closure_inside
  have opened := O.larger_open.preimage A.continuous
  have slack := canonicalSlack_spec (compact O.smaller O.compact_closure) opened inside
  refine {
    smaller := A ⁻¹' O.smaller
    larger := A ⁻¹' O.larger
    smaller_open := O.smaller_open.preimage A.continuous
    larger_open := opened
    smaller_convex := ?_
    larger_convex := ?_
    contains_germ := ?_
    compact_closure := compact O.smaller O.compact_closure
    larger_compact_closure := compact O.larger O.larger_compact_closure
    closure_inside := inside
    slack := canonicalSlack (A ⁻¹' O.smaller) (A ⁻¹' O.larger)
    slack_positive := slack.1
    slack_ball := slack.2 }
  · intro x hx y hy t s ht hs hts
    change complexAffineOrdinary b c L (t • x + s • y) ∈ O.smaller
    rw [complexAffineOrdinary_combo b c L x y hts]
    exact O.smaller_convex hx hy ht hs hts
  · intro x hx y hy t s ht hs hts
    change complexAffineOrdinary b c L (t • x + s • y) ∈ O.larger
    rw [complexAffineOrdinary_combo b c L x y hts]
    exact O.larger_convex hx hy ht hs hts
  · change complexAffineOrdinary b c L (fun j => (c j : ℂ)) ∈ O.smaller
    rw [complexAffineOrdinary_base]
    exact O.contains_germ

/-- The affine inverse restores both nested sets, with slack selected from those sets. -/
theorem affineRoom_roundtrip (b c : Space n) (L : Space n ≃L[ℝ] Space n) (O : OrdinaryRoom n b) :
    affineRoom c b L.symm (affineRoom b c L O) = normalizeOrdinaryRoom O := by
  have sets (U : Set (ComplexSpace n)) :
      complexAffineOrdinary c b L.symm ⁻¹' (complexAffineOrdinary b c L ⁻¹' U) = U := by
    ext z
    simp only [Set.mem_preimage, complexAffineOrdinary_right_inv]
  apply ordinaryRoom_eq (sets O.smaller) (sets O.larger)
  exact congrArg₂ canonicalSlack (sets O.smaller) (sets O.larger)

#print axioms affineRoom_roundtrip

end Hilbert16.OrdinaryPacketPackages
