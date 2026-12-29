import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.OrdinaryInputs
/-! # General affine changes of independent ordinary inputs -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Elimination
open scoped Topology

/-- Extend a real linear ordinary map to its complex matrix. -/
def complexOrdinaryLinear {n : ℕ} (L : Space n →L[ℝ] Space n) :
    ComplexSpace n →L[ℂ] ComplexSpace n :=
  ContinuousLinearMap.pi fun i =>
    ∑ j : Fin n, (L (Pi.single j 1) i : ℂ) • ContinuousLinearMap.proj j

@[simp] theorem complexOrdinaryLinear_apply {n : ℕ}
    (L : Space n →L[ℝ] Space n) (z : ComplexSpace n) (i : Fin n) :
    complexOrdinaryLinear L z i = ∑ j, (L (Pi.single j 1) i : ℂ) * z j := by
  simp [complexOrdinaryLinear, ContinuousLinearMap.sum_apply, Finset.sum_apply]

/-- The complex extension agrees exactly on real inputs. -/
theorem complexOrdinaryLinear_real {n : ℕ} (L : Space n →L[ℝ] Space n)
    (x : Space n) :
    complexOrdinaryLinear L (fun j => (x j : ℂ)) = fun j => (L x j : ℂ) := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, apply_ite]
  ext i
  have hL : L x = ∑ j : Fin n, x j • L (Pi.single j 1) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  rw [complexOrdinaryLinear_apply, hL]
  simp [Finset.sum_apply, mul_comm]

@[simp] theorem complexOrdinaryLinear_id {n : ℕ} :
    complexOrdinaryLinear (ContinuousLinearMap.id ℝ (Space n)) =
      ContinuousLinearMap.id ℂ (ComplexSpace n) := by
  ext z i
  simp [complexOrdinaryLinear_apply, Pi.single_apply, apply_ite]

/-- Apply the ordinary linear part and retain every independent free slot. -/
def ordinaryBlockLinear {𝕜 : Type} [NontriviallyNormedField 𝕜] {n : ℕ} (k : ℕ)
    (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (Fin (n + k) → 𝕜) →L[𝕜] (Fin (n + k) → 𝕜) :=
  ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp
      (L.comp (coordinateSelector (Fin.castAdd k))))
    (fun j => ContinuousLinearMap.proj (Fin.natAdd n j)))

@[simp] theorem ordinaryBlockLinear_left {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (x : Fin (n + k) → 𝕜) (i : Fin n) :
    ordinaryBlockLinear k L x (Fin.castAdd k i) = L (fun j => x (Fin.castAdd k j)) i := by
  simp [ordinaryBlockLinear, coordinateSelector]

@[simp] theorem ordinaryBlockLinear_right {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} (L : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))
    (x : Fin (n + k) → 𝕜) (j : Fin k) :
    ordinaryBlockLinear k L x (Fin.natAdd n j) = x (Fin.natAdd n j) := by
  simp [ordinaryBlockLinear, coordinateSelector]

@[simp] theorem ordinaryBlockLinear_id {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {n k : ℕ} : ordinaryBlockLinear k (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜)) =
      ContinuousLinearMap.id 𝕜 (Fin (n + k) → 𝕜) := by
  ext x i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp

/-- The original ordinary point is b and the new point is c. -/
def affineOrdinaryMap {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (t : Space n) : Space n := b - L c + L t

@[simp] theorem affineOrdinaryMap_base {n : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : affineOrdinaryMap b c L c = b := by
  simp [affineOrdinaryMap]

theorem affineOrdinaryMap_analytic {n : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (t : Space n) :
    AnalyticAt ℝ (affineOrdinaryMap b c L) t :=
  analyticAt_const.add (L.toContinuousLinearMap.analyticAt t)

/-- An affine ordinary change leaves every free input fixed. -/
def affinePacketInput {n : ℕ} (k : ℕ) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) : Space (n + k) :=
  Fin.append (b - L c) 0 + ordinaryBlockLinear k L.toContinuousLinearMap x

/-- The same affine change on independent complex inputs. -/
def complexAffinePacketInput {n : ℕ} (k : ℕ) (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (z : ComplexSpace (n + k)) : ComplexSpace (n + k) :=
  Fin.append (fun i => ((b - L c) i : ℂ)) 0 +
    ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap) z

@[simp] theorem affinePacketInput_free {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) (j : Fin k) :
    affinePacketInput k b c L x (Fin.natAdd n j) = x (Fin.natAdd n j) := by
  simp [affinePacketInput]

@[simp] theorem affinePacketInput_ordinary {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) (i : Fin n) :
    affinePacketInput k b c L x (Fin.castAdd k i) =
      affineOrdinaryMap b c L (fun j => x (Fin.castAdd k j)) i := by
  simp [affinePacketInput, affineOrdinaryMap]

/-- Both representative pullbacks use the same real affine change. -/
theorem complexAffinePacketInput_real {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (x : Space (n + k)) :
    complexAffinePacketInput k b c L (fun j => (x j : ℂ)) =
      fun j => (affinePacketInput k b c L x j : ℂ) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [complexAffinePacketInput, Pi.add_apply, Fin.append_left,
      ordinaryBlockLinear_left, affinePacketInput_ordinary, affineOrdinaryMap]
    rw [complexOrdinaryLinear_real]
    simp
  · simp [complexAffinePacketInput]

theorem affinePacketInput_analytic {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : AnalyticOnNhd ℝ (affinePacketInput k b c L) univ :=
  fun x _ => analyticAt_const.add ((ordinaryBlockLinear k L.toContinuousLinearMap).analyticAt x)

theorem complexAffinePacketInput_smooth {n k : ℕ} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) : ContDiff ℝ ⊤ (complexAffinePacketInput k b c L) :=
  contDiff_const.add
    ((ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap)).restrictScalars ℝ).contDiff

@[simp] theorem affineOrdinaryMap_identity {n : ℕ} (b : Space n) :
    affineOrdinaryMap b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext t
  simp [affineOrdinaryMap]

@[simp] theorem affinePacketInput_identity {n k : ℕ} (b : Space n) :
    affinePacketInput k b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext x i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp [affinePacketInput]

@[simp] theorem complexAffinePacketInput_identity {n k : ℕ} (b : Space n) :
    complexAffinePacketInput k b b (ContinuousLinearEquiv.refl ℝ (Space n)) = id := by
  funext z i
  refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
    simp [complexAffinePacketInput]

/-- Smooth pullback keeps the actual representative and its original tag,
with the full inverse-image domain. -/
def LiftedFunction.smoothPullback {Tag : Type} {d e : ℕ}
    (A : ComplexSpace e → ComplexSpace d) (hA : ContDiff ℝ ⊤ A)
    (f : LiftedFunction Tag d) : LiftedFunction Tag e where
  Representative := f.Representative
  tag := f.tag
  domain := fun r => A ⁻¹' f.domain r
  domain_open := fun r => (f.domain_open r).preimage hA.continuous
  value := fun r x => f.value r (A x)
  smooth := fun r => (f.smooth r).comp (hA.of_le le_top).contDiffOn (fun _ hx => hx)
  overlap := fun _ _ h _ hx => f.overlap _ _ h hx

@[simp] theorem LiftedFunction.smoothPullback_identity {Tag : Type} {d : ℕ}
    (h : ContDiff ℝ ⊤ (id : ComplexSpace d → ComplexSpace d))
    (f : LiftedFunction Tag d) : f.smoothPullback id h = f := by
  cases f
  rfl

end Hilbert16.Blueprint
