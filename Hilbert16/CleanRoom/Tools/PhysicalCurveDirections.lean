import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.Tools.AffineJetDirection
/-! # Directional curves in the retained independent inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The derivative of a curve in a fixed independent direction is
exactly the repeated directional derivative of the ambient map. -/
theorem iteratedDeriv_directional (f : A → B) (x v : A) (q : ℕ)
    (smooth : ContDiffAt ℝ q f x) :
    iteratedDeriv q (fun t : ℝ => f (x+t • v)) 0 =
      iteratedFDeriv ℝ q f x (fun _ => v) := by
  let L : ℝ →L[ℝ] A := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have atZero : x + L 0 = x := by simp
  have h : ContDiffAt ℝ q f (x+L 0) := by rwa [atZero]
  have curve : (fun t : ℝ => f (x+t • v)) = fun t => f (x+L t) := rfl
  rw [curve,iteratedDeriv_eq_iteratedFDeriv,iteratedFDeriv_affine_at f L x 0 q h,atZero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L]

/-- A fixed linear reading commutes with every derivative of the
curve at an admitted smooth base point. -/
theorem iteratedDeriv_linear_postcomp (f : ℝ → A) (L : A →L[ℝ] B) (q : ℕ)
    (smooth : ContDiffAt ℝ q f 0) :
    iteratedDeriv q (L ∘ f) 0 = L (iteratedDeriv q f 0) := by
  rw [iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_left smooth le_rfl]
  rfl

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {R : PacketRegimeWitness P.core} {source : RootCertificate P R}
  {J I : Endpoint source}

namespace CommonInputs

/-- The projection of the augmented start reads all inputs except
its last ordinary coordinate. Removing that last component from a
vector is bounded by the norm of the projected vector. -/
theorem transverse_remainder_norm (proj : CommonInputs J I 1)
    (keep : ∀ i, (proj.ordinary i).val = i.val) (x : Space (I.n+I.k)) :
    let j := Fin.castAdd I.k (Fin.cast proj.count.symm (Fin.last J.n))
    ‖x - x j • Pi.single j (1:ℝ)‖ ≤ ‖proj.project x‖ := by
  classical
  dsimp only
  let j := Fin.castAdd I.k (Fin.cast proj.count.symm (Fin.last J.n))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  by_cases eq : i=j
  · subst i
    change |x j - x j * (Pi.single j (1:ℝ) : Space (I.n+I.k)) j| ≤ ‖proj.project x‖
    simp
  · have read : ∃ q : Fin (J.n+J.k), proj.project x q = x i := by
      induction i using Fin.addCases with
      | left i =>
        have bound : i.val < J.n := by
          have ii := i.isLt
          have dim := proj.count
          by_contra! h
          apply eq
          exact congrArg (Fin.castAdd I.k) (Fin.ext (by change i.val = J.n; omega))
        let a : Fin J.n := ⟨i.val,bound⟩
        have same : proj.ordinary a = i := Fin.ext (keep a)
        refine ⟨Fin.castAdd J.k a,?_⟩
        simp [CommonInputs.project,same]
      | right i =>
        refine ⟨Fin.natAdd J.n (Fin.cast proj.free i),?_⟩
        simp [CommonInputs.project]
    obtain ⟨q,hq⟩ := read
    change ‖x i - x j * (Pi.single j (1:ℝ) : Space (I.n+I.k)) i‖ ≤ ‖proj.project x‖
    rw [Pi.single_eq_of_ne eq,mul_zero,sub_zero,← hq]
    exact norm_le_pi_norm _ q

end CommonInputs

#print axioms iteratedDeriv_directional
#print axioms iteratedDeriv_linear_postcomp
#print axioms CommonInputs.transverse_remainder_norm

end Hilbert16.CleanRoom
