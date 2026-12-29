import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Hilbert16.CleanRoom.Tools.AffineJetDirection
import Hilbert16.CleanRoom.StoreCompare
/-! # Directional curves in the retained independent inputs -/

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

end CommonInputs

end Hilbert16.CleanRoom
