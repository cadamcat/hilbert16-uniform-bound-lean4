import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Anchors
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Rooms
import Hilbert16.OrdinaryPacketPackages.Affine.Targets
/-! # Scalar anchor profiles under an affine ordinary change -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

private theorem complexAffineOrdinary_profileValue
    {n : ℕ} (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (t : Space n) (θ : ℂ) :
    complexAffineOrdinary c b L.symm
        (fun i => (b i : ℂ) + θ *
          ((affineOrdinaryMap b c L t i : ℂ) - (b i : ℂ))) =
      fun i => (c i : ℂ) + θ * ((t i : ℂ) - (c i : ℂ)) := by
  let x : ComplexSpace n := fun i => (b i : ℂ)
  let y : ComplexSpace n := fun i => (affineOrdinaryMap b c L t i : ℂ)
  let u : ComplexSpace n := fun i => (t i : ℂ)
  let v : ComplexSpace n := fun i => (c i : ℂ)
  have hsub : y - x = complexOrdinaryLinear L.toContinuousLinearMap
      (fun i => ((t - c) i : ℂ)) := by
    rw [complexOrdinaryLinear_real L.toContinuousLinearMap (t - c)]
    ext i
    simp only [x, y, Pi.sub_apply]
    rw [← Complex.ofReal_sub]
    exact congrArg (fun z : ℝ => (z : ℂ))
      (congrFun (affineOrdinaryMap_sub (b := b) (c := c) (L := L) t) i)
  have hlinear : complexOrdinaryLinear L.symm.toContinuousLinearMap (y - x) = u - v := by
    rw [hsub]
    have hcomp : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ (Space n) := by
      ext z i
      simp
    have hcomplex :
        (complexOrdinaryLinear L.symm.toContinuousLinearMap).comp
          (complexOrdinaryLinear L.toContinuousLinearMap) =
            ContinuousLinearMap.id ℂ (ComplexSpace n) := by
      rw [← complexOrdinaryLinear_comp, hcomp, complexOrdinaryLinear_id]
    rw [← ContinuousLinearMap.comp_apply, hcomplex, ContinuousLinearMap.id_apply]
    ext i
    simp [u, v, Complex.ofReal_sub]
  have hx : complexOrdinaryLinear L.symm.toContinuousLinearMap x =
      fun i => ((L.symm (b : Space n)) i : ℂ) := by
    simpa [x] using complexOrdinaryLinear_real L.symm.toContinuousLinearMap b
  have hinput :
      (fun i => (b i : ℂ) + θ *
          ((affineOrdinaryMap b c L t i : ℝ) - (b i : ℝ))) =
        x + θ • (y - x) := by
    ext i
    simp [x, y, smul_eq_mul]
  rw [hinput, complexAffineOrdinary]
  simp only [map_add, map_smul]
  rw [hx, hlinear]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  simp only [u, v, Complex.ofReal_sub]
  ring

/-- Carry the same scalar tests by ordinaryAnchorProfileData_transport. The
inverse affine map sends b + theta*(target-b) to c + theta*(newTarget-c).
Prove that finite linear identity using complexOrdinaryLinear and the affine
inverse laws; all domains, anchors, finite orders and controls are copied.
Source: 04-calculus.tex:717–729,743–784; 05-elimination.tex:724–727. -/
theorem affineAnchorProfile_transport
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} (b c : Space n)
    (L : Space n ≃L[ℝ] Space n) (P : AffineDatumSource Tag F n b)
    {W : PacketRequest m n k b} {expressions : List (RateExpression m)}
    {T : PacketTargets (affineCore b c L P.core) (pullRequest b c L W)}
    (I : IndependentAnchorTests
      (affineTargets c L P (pull_smaller_affine b c L) T) expressions)
    (profile : OrdinaryAnchorProfileData I) :
    Nonempty (OrdinaryAnchorProfileData (pullAnchorTests b c L P I)) := by
  exact ordinaryAnchorProfileData_transport I (pullAnchorTests b c L P I) profile
    rfl rfl
    (by intro q sign j; rfl)
    (by intro q; rfl)
    (by intro q; rfl)
    (by intro q; rfl)
    (by
      intro q z i
      let t : Space n := fun j => T.point (I.subsequence q) (Fin.castAdd k j)
      have hvalue :
          (I.family.test q).ordinary.value z =
            (fun j => (b j : ℂ) + (profile.scalar q).value z 0 *
              ((affineOrdinaryMap b c L t j : ℂ) - (b j : ℂ))) := by
        funext j
        have hpoint :
            ((affineTargets c L P (pull_smaller_affine b c L) T).point
                (I.subsequence q) (Fin.castAdd k j) : ℂ) =
              (affineOrdinaryMap b c L t j : ℂ) := by
          change (affinePacketInput k b c L (T.point (I.subsequence q))
              (Fin.castAdd k j) : ℂ) = (affineOrdinaryMap b c L t j : ℂ)
          exact congrArg (fun x : ℝ => (x : ℂ))
            (congrFun (affinePacketInput_ordinary_block (b := b) (c := c) (L := L)
              (T.point (I.subsequence q))) j)
        calc
          (I.family.test q).ordinary.value z j =
              (b j : ℂ) + (profile.scalar q).value z 0 *
                ((affineTargets c L P (pull_smaller_affine b c L) T).point
                    (I.subsequence q) (Fin.castAdd k j) - (b j : ℂ)) :=
            profile.values q z j
          _ = (b j : ℂ) + (profile.scalar q).value z 0 *
                ((affineOrdinaryMap b c L t j : ℂ) - (b j : ℂ)) := by
            rw [hpoint]
      change complexAffineOrdinary c b L.symm ((I.family.test q).ordinary.value z) i = _
      rw [hvalue]
      exact congrFun (complexAffineOrdinary_profileValue b c L t
        ((profile.scalar q).value z 0)) i)

end Hilbert16.OrdinaryPacketPackages
