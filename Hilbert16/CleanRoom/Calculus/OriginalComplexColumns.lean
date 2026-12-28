import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.JacobianColumns
import Hilbert16.CleanRoom.Calculus.OldTubeEquation
/-! # The real unknown columns of an original comparison equation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  (P : OrdinaryImplicitProblem Tag F n q b u)
  {sign : Bool} {band : Fin m} {mark : Tag}
  {y : ComplexSpace (n + k)} {x : ComplexSpace q}

private def insertOldUnknown : ComplexSpace q →L[ℝ] ComplexSpace ((n + q) + k) :=
  ((ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.inr ℝ (ComplexSpace (n + k)) (ComplexSpace q))

private theorem originalUnknown_hasFDerivAt :
    HasFDerivAt (ordinaryGraphInput y) insertOldUnknown x := by
  let L := (ordinaryGraphEquiv n k q).toContinuousLinearMap.restrictScalars ℝ
  exact HasFDerivAt.comp (g := L)
    (f := fun a : ComplexSpace q => (y, a)) x
    L.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) y x)

private theorem insertOldUnknown_single (j : Fin q) (c : ℂ) :
    (insertOldUnknown (n := n) (k := k)) (Pi.single j c) =
      Pi.single (Fin.castAdd k (Fin.natAdd n j)) c := by
  change ordinaryGraphInput (0 : ComplexSpace (n + k)) (Pi.single j c) = _
  funext l
  refine Fin.addCases (fun r => ?_) (fun r => ?_) l
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) r
    · have h : Fin.castAdd q a ≠ Fin.natAdd n j := by
        intro same
        have hval := congrArg Fin.val same
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
        omega
      simp [ordinaryGraphInput, h]
    · by_cases eq : a = j <;> simp [ordinaryGraphInput, eq]
  · have h : Fin.natAdd (n + q) r ≠ Fin.castAdd k (Fin.natAdd n j) := by
      intro same
      have hval := congrArg Fin.val same
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [ordinaryGraphInput, h]

/-- Every unknown column of the glued comparison equation is the
corresponding independent jet of the actual local raw representative.
Source: `04-calculus.tex:90–109,839–855,889–906`. -/
theorem originalComparisonColumn (covered : ∀ i,
    Nonempty (RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)))
    (i j : Fin q) (imaginary : Bool)
    (r : RepresentativeAt ((P.equation i).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)) :
    fderiv ℝ (fun a => originalComparisonEquation P sign band mark (y, a)) x
      (Pi.single j (if imaginary then Complex.I else 1)) i =
    complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), imaginary)]
      (((P.equation i).raw sign ⟨band.castSucc, 0⟩).value r.representative) (ordinaryGraphInput y x) := by
  let f := fun a => originalComparisonEquation P sign band mark (y, a)
  let π := (ContinuousLinearMap.proj i : ComplexSpace q →L[ℝ] ℂ)
  have placement := originalUnknown_hasFDerivAt (y := y) (x := x)
  have scalar (l : Fin q)
      (s : RepresentativeAt ((P.equation l).raw sign ⟨band.castSucc, 0⟩) mark (ordinaryGraphInput y x)) :
      HasFDerivAt (fun a => f a l)
        ((fderiv ℝ (((P.equation l).raw sign ⟨band.castSucc, 0⟩).value s.representative)
          (ordinaryGraphInput y x)).comp insertOldUnknown) x := by
    let raw := (P.equation l).raw sign ⟨band.castSucc, 0⟩
    let g := raw.value s.representative
    have hg : DifferentiableAt ℝ g (ordinaryGraphInput y x) :=
      ((raw.smooth s.representative).contDiffAt ((raw.domain_open _).mem_nhds s.contains)).differentiableAt
        (by simp)
    have close : (fun a => f a l) =ᶠ[𝓝 x] g ∘ ordinaryGraphInput y := by
      have near := placement.continuousAt.eventually ((raw.domain_open _).mem_nhds s.contains)
      filter_upwards [near] with a ha
      exact originalComparisonEquation_value l ⟨s.representative, ha, s.same_lift⟩
    exact (hg.hasFDerivAt.comp x placement).congr_of_eventuallyEq close
  have fDiff : DifferentiableAt ℝ f x := differentiableAt_pi.mpr fun l =>
    (scalar l (covered l).some).differentiableAt
  have eq := (π.hasFDerivAt.comp x fDiff.hasFDerivAt).fderiv.symm.trans (scalar i r).fderiv
  have dir := congrArg (fun L : ComplexSpace q →L[ℝ] ℂ =>
    L (Pi.single j (if imaginary then Complex.I else 1))) eq
  simpa only [f, π, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    insertOldUnknown_single, complexIndependentJet] using dir

#print axioms originalComparisonColumn

end Hilbert16.CleanRoom
