import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryProducers.SectionPullback
/-!
# Independent jets along the ordinary zero section

A derivative slot of the lower-dimensional room lands on the corresponding
old slot: ordinary coordinates keep their order, the inserted coordinate is
skipped, and free coordinates stay free. Because the section sends basis
vectors to basis vectors, each independent jet of a smooth function along
the section is the old jet of the embedded word.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {m n k : ℕ}

/-- Read a lower-dimensional coordinate in the ambient space.
Ordinary indices stay ordinary, in order, and free indices stay free. -/
def embedZeroSectionIndex (n k : ℕ) : Fin (n + k) → Fin ((n + 1) + k) :=
  fun j => Fin.addCases (fun i => Fin.castAdd k (Fin.castSucc i))
    (fun i => Fin.natAdd (n + 1) i) j

/-- The same reading on a real or imaginary derivative slot. -/
def embedZeroSectionSlot (n k : ℕ) :
    ComplexDerivativeSlot (n + k) → ComplexDerivativeSlot ((n + 1) + k) :=
  fun s => (embedZeroSectionIndex n k s.1, s.2)

theorem embedZeroSectionIndex_ordinary (n k : ℕ) (j : Fin n) :
    embedZeroSectionIndex n k (Fin.castAdd k j) = Fin.castAdd k (Fin.castSucc j) := by
  simp [embedZeroSectionIndex, Fin.addCases_left]

theorem embedZeroSectionIndex_free (n k : ℕ) (j : Fin k) :
    embedZeroSectionIndex n k (Fin.natAdd n j) = Fin.natAdd (n + 1) j := by
  simp [embedZeroSectionIndex, Fin.addCases_right]

theorem complexZeroSection_pi_single (n k : ℕ) (j : Fin (n + k)) (c : ℂ) :
    complexZeroSection n k (Pi.single j c) =
      Pi.single (embedZeroSectionIndex n k j) c := by
  funext i
  cases j using Fin.addCases with
  | left j =>
    rw [embedZeroSectionIndex_ordinary]
    cases i using Fin.addCases with
    | left i =>
      rw [complexZeroSection_apply, Fin.append_left]
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Pi.single_eq_of_ne]
        intro h
        exact Fin.castSucc_ne_last j ((Fin.castAdd_injective (n + 1) k) h).symm
      | cast i =>
        rw [Fin.snoc_castSucc, Pi.single_apply, Pi.single_apply]
        simp [Fin.castAdd_inj, Fin.castSucc_inj]
    | right i =>
      rw [complexZeroSection_apply, Fin.append_right, Pi.single_eq_of_ne, Pi.single_eq_of_ne]
      · intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      · intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
  | right j =>
    rw [embedZeroSectionIndex_free]
    cases i using Fin.addCases with
    | left i =>
      rw [complexZeroSection_apply, Fin.append_left]
      cases i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Pi.single_eq_of_ne]
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.val_natAdd, Fin.val_castAdd] at hv
        omega
      | cast i =>
        rw [Fin.snoc_castSucc, Pi.single_eq_of_ne, Pi.single_eq_of_ne]
        · intro h
          have hv := congrArg Fin.val h
          simp [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
        · intro h
          have hv := congrArg Fin.val h
          simp [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
    | right i =>
      rw [complexZeroSection_apply, Fin.append_right, Pi.single_apply, Pi.single_apply]
      simp [Fin.natAdd_inj]

/-- Every independent jet of a smooth function remains smooth. -/
theorem complexIndependentJet_contDiff {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) {f : ComplexSpace d → ℂ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (complexIndependentJet word f) := by
  induction word with
  | nil =>
    simpa [complexIndependentJet] using hf
  | cons s rest ih =>
    obtain ⟨j, imag⟩ := s
    simpa [complexIndependentJet] using
      ((ih.fderiv_right (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ComplexSpace d =>
          Pi.single j (if imag then Complex.I else (1 : ℂ))))

/-- The section identifies each lower jet with the old jet of the embedded word. -/
theorem complexIndependentJet_zeroSection {n k : ℕ}
    (word : List (ComplexDerivativeSlot (n + k)))
    {f : ComplexSpace ((n + 1) + k) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    complexIndependentJet word (fun y => f (complexZeroSection n k y)) =
      fun x => complexIndependentJet (word.map (embedZeroSectionSlot n k)) f
        (complexZeroSection n k x) := by
  induction word with
  | nil =>
    funext x
    rfl
  | cons s rest ih =>
    obtain ⟨j, imag⟩ := s
    funext x
    let L := complexZeroSection n k
    let LR := L.restrictScalars ℝ
    let dir : ℂ := if imag then Complex.I else 1
    let g := complexIndependentJet rest (fun y => f (L y))
    let h := complexIndependentJet (rest.map (embedZeroSectionSlot n k)) f
    have hgh : g = fun y => h (L y) := ih
    have hdiff : Differentiable ℝ h :=
      (complexIndependentJet_contDiff _ hf).differentiable (by decide)
    have hchain : fderiv ℝ g x = (fderiv ℝ h (LR x)).comp LR := by
      have hcomp : g = h ∘ LR := by
        funext y
        rw [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
        exact congrFun hgh y
      rw [hcomp]
      simpa [ContinuousLinearMap.fderiv] using
        fderiv_comp (f := LR) (g := h) (x := x)
          (hdiff.differentiableAt (x := LR x)) LR.differentiableAt
    simp only [complexIndependentJet, List.map_cons, embedZeroSectionSlot]
    change fderiv ℝ g x (Pi.single j dir) =
      fderiv ℝ h (L x) (Pi.single (embedZeroSectionIndex n k j) dir)
    rw [show L x = LR x from congrFun (ContinuousLinearMap.coe_restrictScalars' L) x]
    rw [hchain, ContinuousLinearMap.comp_apply]
    refine congrArg (fderiv ℝ h (LR x)) ?_
    exact (congrFun (ContinuousLinearMap.coe_restrictScalars' L) (Pi.single j dir)).trans
      (complexZeroSection_pi_single n k j dir)

#print axioms embedZeroSectionIndex_ordinary
#print axioms embedZeroSectionIndex_free
#print axioms complexZeroSection_pi_single
#print axioms complexIndependentJet_contDiff
#print axioms complexIndependentJet_zeroSection

end Hilbert16.OrdinaryProducers
