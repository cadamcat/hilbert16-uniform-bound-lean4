import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.CleanRoom.Retest
/-!
# Projection of the independent inputs of a retested formula

Projection has a linear section. In particular differentiability of a
pullback at one point implies differentiability downstairs, so the
projection identity for derivatives also holds for total functions.
-/

noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.FlagSequences

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source} (p : Retention E D)

theorem position_injective : Function.Injective p.position := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [position, Fin.addCases_left, Fin.addCases_right]
  · intro h
    exact congrArg (Fin.castAdd E.k) (p.ordinary.injective (Fin.castAdd_inj.mp h))
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  · intro h
    exact congrArg (Fin.natAdd E.n) (p.free.injective (Fin.natAdd_injective _ _ h))

private theorem selector_fderiv {a d : ℕ} {σ : Fin d → Fin a} (inj : Function.Injective σ)
    (g : Space d → ℝ) (x : Space a) (j : Fin d) :
    fderiv ℝ (g ∘ (coordinateSelector σ)) x (Pi.single (σ j) 1) =
      fderiv ℝ g (coordinateSelector σ x) (Pi.single j 1) := by
  classical
  let L := coordinateSelector (𝕜 := ℝ) σ
  have single : L (Pi.single (σ j) 1) = Pi.single j 1 := by
    funext i
    simp [L, Pi.single_apply, inj.eq_iff]
  by_cases hg : DifferentiableAt ℝ g (L x)
  · rw [fderiv_comp x hg L.differentiableAt, L.hasFDerivAt.fderiv,
      ContinuousLinearMap.comp_apply, single]
  have no : ¬ DifferentiableAt ℝ (g ∘ L) x := by
    intro h
    let J : Space d →L[ℝ] Space a := ContinuousLinearMap.pi fun i =>
      if hi : ∃ u, σ u = i then ContinuousLinearMap.proj hi.choose else 0
    have right (v : Space d) : L (J v) = v := by
      funext i
      have hi : ∃ u, σ u = σ i := ⟨i, rfl⟩
      simp only [L, J, coordinateSelector_apply, ContinuousLinearMap.pi_apply, dite_eq_left hi,
        ContinuousLinearMap.proj_apply, inj hi.choose_spec]
    let r : Space d → Space a := fun y => x + J (y - L x)
    have hr : DifferentiableAt ℝ r (L x) :=
      (differentiableAt_const _).add (J.differentiableAt.comp _ (differentiableAt_id.sub_const _))
    have rx : r (L x) = x := by simp [r]
    have eq : (g ∘ L) ∘ r = g := by
      funext y
      simp [r, right]
    have hh : DifferentiableAt ℝ (g ∘ L) (r (L x)) := rx.symm ▸ h
    exact hg (eq ▸ hh.comp (L x) hr)
  rw [fderiv_zero_of_not_differentiableAt no, fderiv_zero_of_not_differentiableAt hg]
  rfl

/-- The equalities used by a formula on the common input room. -/
def matchesAt (x : Space (D.n + D.k)) : Prop :=
  (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
  ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

end Hilbert16.CleanRoom.Retention
