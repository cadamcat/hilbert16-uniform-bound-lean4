import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
/-!
# Projection of the independent inputs of a retested formula

Projection has a linear section. In particular differentiability of a
pullback at one point implies differentiability downstairs, so the
projection identity for derivatives also holds for total functions.
-/

set_option autoImplicit false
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

theorem project_eq : p.project (𝕜 := ℝ) = ⇑(coordinateSelector p.position) := by
  funext x i
  induction i using Fin.addCases <;>
    simp [project, position]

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

/-- Differentiate before making the substitution. Source:
`04-calculus.tex:95–109,356–402,1121–1133`. -/
theorem derivative {f : Space (D.n + D.k) → ℝ} {g : Space (E.n + E.k) → ℝ}
    {x : Space (D.n + D.k)} (h : f =ᶠ[𝓝 x] g ∘ p.project) (i : Fin (E.n + E.k)) :
    fderiv ℝ f x (Pi.single (p.position i) 1) =
      fderiv ℝ g (p.project x) (Pi.single i 1) := by
  rw [h.fderiv_eq, p.project_eq]
  exact selector_fderiv p.position_injective g x i

/-- The equalities used by a formula on the common input room. -/
def matchesAt (x : Space (D.n + D.k)) : Prop :=
  (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
  ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

/-- A fixed formula agrees on an open room of the independent
variables, including derivatives in both blocks of inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:256–281`. -/
theorem formula_germ {x : Space (D.n + D.k)} (h : ∀ᶠ z in 𝓝 x, p.matchesAt z)
    (f : PacketFormula (E.d + 1) E.n E.m E.k) :
    D.history.value (p.raise f) =ᶠ[𝓝 x] (E.history.value f ∘ p.project) := by
  induction f with
  | base i => exact h.mono fun _ hz => hz.2 i
  | ordinary j =>
    filter_upwards with z
    simp [StageHistory.value, PacketFormula.value, raise, PacketFormula.map, PacketFormula.eval, project]
  | const _ => exact EventuallyEq.rfl
  | monomial γ =>
    filter_upwards [h] with z hz
    simp only [StageHistory.value, PacketFormula.value, raise, PacketFormula.map, PacketFormula.eval,
      Function.comp_apply, extendScaleCoefficient_sum]
    exact congrArg (fun r : ℝ => Real.exp (-r))
      (Finset.sum_congr rfl fun i _ => congrArg (γ i * ·) (hz.1 i))
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z ha hb
    exact congrArg₂ (· + ·) ha hb
  | mul _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z ha hb
    exact congrArg₂ (· * ·) ha hb
  | deriv i _ ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    have der := p.derivative hz (Fin.castAdd E.k i)
    rw [position, Fin.addCases_left] at der
    exact der
  | freeDeriv i _ ih =>
    filter_upwards [ih.eventually_nhds] with z hz
    have der := p.derivative hz (Fin.natAdd E.n i)
    rw [position, Fin.addCases_right] at der
    exact der
  | analytic s G U fs ih =>
    filter_upwards [eventually_all.mpr ih] with z hz
    exact congrArg (fun v : ComplexSpace s => (G v).re)
      (funext fun i => congrArg Complex.ofReal (hz i))

#print axioms selector_fderiv
#print axioms formula_germ

end Hilbert16.CleanRoom.Retention
