import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Formula readings through a regular coordinate map

A transported formula reads the old ordinary inputs and old slots.
The derivative of the old field is recovered by the inverse of the
actual coordinate derivative, so the same identity holds for all
arithmetic, differentiated and analytic nodes.
Source: `04-calculus.tex:187–195,1121–1133`, `05-elimination.tex:48–58,254–281`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {d n m k d' n' k' : ℕ}

/-- The derivative in an independent ordinary or free direction. -/
def inputDerivative (i : Fin (n+k)) (f : PacketFormula d n m k) : PacketFormula d n m k :=
  Fin.addCases (fun j => .deriv j f) (fun j => .freeDeriv j f) i

theorem eval_inputDerivative (i : Fin (n+k)) (f : PacketFormula d n m k)
    (base : Fin d → Space (n+k) → ℝ) (scale : Space (n+k) → Space m) (x : Space (n+k)) :
    (inputDerivative i f).eval base scale x = fderiv ℝ (f.eval base scale) x (Pi.single i 1) := by
  induction i using Fin.addCases <;> simp only [inputDerivative,Fin.addCases_left,Fin.addCases_right,eval]

/-- The current independent directional derivative with formula
coefficients. The coefficients read a column of the inverse map. -/
def inverseDirectional (coeff : Fin (n+k) → PacketFormula d n m k)
    (f : PacketFormula d n m k) : PacketFormula d n m k :=
  (List.ofFn fun i => .mul (coeff i) (inputDerivative i f)).foldr .add (.const 0)

theorem eval_inverseDirectional (coeff : Fin (n+k) → PacketFormula d n m k)
    (f : PacketFormula d n m k) (base : Fin d → Space (n+k) → ℝ)
    (scale : Space (n+k) → Space m) (x : Space (n+k)) :
    (inverseDirectional coeff f).eval base scale x =
      fderiv ℝ (f.eval base scale) x (fun i => (coeff i).eval base scale x) := by
  have fold (l : List (PacketFormula d n m k)) :
      (l.foldr PacketFormula.add (.const 0)).eval base scale x = (l.map fun f => f.eval base scale x).sum := by
    induction l with
    | nil => simp [eval]
    | cons h t ih => simp only [List.foldr_cons,eval,ih,List.map_cons,List.sum_cons]
  rw [inverseDirectional,fold,List.map_ofFn,List.sum_ofFn]
  change (∑ i, (coeff i).eval base scale x * (inputDerivative i f).eval base scale x) = _
  simp only [eval_inputDerivative]
  have expansion : (fun i => (coeff i).eval base scale x) =
      ∑ i, (coeff i).eval base scale x • (Pi.single i 1 : Space (n+k)) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [expansion,map_sum]
  simp only [map_smul,smul_eq_mul]

/-- Replace all base and ordinary readings, using the directional
columns to recover differentiation in the old variables. -/
def through (base : Fin d → PacketFormula d' n' m k')
    (ordinary : Fin n → PacketFormula d' n' m k')
    (inverse : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k') :
    PacketFormula d n m k → PacketFormula d' n' m k'
  | .base i => base i
  | .ordinary j => ordinary j
  | .const c => .const c
  | .monomial γ => .monomial γ
  | .add f g => .add (through base ordinary inverse f) (through base ordinary inverse g)
  | .mul f g => .mul (through base ordinary inverse f) (through base ordinary inverse g)
  | .deriv i f => inverseDirectional (inverse (Fin.castAdd k i)) (through base ordinary inverse f)
  | .freeDeriv i f => inverseDirectional (inverse (Fin.natAdd n i)) (through base ordinary inverse f)
  | .analytic s G U fs => .analytic s G U (fun i => through base ordinary inverse (fs i))

/-- The differentiability used at each differentiated subexpression
holds on the actual old real room. -/
def differentiableNodes (B : Fin d → Space (n+k) → ℝ) (Z : Space (n+k) → Space m)
    (U : Set (Space (n+k))) : PacketFormula d n m k → Prop
  | .base _ | .ordinary _ | .const _ | .monomial _ => True
  | .add f g | .mul f g => differentiableNodes B Z U f ∧ differentiableNodes B Z U g
  | .deriv _ f | .freeDeriv _ f =>
      differentiableNodes B Z U f ∧ ∀ x ∈ U, DifferentiableAt ℝ (f.eval B Z) x
  | .analytic _ _ _ fs => ∀ i, differentiableNodes B Z U (fs i)

set_option maxHeartbeats 6000000 in
/-- Correct base readings and directional inverse columns suffice to
read the whole expression on an open room of the completed coordinates. -/
theorem eval_through
    (base : Fin d → PacketFormula d' n' m k')
    (ordinary : Fin n → PacketFormula d' n' m k')
    (inverse : Fin (n+k) → Fin (n'+k') → PacketFormula d' n' m k')
    (B : Fin d → Space (n+k) → ℝ) (Z : Space (n+k) → Space m)
    (B' : Fin d' → Space (n'+k') → ℝ) (Z' : Space (n'+k') → Space m)
    (φ : Space (n'+k') → Space (n+k)) (U : Set (Space (n'+k')))
    (openU : IsOpen U) (diff : ∀ x ∈ U, DifferentiableAt ℝ φ x)
    (bases : ∀ i x, x ∈ U → (base i).eval B' Z' x = B i (φ x))
    (ord : ∀ i x, x ∈ U → (ordinary i).eval B' Z' x = φ x (Fin.castAdd k i))
    (scale : ∀ x ∈ U, Z' x = Z (φ x))
    (inv : ∀ i x, x ∈ U → fderiv ℝ φ x (fun j => (inverse i j).eval B' Z' x) = Pi.single i 1)
    (f : PacketFormula d n m k) (nodes : differentiableNodes B Z (φ '' U) f) :
    EqOn ((through base ordinary inverse f).eval B' Z') (f.eval B Z ∘ φ) U := by
  have derivRead {g : PacketFormula d n m k} (i : Fin (n+k))
      (hg : EqOn ((through base ordinary inverse g).eval B' Z') (g.eval B Z ∘ φ) U)
      (hd : ∀ x ∈ φ '' U, DifferentiableAt ℝ (g.eval B Z) x) :
      EqOn ((inverseDirectional (inverse i) (through base ordinary inverse g)).eval B' Z')
        ((inputDerivative i g).eval B Z ∘ φ) U := by
    intro x hx
    rw [eval_inverseDirectional, (hg.eventuallyEq_of_mem (openU.mem_nhds hx)).fderiv_eq,
      fderiv_comp x (hd _ ⟨x,hx,rfl⟩) (diff x hx), ContinuousLinearMap.comp_apply, inv i x hx]
    exact (eval_inputDerivative i g B Z (φ x)).symm
  induction f with
  | base i => exact fun x hx => bases i x hx
  | ordinary i => exact fun x hx => ord i x hx
  | const c => exact fun _ _ => rfl
  | monomial γ =>
    intro x hx
    simp only [through,eval,Function.comp_apply,scale x hx]
  | add f g hf hg =>
    intro x hx
    exact congrArg₂ (· + ·) (hf nodes.1 hx) (hg nodes.2 hx)
  | mul f g hf hg =>
    intro x hx
    exact congrArg₂ (· * ·) (hf nodes.1 hx) (hg nodes.2 hx)
  | deriv i g hg =>
    simpa only [through,inputDerivative,Fin.addCases_left] using derivRead (Fin.castAdd k i) (hg nodes.1) nodes.2
  | freeDeriv i g hg =>
    simpa only [through,inputDerivative,Fin.addCases_right] using derivRead (Fin.natAdd n i) (hg nodes.1) nodes.2
  | analytic s G S fs ih =>
    intro x hx
    simp only [through,eval,Function.comp_apply]
    congr 2
    funext i
    exact congrArg Complex.ofReal (ih i (nodes i) hx)

#print axioms eval_inverseDirectional
#print axioms eval_through

end Hilbert16.CleanRoom.PacketFormula
