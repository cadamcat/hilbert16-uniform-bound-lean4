import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLimit
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Multiplicity
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
/-! # The multiplicity decrease on the transported center slot -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U J Z : Endpoint source}

/-- Take the fixed root of the current monomial at the selected
center parameters. Source: `05-elimination.tex:750–759`. -/
def rootScale (Z : Endpoint source) (j : Fin (Z.d + 1))
    (nz : ¬ (Z.slots j).core.tree.array.IsZero) (l : ℕ) (a : ℕ) : ℝ :=
  Real.exp ((-(∑ i, exponentCoordinates Z.m (Z.firstExponent j nz) i *
    Z.field.scale (Z.anchors.point a) i)) / ((2 * l : ℕ) : ℝ))

theorem rootScale_pow (Z : Endpoint source) (j : Fin (Z.d + 1))
    (nz : ¬ (Z.slots j).core.tree.array.IsZero) {l : ℕ} (hl : 0 < l) (a : ℕ) :
    Z.rootScale j nz l a ^ (2 * l) =
      Z.field.monomial (Z.firstExponent j nz) (Z.anchors.point a) := by
  rw [rootScale, ← Real.exp_nat_mul, mul_div_cancel₀ _ (by positivity)]
  rfl

/-- At the visible center, the nonzero limit of the unit forces
a term of degree below the gap in the limiting polynomial. The
limits are taken on the very suffix inputs of the original
derivatives of the normalized slot. Source: `05-elimination.tex:733–799`. -/
theorem DerivativeCenter.order_drop {i : Fin (J.d + 1)} {l parent : ℕ}
    (h : U.DerivativeCenter J parent i l)
    (prior : J.Earlier Z) (j : Fin (Z.d + 1)) (index : j.val = i.val)
    (nz : ¬ (Z.slots j).core.tree.array.IsZero) (unit : Z.UnitAt j) :
    Reached source fun Y =>
      ∃ (old : Y.Earlier J) (p : ℕ) (z : Fin Y.n),
        1 < p ∧ Y.NormalizedDirection parent z p ∧
        let G := (Y.slots (Fin.last Y.d)).value
        let x := fun a => Y.inputAt J old (J.inputAt Z prior (Z.anchors.point a))
        ∀ γ : ℕ → ℝ,
          (∀ i < p - 1, Tendsto (fun a =>
            ambientJet (List.replicate i (Fin.castAdd Y.k z)) G (x a) /
              Z.rootScale j nz l a ^ (p - i)) atTop (𝓝 (γ i))) →
          ∀ g : ℝ, g ≠ 0 → ∀ u : ℝ,
            (VisibleCenter.polynomial p g g⁻¹ γ).rootMultiplicity u < p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,H,old,p,z,hp,hl,multiple,norm,value⟩ := h.value
  let Y := H.endpoint
  let G : PacketFormula (Y.d + 1) Y.n Y.m Y.k := .base (Fin.last Y.d)
  let x := fun a => Y.inputAt J old (J.inputAt Z prior (Z.anchors.point a))
  have eq (a : ℕ) :
      Z.samples j a = H.value (G.centerSum z p l (p - 1)) (x a) := by
    exact (prior.slot i j index _ (Z.anchors.admissible a)).trans
      (value _ (prior.inside _ (Z.anchors.admissible a)))
  apply Y.reached
  refine ⟨old,p,z,hp,norm,?_⟩
  dsimp only
  intro γ limits g hg u
  obtain ⟨c,hc,lim⟩ := Z.unit_quotient j unit nz
  refine VisibleCenter.smaller_order p hp g hg γ ?_ u
  refine G.surviving_coefficient z (fun i => (Y.slots i).value) Y.field.scale
    multiple hl x (Z.rootScale j nz l) γ limits hc ?_
  exact lim.congr fun a => by rw [eq, rootScale_pow _ _ _ hl]; rfl

#print axioms DerivativeCenter.order_drop

end Hilbert16.CleanRoom.Endpoint
