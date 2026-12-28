import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedResidual
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeResidual
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualTransfer
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
/-! # Exact normalized residual derivative at insertion

At the selected insertion the free residual has independent row
backgrounds. In the bounded case the terminal row has derivative
of modulus one. The triangular derivative product is then exact at
the insertion anchors. Source: `05-elimination.tex:103–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n d l r : ℕ} {F : FlagSignature m k} {b : Space n}
  {p : Promotion l m k} {P : RealPacketField T F n b}
  {B : PacketRegimeWitness P.core} {node : Fin r ↪o Fin m}
  {w : Width d n m k} {ξ : Fin (n+k)}

/-- Read the actual product of every scale on the chain, with no
limiting multiplicative loss at the chosen insertion. -/
theorem soleChain.exact_anchor_product
    (h : soleChain F p node B.point P.core.realDomain ξ
      (fun i y => P.core.realBackgroundFunction y i) True)
    (dim : l+1 = n) (width : HEq w (p.width (d := d))) (slot : HEq ξ p.directSlot)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val+1 → |F.coefficient (node i) (node j)| = 1)
    (unit : ∀ j, p.residual = .bounded j → r = 0 → |p.remainder j.castSucc| = 1)
    (raw : ∀ j, p.residual = .free j →
      (r = 0 → |p.exponent (F.freeNode j)| = 1) ∧
      ∀ i : Fin r, i.val+1 = r → |F.coefficient (node i) (F.freeNode j)| = 1)
    (base : Fin d → Space (n+k) → ℝ)
    (freeFixed : ∀ j, p.residual = .free j → ∀ᶠ a in atTop, ∀ i, i ∉ range F.freeNode →
      Target.backgroundPartial P.core (B.point a) (Pi.single ξ 1) i = 0)
    (boundedUnit : ∀ j, p.residual = .bounded j → ∀ i : Fin r, i.val+1 = r →
      ∀ᶠ a in atTop, |Target.backgroundPartial P.core (B.point a) (Pi.single ξ 1) (node i)| = 1) :
    ∀ᶠ a in atTop, |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale) (B.point a) (Pi.single ξ 1)| =
      ∏ i, P.scale (B.point a) (node i) := by
  subst n
  obtain rfl := eq_of_heq width
  obtain rfl := eq_of_heq slot
  cases e : p.residual with
  | free j =>
    obtain ⟨entry,exit⟩ := raw j e
    have fixed := freeFixed j e
    simp only [Promotion.directSlot,e] at h fixed ⊢
    filter_upwards [fixed] with a ha
    exact h.free_product e dep first adj entry exit base (B.admissible a) ha
  | bounded j =>
    simp only [Promotion.directSlot,e] at h ⊢
    have self : Tracks B.point b B.point id := Tracks.self tendsto_id B.ordinary_converges
    have inside : ∀ᶠ a in atTop, B.point a ∈ P.core.realDomain := Eventually.of_forall B.admissible
    have prod := h.bounded_product e dep first adj (unit j e) base self.1 inside (self.tendsto_sub B.ordinary_converges)
    cases r with
    | zero =>
      filter_upwards [prod] with a ha
      simpa only [terminalFactor,mul_one] using ha
    | succ r =>
      have last := boundedUnit j e (Fin.last r) rfl
      simp only [Promotion.directSlot,e] at last
      filter_upwards [prod,last] with a ha hu
      simpa only [terminalFactor,hu,mul_one] using ha

#print axioms soleChain.exact_anchor_product

end Hilbert16.CleanRoom
