import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedTransfer
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeResidual
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.TrackedRegime
/-! # The prescribed width along a sequence of later hits

In a promotion the transverse power is one and no Taylor correction
is made to the opening width. Use the actual residual slot and the
original chain. Only the free case uses the independence of the
backgrounds from the inserted coordinate.
Source: `05-elimination.tex:103–175,233–245,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d l r : ℕ} {F : FlagSignature m k} {b : Space n}
  {p : Promotion l m k} {P : RealPacketField T F n b}
  {B : PacketRegimeWitness P.core} {node : Fin r ↪o Fin m}
  {w : Width d n m k} {ξ : Fin (n + k)}

theorem soleChain.transfer
    (h : soleChain F p node B.point P.core.realDomain ξ
      (fun i y => P.core.realBackgroundFunction y i) True)
    (dim : l + 1 = n) (width : HEq w (p.width (d := d))) (slot : HEq ξ p.directSlot)
    (dep : ∀ i, node i ∉ range F.freeNode)
    (first : ∀ i : Fin r, i.val = 0 → |p.exponent (node i)| = 1)
    (adj : ∀ i j : Fin r, j.val = i.val + 1 → |F.coefficient (node i) (node j)| = 1)
    (unit : ∀ j, p.residual = .bounded j → r = 0 → |p.remainder j.castSucc| = 1)
    (raw : ∀ j, p.residual = .free j →
      (r = 0 → |p.exponent (F.freeNode j)| = 1) ∧
      ∀ i : Fin r, i.val + 1 = r → |F.coefficient (node i) (F.freeNode j)| = 1)
    (base : Fin d → Space (n + k) → ℝ)
    (partialLimit : ∀ i, i ∉ range F.freeNode → TrackedPartial B i)
    (test : Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale) (B.point t) (Pi.single ξ 1)| /
      ∏ i, P.scale (B.point t) (node i)) atTop (𝓝 1))
    {x : ℕ → Space (n + k)} {s : ℕ → ℕ} (tr : Tracks B.point b x s)
    (inside : ∀ᶠ t in atTop, x t ∈ P.core.realDomain)
    (large : ∀ i, Tendsto (fun t => P.scale (x t) i) atTop atTop)
    (fixed : ∀ j, p.residual = .free j → ∀ᶠ t in atTop, ∀ i, i ∉ range F.freeNode →
      Target.backgroundPartial P.core (x t) (Pi.single (Fin.natAdd n j) 1) i = 0) :
    ∀ᶠ t in atTop, 1 / 2 ≤ |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale)
      (x t) (Pi.single ξ 1)| := by
  subst n
  obtain rfl := eq_of_heq width
  obtain rfl := eq_of_heq slot
  cases e : p.residual with
  | bounded j =>
    simp only [Promotion.directSlot, e] at h test ⊢
    exact h.bounded_transfer e dep first adj (unit j e) base partialLimit test tr inside large
  | free j =>
    simp only [Promotion.directSlot, e] at h ⊢
    obtain ⟨entry, last⟩ := raw j e
    filter_upwards [inside, fixed j e, scale_product_lower large node] with t hx zero lower
    rw [h.free_product e dep first adj entry last base hx zero]
    exact le_trans (by norm_num) lower

#print axioms soleChain.transfer

end Hilbert16.CleanRoom
