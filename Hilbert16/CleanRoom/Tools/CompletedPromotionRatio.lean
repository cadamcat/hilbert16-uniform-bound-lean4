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
import Hilbert16.CleanRoom.Tools.CompletedResidualRatio
import Hilbert16.CleanRoom.TrackedRegime
/-! # The normalized direct promotion derivative at its completed input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n d l r : ℕ} {F : FlagSignature m k} {b : Space n}
  {p : Promotion l m k} {P : RealPacketField T F n b}
  {B : PacketRegimeWitness P.core} {node : Fin r ↪o Fin m}
  {w : Width d n m k} {ξ : Fin (n+k)}

set_option maxHeartbeats 6000000 in
/-- The opening width retains its normalized derivative ratio and
an eventual direct margin of one on tracking inputs. For a free
residual the background derivative in that direction is zero on
the actual selected inputs; the exact differential product pays
the ratio. -/
theorem soleChain.raw_transfer_ratio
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
    (partialLimit : ∀ i, i ∉ range F.freeNode → TrackedPartial B i)
    (test : Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale) (B.point t) (Pi.single ξ 1)| /
      ∏ i, P.scale (B.point t) (node i)) atTop (𝓝 1))
    {x : ℕ → Space (n+k)} {s : ℕ → ℕ} (tr : Tracks B.point b x s)
    (inside : ∀ᶠ t in atTop, x t ∈ P.core.realDomain)
    (large : ∀ i, Tendsto (fun t => P.scale (x t) i) atTop atTop)
    (fixed : ∀ j, p.residual = .free j → ∀ᶠ t in atTop, ∀ i, i ∉ range F.freeNode →
      Target.backgroundPartial P.core (x t) (Pi.single (Fin.natAdd n j) 1) i = 0) :
    (Tendsto (fun t =>
      |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale) (x t) (Pi.single ξ 1)| /
      ∏ i, P.scale (x t) (node i)) atTop (𝓝 1)) ∧
    ∀ᶠ t in atTop, 1 ≤ |fderiv ℝ (Real.log ∘ w.formula.eval base P.scale)
      (x t) (Pi.single ξ 1)| := by
  subst n
  obtain rfl := eq_of_heq width
  obtain rfl := eq_of_heq slot
  cases e : p.residual with
  | bounded j =>
    simp only [Promotion.directSlot,e] at h test ⊢
    exact h.bounded_transfer_ratio e dep first adj (unit j e) base partialLimit test tr inside large
  | free j =>
    simp only [Promotion.directSlot,e] at h ⊢
    obtain ⟨entry,last⟩ := raw j e
    have exactProduct : ∀ᶠ t in atTop,
        |fderiv ℝ (Real.log ∘ p.width.formula.eval base P.scale) (x t)
          (Pi.single (Fin.natAdd (l+1) j) 1)| = ∏ i, P.scale (x t) (node i) := by
      filter_upwards [inside,fixed j e] with t hx zero
      exact h.free_product e dep first adj entry last base hx zero
    have lower := scale_product_lower large node
    refine ⟨tendsto_const_nhds.congr' ?_,?_⟩
    · filter_upwards [exactProduct,lower] with t eq le
      rw [eq,div_self (zero_lt_one.trans_le le).ne']
    · filter_upwards [exactProduct,lower] with t eq le
      rwa [eq]

#print axioms soleChain.raw_transfer_ratio

end Hilbert16.CleanRoom
