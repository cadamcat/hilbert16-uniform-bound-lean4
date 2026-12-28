import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-
Zero subtrees: depth-induction skeleton for the preliminary estimate.

Mathematical names only. Downward induction on the remaining depth
organizes the whole preliminary proof: vacuous base, terminal levels by
a terminal premise, deeper levels by a step premise fed with the depth
induction hypothesis. Member threading, sibling passing and the growth
link live inside the step premise; only their interfaces appear here.
Source: 03-separation.tex:1211–1287.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Preliminary decay by depth induction from terminal and step premises. -/
theorem preliminary_of_depth {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D}
    (terminal : ∀ (p : Fin m), p.val + 1 = m →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p ell'),
      PreliminaryCoupledDecay G' B')
    (step : ∀ (d : ℕ),
      (∀ (p' : Fin m), m - p'.val = d →
        ∀ (R' : PacketRequest m n k b) (ι' : Type)
          (A' : ControlledPacketTests F b R' ι')
          (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
          (G' : CoupledFamily A' E' p' ell')
          (_selection' : SelectedCoupledFamily V G')
          (_Q' : CoupledQuantitativeControl G')
          (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p' ell'),
        PreliminaryCoupledDecay G' B') →
      ∀ (p : Fin m), m - p.val = d + 1 → p.val + 1 < m →
        ∀ (R' : PacketRequest m n k b) (ι' : Type)
          (A' : ControlledPacketTests F b R' ι')
          (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
          (G' : CoupledFamily A' E' p ell')
          (_selection' : SelectedCoupledFamily V G')
          (_Q' : CoupledQuantitativeControl G')
          (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p ell'),
        PreliminaryCoupledDecay G' B')
    {p : Fin m} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {ell : Space m} {G : CoupledFamily A E p ell}
    (selection : SelectedCoupledFamily V G) (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (zero : CoupledSubtreeZero C p ell) :
    PreliminaryCoupledDecay G B := by
  suffices h : ∀ d : ℕ, ∀ (p : Fin m), m - p.val = d →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (zero' : CoupledSubtreeZero C p ell'),
      PreliminaryCoupledDecay G' B' by
    exact h (m - p.val) p rfl R ι A E ell G selection Q B zero
  intro d
  induction d with
  | zero =>
      intro p hd R' ι' A' E' ell' G' selection' Q' B' zero'
      have hF : False := by
        have hlt := p.isLt
        omega
      exact hF.elim
  | succ d ih =>
      intro p hd R' ι' A' E' ell' G' selection' Q' B' zero'
      by_cases hterm : p.val + 1 = m
      · exact terminal p hterm R' ι' A' E' ell' G' selection' Q' B' zero'
      · have hp : p.val + 1 < m := by
          have hlt := p.isLt
          omega
        exact step d ih p hd hp R' ι' A' E' ell' G' selection' Q' B' zero'

#print axioms preliminary_of_depth

end Hilbert16.ZeroTargets
